module

public import HTProof.Fields.EffectiveLimit
public import HTProof.Fields.DiagonalJetAction
public import HTProof.Universal.VertexDerivative

/-!
# Integrated jets modulo total derivatives

Layer F, for F3 and D3. For a fixed nonempty list of fields,
integration kills the ideal of total momenta. This allows the
whole collision to be evaluated on the output jet class even
for a pairing whose class vanishes.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Operator JetWord
open scoped Classical

variable {k H T : ℕ} {A : TestForm k H T}

theorem vertexJet_total (ha : IsTestData A) (j : Fin H) (P : Jets (Fin k) H) :
    vertexJet A (total j * P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,hp,hq,zero_add]
  | monomial d c =>
    let l := (Finsupp.toMultiset d).toList
    let ρ := fun _ : Fin k => (0 : Fin 1)
    have h := vertexIntegral_wirt (ha.partialJet ρ l) j
    dsimp only [l] at h
    rw [vertexJet_chain ha, show variablesOf [((0 : Fin 1),j)] = X (0,j)
        by simp [variablesOf],aeval_X,variablesOf_list] at h
    have he : jetAt ρ 0 j = total j := by simp [jetAt,ρ,total]
    rw [he,mul_comm] at h
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      mul_smul_comm,map_smul,h,smul_zero]

theorem vertexJet_mem (ha : IsTestData A) {P : Jets (Fin k) H}
    (hp : P ∈ totals (Fin k) H) : vertexJet A P = 0 := by
  suffices ∀ Q, vertexJet A (P * Q) = 0 by simpa using this 1
  change P ∈ Submodule.span (Jets (Fin k) H) (Set.range total) at hp
  induction hp using Submodule.span_induction with
  | mem P h =>
    obtain ⟨a,rfl⟩ := h
    exact vertexJet_total ha a
  | zero => intro Q; simp
  | add x y _ _ hx hy =>
    intro Q
    rw [add_mul,map_add,hx,hy,zero_add]
  | smul a x _ hx =>
    intro Q
    rw [smul_eq_mul,mul_comm a,mul_assoc,hx]

namespace TestField

variable {ι J σ : Type} [LinearOrder σ] [Fintype J] [Fintype σ] {odd : ι → Bool}
  (φ : TestField odd H T σ J) (a : Fin k → ι)

omit [Fintype J] [Fintype σ] in
def separated (j : Fin k → J) : TestForm k H T :=
  separatedForm (fun i => φ.fn (a i) (j i)) (φ.differentials a j)

omit [Fintype J] [Fintype σ] in
theorem separated_regular (hk : 0 < k) (j : Fin k → J) :
    IsTestData (φ.separated a j) :=
  separated_test _ _ hk (fun i => φ.smooth (a i) (j i)) (fun i => φ.compact (a i) (j i))

def integrateJets : Jets (Fin k) H →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (vertexJet (φ.separated a j)).smulRight (φ.coefficient a j)

theorem integrateJets_apply (P : Jets (Fin k) H) :
    φ.integrateJets a P =
      ∑ j : Fin k → J, vertexJet (φ.separated a j) P • φ.coefficient a j := by
  simp [integrateJets,LinearMap.sum_apply]

def integrateClass (hk : 0 < k) : JetClass k H →ₗ[ℂ] Grassmann σ :=
  ((totals (Fin k) H).restrictScalars ℂ).liftQ (φ.integrateJets a) (by
    intro P hP
    rw [LinearMap.mem_ker,integrateJets_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [vertexJet_mem (φ.separated_regular a hk j) hP,zero_smul])

theorem integrateClass_apply (hk : 0 < k) (P : Jets (Fin k) H) :
    φ.integrateClass a hk (jetClass _ _ P) = φ.integrateJets a P := rfl

theorem integrateWord_eq (x : JetWord ι H) :
    φ.integrateWord x = φ.integrateJets x.label (tensorJets x.jet) := by
  conv_rhs => rw [(tensorJets x.jet).as_sum,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show monomial p ((tensorJets x.jet).coeff p) =
      (tensorJets x.jet).coeff p • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
    map_smul,integrateJets_apply]
  simp only [vertexJet_monomial]
  rfl

end TestField
end HTProof.Pairing
end
