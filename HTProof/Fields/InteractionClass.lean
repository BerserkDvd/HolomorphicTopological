module

public import HTProof.Fields.IntegratedJets
public import HTProof.Fields.ExteriorLetters
public import HTProof.Fields.LastBracket

/-!
# The integral of an interaction on a test field

Layer F, for D2 and F3. Reindexing the free letters changes the
integral by the graded sign. Together with integration by parts
this defines the integral as a linear functional on the space `In`
of interactions (`integratedClass`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Operator MeasureTheory TensorProduct
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {k H T : ℕ}

theorem vertexIntegral_scale (c : ℂ) (a : TestForm 1 H T) :
    vertexIntegral (c • a) = c * vertexIntegral a := by
  simp only [vertexIntegral,vertexDensity,Pi.smul_apply,map_smul,smul_eq_mul,integral_const_mul]

theorem vertexJet_move (τ : Equiv.Perm (Fin k)) {a : TestForm k H T} (ha : IsTestData a)
    (c : ℂ) (hb : IsTestData (c • permForm τ a)) (P : Jets (Fin k) H) :
    vertexJet (c • permForm τ a) (rename (Prod.map τ id) P) = c * vertexJet a P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p z =>
    let q := (Finsupp.toMultiset p).toList
    have he : rename (Prod.map τ id) (variablesOf q) =
        variablesOf (q.map (Prod.map τ id)) := by
      simp [variablesOf,map_list_prod,Function.comp_def]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list p,map_smul,map_smul,map_smul,he,vertexJet_variables hb,
      vertexJet_variables ha,partialJet_scale _ (ha.permForm τ)]
    have hp := partialJet_permForm τ (fun _ => (0 : Fin 1)) ha q
    rw [show ((fun _ => (0 : Fin 1)) ∘ τ.symm) = (fun _ => 0) from rfl] at hp
    rw [hp,vertexIntegral_scale,smul_eq_mul,smul_eq_mul,mul_left_comm]

namespace TestField

variable (φ : TestField odd H T σ J) (a : Fin k → ι)

theorem integrateJets_move (hk : 0 < k) (τ : Equiv.Perm (Fin k)) (P : Jets (Fin k) H) :
    φ.integrateJets (a ∘ τ.symm) (rename (Prod.map τ id) P) =
      letterSign (oddPlaces odd a) τ • φ.integrateJets a P := by
  rw [integrateJets_apply,integrateJets_apply,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl,
    φ.separated_move a j τ,vertexJet_move τ (φ.separated_regular a hk j) _
      (by rw [← φ.separated_move]; exact φ.separated_regular _ hk _)]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [φ.coefficient_move a j τ hn,smul_smul,smul_smul,
      (show ∀ x y z : ℂ, x*x = 1 → (x*y)*(x*z) = z*y by
        intro x y z hx
        linear_combination y*z*hx) _ _ _ (letterSign_sq _ _)]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [φ.separated_zero a j i hi]
    have ha := φ.separated_regular a hk j
    rw [φ.separated_zero a j i hi] at ha
    have hz := vertexJet_move (Equiv.refl _) ha 0 (by simpa using ha) P
    have hh : Prod.map (⇑(Equiv.refl (Fin k))) (id : Fin H → Fin H) = id := rfl
    simp only [zero_smul,zero_mul,hh,rename_id,AlgHom.id_apply] at hz
    rw [hz,zero_smul,smul_zero,mul_zero,zero_smul]

end TestField

namespace Operator.PairingData

open JetWord

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J)

def integrationRule : SymbolRule G.odd H (Grassmann σ) where
  act := fun {k} a => if 0 < k then φ.integrateJets a else 0
  swap := by
    intro k a u i j hij
    have he := φ.integrateJets_move a (Fin.pos i) (Equiv.swap i j) (tensorJets u)
    rw [Equiv.symm_swap,adjacentSign G.odd a i j hij] at he
    rw [ite_eq_left (Fin.pos i),ite_eq_left (Fin.pos i),← rename_tensorJets,Equiv.symm_swap]
    exact he
  total_zero := by
    intro k a p P
    split
    · rename_i hk
      rw [TestField.integrateJets_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [vertexJet_total (φ.separated_regular a hk j),zero_smul]
    · rfl

/-- The integral of an interaction on a test field, `I_O(φ)` in `SPEC.md`. -/
def integratedClass : In G.odd H →ₗ[ℂ] Grassmann σ :=
  descend (G := G) (G.integrationRule φ)

theorem integratedClass_word (x : JetWord ι H) :
    G.integratedClass φ (G.wordClass x) = φ.integrateWord x := by
  rw [integratedClass,descend_word,TestField.integrateWord_eq]
  simp only [integrationRule,ite_eq_left x.pos]

theorem interaction_present {β : Type} [Fintype β] (X : β → JetWord ι H) (c : β → R) :
    (G.integratedClass φ).rTensor R (G.present X c) = G.interaction φ X c := by
  change (G.integratedClass φ).rTensor R (∑ i, G.wordClass (X i) ⊗ₜ[ℂ] c i) = _
  simp only [map_sum,LinearMap.rTensor_tmul,integratedClass_word,interaction]

end Operator.PairingData
end HTProof.Pairing
end
