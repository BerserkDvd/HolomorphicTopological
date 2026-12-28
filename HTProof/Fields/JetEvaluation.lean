module

public import HTProof.Fields.InteractionClass
public import HTProof.Fields.JetQuotient
public import HTProof.Universal.VertexShift

/-!
# Testing a jet at conserved momentum

Layer F, F3. Near the diagonal require the eigenfunction identity
only away from one distinguished letter. Its derivatives follow
from the integral of a total derivative. The distinguished letter
can therefore carry the compact support of the diagonal integral.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Filter Topology
open scoped Classical

variable {k H T : ℕ} {a : TestForm k H T} {p : Fin k × Fin H → ℂ} {v : Fin k}

def EigenNearDiagonal (a : TestForm k H T) (v : Fin k) (p : Fin k × Fin H → ℂ) : Prop :=
  ∀ i, i ≠ v → ∀ j I (z : Space H T),
    wirt i j (Form.coeff I a) =ᶠ[𝓝 (fun _ => z)] Form.coeff I (p (i,j) • a)

private theorem word_congr {f g : (Fin k → Space H T) → ℂ} {x}
    (hf : f =ᶠ[𝓝 x] g) (l : List (Fin k × Fin H)) :
    positionWord l f x = positionWord l g x := by
  induction l generalizing f g with
  | nil => exact hf.eq_of_nhds
  | cons i l ih =>
    apply ih
    filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
    change f =ᶠ[𝓝 y] g at hy
    simp only [wirt,hy.fderiv_eq]

theorem EigenNearDiagonal.word (h : EigenNearDiagonal a v p) (ha : IsTestData a)
    {i : Fin k} (hi : i ≠ v) (j : Fin H) (l : List (Fin k × Fin H)) :
    vertexJet a (variablesOf ((i,j)::l)) = p (i,j) * vertexJet a (variablesOf l) := by
  let ρ := fun _ : Fin k => (0 : Fin 1)
  have he : partialJet ρ ((i,j)::l) a = partialJet ρ l (p (i,j) • a) := by
    funext x
    refine Finset.sum_congr rfl fun I _ => ?_
    exact congrArg (· • partialPull ρ (Grassmann.monomial I)) (word_congr (h i hi j I (x 0)) l)
  rw [vertexJet_variables ha,vertexJet_variables ha,he,partialJet_scale ρ ha,vertexIntegral_scale]

theorem EigenNearDiagonal.mul_X (h : EigenNearDiagonal a v p) (ha : IsTestData a)
    {i : Fin k} (hi : i ≠ v) (j : Fin H) (P : Jets (Fin k) H) :
    vertexJet a (X (i,j) * P) = p (i,j) * vertexJet a P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      ← variablesOf_list d,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_left_comm (p (i,j))]
    exact congrArg (c * ·) (h.word ha hi j _)

theorem EigenNearDiagonal.all_X (h : EigenNearDiagonal a v p) (ha : IsTestData a)
    (hp : Conserved p) (i : Fin k) (j : Fin H) (P : Jets (Fin k) H) :
    vertexJet a (X (i,j) * P) = p (i,j) * vertexJet a P := by
  by_cases hi : i = v
  · subst i
    have ht := vertexJet_total ha j P
    have hs := hp j
    simp only [total,Finset.sum_mul,map_sum,eval_X] at ht hs
    let f := fun r => vertexJet a (X (r,j) * P) - p (r,j) * vertexJet a P
    have hz : ∑ r, f r = 0 := by
      simp only [f,Finset.sum_sub_distrib,← Finset.sum_mul,ht,hs,zero_mul,sub_self]
    rw [Finset.sum_eq_single v (fun r _ hr => sub_eq_zero.mpr (h.mul_X ha hr j P))
      (by simp)] at hz
    exact sub_eq_zero.mp hz
  exact h.mul_X ha hi j P

theorem EigenNearDiagonal.eval (h : EigenNearDiagonal a v p) (ha : IsTestData a)
    (hp : Conserved p) (P : Jets (Fin k) H) :
    vertexJet a P = MvPolynomial.eval p P * vertexJet a 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval_C,show (C c : Jets (Fin k) H) = c • 1 by rw [smul_eq_C_mul,mul_one],
      map_smul,smul_eq_mul]
  | add P Q h1 h2 => rw [map_add,h1,h2,map_add,add_mul]
  | mul_X P i h1 =>
    rcases i with ⟨i,j⟩
    rw [mul_comm P,h.all_X ha hp,h1,map_mul,eval_X,mul_assoc]

end HTProof.Pairing
end
