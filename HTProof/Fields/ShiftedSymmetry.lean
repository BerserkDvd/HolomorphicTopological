module

public import HTProof.Fields.EtaShift
public import HTProof.Fields.WordPermutation

/-!
# Symmetry of the shifted Taylor inputs

Layers F and D, statements F1 and D1. An original coefficient
passes the output weight by supercommuting with the original
factors and commuting with the loop weight. The shift adds one
more crossing. Two shifted coefficients multiply to zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul OddExtension
open scoped Classical

variable {R ι β : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (τ : R →ₐ[ℂ] R)

theorem OddExtension.raised_cross (p a b : ℕ) (x y : R)
    (ht : τ x = (-1 : ℂ)^a • x) (hx : x*y = interchange a b • (y*x)) :
    includeBase τ x * raised τ p true y =
      interchange a (b+1) • (raised τ p true y * includeBase τ x) := by
  have he : theta R * includeBase τ x = interchange 1 a • (includeBase τ x * theta R) := by
    rw [theta_mul,ht,map_smul,smul_mul_assoc,interchange,one_mul]
  rw [raised,ite_eq_left rfl,mul_smul_comm,← mul_assoc,reverse_exchange _ _ _ _ he,smul_mul_assoc,
    mul_assoc,← map_mul,hx,map_smul,map_mul,mul_smul_comm,← mul_assoc,smul_mul_assoc,
    smul_comm (interchange a (b+1)),smul_smul (interchange a 1),interchange_add,mul_comm (interchange a 1)]

theorem OddExtension.raised_pair (p q : ℕ) (x y : R) :
    raised τ p true x * raised τ q true y = 0 := by
  rw [raised,raised,ite_eq_left rfl,ite_eq_left rfl,smul_mul_assoc,mul_smul_comm,theta_mul,
    mul_assoc,← mul_assoc (theta R),← pow_two,theta_sq,zero_mul,mul_zero,smul_zero,smul_zero]

namespace Operator.PairingData

open JetWord

variable (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (X : β → JetWord ι H)
  (v : β → ℕ) (c : β → R) (b : ℕ)

private theorem pass_weight {m : ℕ} (f t : Fin m → ℕ) (r : Fin m → R)
    (x y : R) (a : ℕ) (z w : ℂ) (hy : Commute y x)
    (hr : ∀ j, x * r j = interchange a (t j) • (r j * x)) :
    x * (z • w • (y * collect f t r Finset.univ)) =
      interchange a (∑ j, t j) • ((z • w • (y * collect f t r Finset.univ)) * x) := by
  rw [mul_smul_comm,mul_smul_comm,← mul_assoc,← hy.eq,mul_assoc,
    pass_collect f t r x a hr,mul_smul_comm,← mul_assoc,smul_mul_assoc,smul_mul_assoc,
    smul_comm (interchange _ _),smul_comm (interchange _ _)]

theorem etaCoeff_cross (hh : ∀ x, Commute h x)
    (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))
    (i : β) (s : G.EtaIndex X b) :
    c i * G.etaCoeff h X v c b s =
      interchange (v i) (G.etaDegree X v b s) • (G.etaCoeff h X v c b s * c i) := by
  unfold etaCoeff matchCoeff matchWeight etaDegree
  exact pass_weight _ (v ∘ s.2.1) (c ∘ s.2.1) (c i) _ (v i) _ _
    ((hh (c i)).pow_left _) (fun j => hr i (s.2.1 j))

include hd in
theorem shifted_parity
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (i : β ⊕ G.EtaIndex X b) :
    (-1 : ℂ)^(degree G.odd (Sum.elim X (G.etaWord X b) i) +
      shiftedDegree v (G.etaDegree X v b) i) = (-1 : ℂ)^(H+T) := by
  cases i with
  | inl j => exact hp j
  | inr s =>
    change (-1 : ℂ)^(degree G.odd (G.etaWord X b s) + (G.etaDegree X v b s + 1)) = _
    rw [← add_assoc,pow_succ,G.etaWord_parity X v b hd hp,pow_succ,mul_assoc,
      neg_mul_neg,one_mul,mul_one]

theorem shifted_commutes (hh : ∀ x, Commute h x)
    (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)
    (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))
    (i j : β ⊕ G.EtaIndex X b) :
    let d := shiftedDegree v (G.etaDegree X v b)
    let z := G.shiftedCoeff τ X c (G.etaWord X b) (G.etaCoeff h X v c b)
    z i * z j = interchange (d i) (d j) • (z j * z i) := by
  have hx (i : β) (s : G.EtaIndex X b) :=
    raised_cross τ (degree G.odd (G.etaWord X b s)) _ _ _ _ (ht i)
      (G.etaCoeff_cross h X v c b hh hr i s)
  cases i <;> cases j
  · rename_i i j
    change includeBase τ (c i) * includeBase τ (c j) =
      interchange (v i) (v j) • (includeBase τ (c j) * includeBase τ (c i))
    rw [← map_mul,hr,map_smul,map_mul]
  · exact hx _ _
  · exact reverse_exchange _ _ _ _ (hx _ _)
  · simp only [shiftedCoeff,Sum.elim_inr,Sum.isRight_inr,raised_pair,smul_zero]

end Operator.PairingData
end HTProof.Pairing
end
