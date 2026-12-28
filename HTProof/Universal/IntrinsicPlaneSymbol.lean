module

public import HTProof.Universal.IntrinsicPlane
public import HTProof.Universal.GraphIPolynomial

/-!
# Momentum symbol of a projective mixed graph

Section 7, U6. At zero shifts, each holomorphic derivative word
contributes a homogeneous polynomial. The variables are tangent
momenta and the normal momenta of unconfined vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann MeasureTheory
variable {b k l p : ℕ} (A : Graph (n+1) (m+1)) (B : Graph (p+1) b)
  (j : Fin b ↪ Fin (m+1)) (t s : ℕ)
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin b × Fin r)
  (hg : A.Connected) (hb : B.Connected)

abbrev Modes (n p h r : ℕ) := (Fin n × Fin h) ⊕ (Fin p × Fin r)

def momenta (lam : Fin n → Fin h → ℂ) (mu : Fin p → Fin r → ℂ) : Modes n p h r → ℂ :=
  Sum.elim (Function.uncurry lam) (Function.uncurry mu)

def degree (n p m b h r k l : ℕ) :=
  (k + h*m - h*n) + (l + r*b - r*p)

include hg hb in
theorem face_symbol (e : Fin (m+1)) {x : Times m} (hx : x ∈ timeCube m) :
    ∃ P : MvPolynomial (Modes n p h r) ℂ, P.IsHomogeneous (degree n p (m+1) b h r k l) ∧
      ∀ lam mu, faceDensity A B j lam mu 0 0 q u t s e x =
        MvPolynomial.eval (momenta lam mu) P := by
  let y := faceTimes e x
  have hy : ∀ i, 0 < y i := faceTimes_pos e hx
  have hv : ∀ i, 0 < (y ∘ j) i := fun i => hy _
  choose P hP hp using fun K => A.coeff_omegaD_polynomial hg t K q hy
  choose Q hQ hq using fun U => B.coeff_omegaD_polynomial hb s U u hv
  let c := fun K U => coeff Finset.univ (θ e * (monomial K * Grassmann.ext j (monomial U)))
  let f : Fin n × Fin h → Modes n p h r := Sum.inl
  let g : Fin p × Fin r → Modes n p h r := Sum.inr
  refine ⟨∑ K, ∑ U, MvPolynomial.C (c K U) * (MvPolynomial.rename f (P K) *
    MvPolynomial.rename g (Q U)),?_,fun lam mu => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun K _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun U _ => ?_
    have h1 := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := f) (hP K)
    have h2 := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := g) (hQ U)
    simpa [degree] using (MvPolynomial.isHomogeneous_C (Modes n p h r) (c K U)).mul (h1.mul h2)
  · have hex {a : ℕ} (w : Grassmann (Fin a)) : w = ∑ I, coeff I w • monomial I :=
      (monomial.sum_repr w).symm
    rw [faceDensity,omega,hex (A.omegaD t lam 0 q y),hex (B.omegaD s mu 0 u (y ∘ j))]
    simp only [map_sum,Finset.sum_mul,Finset.mul_sum,map_smul,smul_mul_assoc,mul_smul_comm,
      smul_eq_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_rename]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun U _ => ?_
    rw [hp K lam,hq U mu,mul_left_comm,← mul_assoc,mul_comm]
    rfl

end HTProof.Graph.Defect.Intrinsic
end
