module

public import HTProof.Universal.IntrinsicClosed

/-!
# First derivative bounds on the ambient extension

Section 7, U1 and U8(c). The edge colors change only the polynomial
factor and a scalar in the ambient Gaussian majorant.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

theorem gauss (hg : G.Connected) (ha : IsTestData a)
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) :
    Gauss1 (posTimes m) (fun p => l (source G E u a p)) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  let c := ∏ e, adjust E t s e
  let L := fun I : Finset (PosDir n (h+r) (t+s)) =>
    l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (monomial I))
  have ht : ∀ I, Gauss1 (posTimes m) (fun p : X n m h t r s =>
      (Form.coeff I a p.1 * G.lift.anchoredWeight 0 0 p) *
        (mult G E u t s p * (c * L I ((blocks G E h t r s).prod p)))) :=
    fun I => (G.lift.gauss1_envelope_weight (pin v) (hg.lift_append_pin v)
      (fun _ => one_pos) (hv I)).mul_poly1 ((poly_mult G E u).mul
        ((Poly1.const c).mul ((poly G E).linear_apply (L I))))
  have he (p : X n m h t r s) : l (source G E u a p) =
      ∑ I, (Form.coeff I a p.1 * G.lift.anchoredWeight 0 0 p) *
        (mult G E u t s p * (c * L I ((blocks G E h t r s).prod p))) := by
    rw [source,Form.eq_sum_coeff a p.1,map_sum,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [kernel,Pi.mul_apply,Form.ofFun,← Algebra.smul_def,map_smul,smul_mul_assoc,
      mul_smul_comm,smul_eq_mul,weight,c,L,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    ring
  simp_rw [he]
  exact Gauss1.sum _ _ fun I _ => ht I

end HTProof.Graph.Defect.Intrinsic
end
