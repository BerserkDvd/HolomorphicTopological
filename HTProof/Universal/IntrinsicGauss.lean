module

public import HTProof.Universal.IntrinsicClosed

/-!
# Gaussian bounds for the form of a graph with bulk and defect edges

Layer U, for statements U1 and U8(c) of `SPEC.md` with a defect (section 7).

The form `source` of a graph is the test form times the propagators and the factors of the
derivatives in the shifts. It is extended from the configurations with the vertices in `D` on the
defect to all positions, with a Gaussian in all directions for every edge. The theorem `gauss` says
that the coefficients of this form and their first derivatives have Gaussian bounds in the
positions. For this the graph has to be connected, and the test form has compact support in the
position of one vertex. The defect edges change only a constant and a factor of polynomial growth in
the bounds for a graph without a defect.

These bounds allow the differentiation under the integral over the positions and the integration by
parts in `IntrinsicDivergence.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- Every linear functional of the form `source` of a connected graph with a test form is
differentiable at positive times, and the function and its derivative have Gaussian bounds in the
positions, uniformly for the times in a compact set of positive times. -/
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
