module

public import HTProof.Fields.GradientDet
public import HTProof.Universal.GraphCycleWeight

/-!
# The contraction along a closed loop

Layer F of `SPEC.md`, section 4.2. Let `T = 0`, and let the graph of a pairing be a closed loop
through all `H+1` vertices (`Graph.ClosedLoop`). If the paired letters have no derivatives, the
contraction multiplies the free letters by the weight of the graph at zero shift, `± det / H!`,
where the determinant is that of the total momenta of the free letters at all vertices but the last
(`applyI_closedLoop`, `vertexDet`). If one letter is free at each vertex, it is the determinant of
the momenta of these letters (`vertexDet_id`), as in the operator `Operator.gradientDet`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial
open scoped Classical

variable {H k : ℕ}

/-- The determinant of the total momenta of the free letters at all vertices but the last. -/
def vertexDet (r : Fin k → Fin (H + 1)) : Jets (Fin k) H :=
  (Matrix.of fun v a : Fin H =>
    ∑ i, if r i = v.castSucc then (X (i, a) : Jets (Fin k) H) else 0).det

theorem vertexDet_id (H : ℕ) : vertexDet (id : Fin (H + 1) → Fin (H + 1)) = momentumDet H := by
  rw [vertexDet, momentumDet]
  congr 1
  ext1 v a
  simp

/-- The contraction along a closed loop through all vertices, if the edges `J 0, J 1, …` are in
increasing order. -/
theorem applyI_closedLoop {m : ℕ} {G : Graph (H + 1) m} {σ : Equiv.Perm (Fin (H + 1))}
    {J : Fin (H + 1) ≃ Fin m} (h : G.ClosedLoop σ J) (hJ : StrictMono J)
    (r : Fin k → Fin (H + 1)) : applyI G 0 r 1 =
      ((∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ H) * (H.factorial : ℂ)⁻¹) • vertexDet r := by
  obtain rfl : m = H + 1 := by simpa using (Fintype.card_congr J).symm
  have hs : Equiv.Perm.sign J = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    exact Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun u hu =>
      ite_eq_left (hJ (Finset.mem_Ioi.mp hu))
  rw [applyI_eq _ h.connected h.laman]
  refine MvPolynomial.funext fun x => ?_
  rw [eval_contract, amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  refine (h.Iz_eq (sources r x)).trans ?_
  rw [hs, smul_eval, vertexDet, RingHom.map_det, div_eq_inv_mul, ← mul_assoc, Units.val_one,
    Int.cast_one, one_pow, one_mul]
  congr 2
  ext v a
  simp [sources, remainder, apply_ite (MvPolynomial.eval x)]

end HTProof.Pairing
end
