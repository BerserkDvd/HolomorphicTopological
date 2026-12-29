module

public import HTProof.Fields.IntrinsicReindexWick
public import HTProof.Fields.IntrinsicReindexExterior
public import HTProof.Fields.IntrinsicVolumeAmplitude

/-!
# The sum over the matchings for another order of the letters

Layer F, for statement D8 of `SPEC.md`, section 7. If the letters are listed in another order and
stay at their vertices, the sum `amplitude` over the matchings changes only by the signs of the
permutations of the odd letters at each vertex (`amplitude_reindex`). The signs for the reversal and
the renumbering of the edges occur in the amplitudes of the graphs and in the Wick factors, and they
compensate each other. The propagators of the bulk and of the defect are assumed to be graded
symmetric.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
open HTProof.Pairing.Defect.Intrinsic.Momentum
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))

variable (b : R) (a : Fin l → ι ⊕ κ) {w w' : Fin l → Fin (n+1)}

/-- The contribution of a matching for another order of the letters. It changes by the signs of the
permutations of the odd letters at each vertex. -/
theorem matching_reindex (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) {π : Equiv.Perm (Fin l)}
    (u : Reindex w w' π) (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matching G A φ ℏ L D b (a ∘ π.symm) (u.move p) (rename (Prod.map π id) U) =
      withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π • matching G A φ ℏ L D b a p U := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [matching_eq,matching_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [ite_eq_left (hm.mpr hp),ite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hx := Transfer.reindex_exterior φ _ _ D _ _ L hp.2 (allowed D w a p)
      (Reindex.turned π p) (graph (u.move p)) _ (u.edges p)
      (u.move_src p) (u.move_tgt p) (colors_reindex D a u p) (u.free p) _ _ hb hr (arrange p U)
    have hc : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    rw [u.arrange_move,wick_transport G A D a u p hG hA hd,
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hc]]
    apply cancel_sign
    · rw [mul_mul_mul_comm,letterSign_sq,reversal_sq,one_mul]
    · rw [TensorProduct.smul_tmul',TensorProduct.smul_tmul',TensorProduct.smul_tmul',hx]
  · rw [ite_eq_right (mt hm.mp hp),ite_eq_right hp,smul_zero]

/-- **The sum over the matchings for another order of the letters.** The permutation `π` maps the
letter `i` at the vertex `w i` to a letter at the same vertex. -/
theorem amplitude_reindex (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) {π : Equiv.Perm (Fin l)}
    (u : Reindex w w' π) (U : Jets (Fin l) (h+r)) :
    amplitude G A φ ℏ L D b w' (a ∘ π.symm) (rename (Prod.map π id) U) =
      withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π • amplitude G A φ ℏ L D b w a U := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,← Equiv.sum_comp u.equiv,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => matching_reindex G A φ ℏ L D b a hG hA hd u p U
end HTProof.Pairing.Defect.Intrinsic.Volume
end
