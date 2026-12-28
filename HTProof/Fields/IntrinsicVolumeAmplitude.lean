module

public import HTProof.Fields.IntrinsicVolumeExchange

/-!
# The two-species volume amplitude respects local jet relations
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

variable (b : R) (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)}

def matching (p : Matching w) : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  let E := colors D w a p
  if (graph p).Connected ∧ 0 < (unused p).card then
    (sign D E 0 h t r s * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (pair G A D w a) p) •
      (TensorProduct.mk ℂ (Grassmann σ) R |>.flip (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((Transfer.exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p) E L).comp
          (arrange p).toLinearMap)
  else 0

theorem matching_eq (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matching G A φ ℏ L D b a p U =
      if (graph p).Connected ∧ 0 < (unused p).card then
        (sign D (colors D w a p) 0 h t r s *
          wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
          (Transfer.exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p)
            (colors D w a p) L (arrange p U) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b))
      else 0 := by
  unfold matching
  dsimp only
  split <;> rfl

def amplitude (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  ∑ p : Matching w, matching G A φ ℏ L D b a p

theorem amplitude_total (hn : 0 < n) (hm : D.Nonempty) (hd : 0 < h+t) (hc : 0 < r+s)
    (hL : 0 < L) (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
    (P : Jets (Fin l) (h+r)) :
    amplitude G A φ ℏ L D b w a (atInput w v j * P) = 0 := by
  rw [amplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matching_eq]
  split
  · rename_i hp
    have hpos : 0 < p.val.card := by
      have ht := edge_bound _ hp.1
      omega
    rw [map_mul,arrange_input,Transfer.exteriorValue_total hd hc hL φ _ _ D _ _ hp.2 hp.1
      hpos hm (allowed D w a p) v j hv,TensorProduct.zero_tmul,smul_zero]
  · rfl

private theorem cancel_sign {M : Type} [AddCommGroup M] [Module ℂ M]
    (o o' τ u f z : ℂ) (x y : M) (hu : u*u = 1) (he : (τ*o') • y = u • (o • x)) :
    (o' * (f*z*(τ*u))) • y = f • ((o*z) • x) := by
  rw [show o'*(f*z*(τ*u)) = f*z*u*(τ*o') by ring,mul_smul,he,smul_smul,smul_smul,
    smul_smul,show f*z*u*u = f*z by rw [mul_assoc,hu,mul_one],mul_assoc,mul_comm z o]

theorem matching_move (hd : 0 < h+t) {π : Equiv.Perm (Fin l)}
    (u : Reindex w w π) (hv : Within w π) (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matching G A φ ℏ L D b (a ∘ π.symm) (u.move p) (rename (Prod.map π id) U) =
      letterSign (oddPlaces (Sum.elim G.odd A.odd) a) π • matching G A φ ℏ L D b a p U := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [matching_eq,matching_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [ite_eq_left (hm.mpr hp),ite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hx := Transfer.exterior_move φ _ _ D _ _ L hp.2 (allowed D w a p)
      (graph (u.move p)) _ (u.edges p)
      (fun i => by rw [u.move_src,turned_empty p hv]; simp [orient])
      (fun i => by rw [u.move_tgt,turned_empty p hv]; simp [orient])
      (colors_move D a u p hv) (u.free p) _ _ hb hr (arrange p U)
    have hc : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    rw [u.arrange_move,turned_empty p hv,colored_wick_move G A D a u p hv hd,
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hc]]
    apply cancel_sign
    · exact letterSign_sq _ _
    · rw [TensorProduct.smul_tmul',TensorProduct.smul_tmul',TensorProduct.smul_tmul',hx,freeSign]
  · rw [ite_eq_right (mt hm.mp hp),ite_eq_right hp,smul_zero]

theorem amplitude_move (hd : 0 < h+t) {π : Equiv.Perm (Fin l)}
    (u : Reindex w w π) (hv : Within w π) (U : Jets (Fin l) (h+r)) :
    amplitude G A φ ℏ L D b w (a ∘ π.symm) (rename (Prod.map π id) U) =
      letterSign (oddPlaces (Sum.elim G.odd A.odd) a) π • amplitude G A φ ℏ L D b w a U := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,← Equiv.sum_comp u.equiv,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => matching_move G A φ ℏ L D b a hd u hv p U

end HTProof.Pairing.Defect.Intrinsic.Volume
end
