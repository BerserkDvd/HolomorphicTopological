module

public import HTProof.Fields.IntrinsicLambdaEdgeTest
public import HTProof.Fields.IntrinsicJetPolynomial
public import HTProof.Fields.MatchingAmplitude

/-!
# Comparing two colourings of a Wick contraction

A reordering within a vertex can permute the edges but cannot reverse
one. After the surviving letters have been accounted for, only a scalar
comparison of the weighted collision values remains.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

variable (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  [Ring R] [Algebra ℂ R] (ℏ b : R) (μ : Fin (n+1) → Lambda.Mom (h+r))
  (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w π) (p : Matching w)

theorem turned_empty (hv : Within w π) : Reindex.turned π p = ∅ := by
  ext i
  have he := (hv.across _ _ (p.prop.separate _ (label_mem p i))).mpr
    (p.prop.ordered _ (label_mem p i))
  simp [Reindex.turned,he.not_gt]

def scalar :=
  χ D (graph p) (colors D w a p) *
    wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p

def freeSign :=
  letterSign (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p)

def MatchingTest (ε : ℂ) :=
  EdgeTest h t r s D (graph p) (colors D w a p) (graph (u.move p))
    (colors D w (a ∘ π.symm) (u.move p)) (u.edges p) ∅
    (freeSign G A a u p * (ε * scalar D G A χ a p))
    (scalar D G A χ (a ∘ π.symm) (u.move p))

theorem contribution_eq (P : Jets (Fin l) (h+r)) :
    contribution D hd hu hc G A χ ℏ b μ a p P =
      if hp : (graph p).Connected ∧ 0 < (unused p).card then
        scalar D G A χ a p •
          (exterior G.odd A D hc hd hu μ (a ∘ freeLabel p) (freeOwner p) hp.2
            (graph p) (colors D w a p) hp.1 (allowed D w a p) (arrange p P) ⊗ₜ[ℂ]
              (ℏ ^ loops (n+1) p.val.card * b))
      else 0 := by
  rw [contribution]
  split <;> rfl

theorem contribution_move (hv : Within w π) (ε : ℂ)
    (he : (graph p).Connected → 0 < (unused p).card → MatchingTest D G A χ a u p ε)
    (P : Jets (Fin l) (h+r)) :
    contribution D hd hu hc G A χ ℏ b μ (a ∘ π.symm) (u.move p)
      (rename (Prod.map π id) P) =
    ε • contribution D hd hu hc G A χ ℏ b μ a p P := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [contribution_eq,contribution_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [dite_eq_left (hm.mpr hp),dite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hcard : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    have ht := exterior_move G.odd A D hc hd hu μ (a ∘ freeLabel p) (freeOwner p) hp.2
      (graph p) (colors D w a p) hp.1 (allowed D w a p)
      (graph (u.move p)) _ (hm.mpr hp).1 (allowed D w (a ∘ π.symm) (u.move p))
      (u.edges p) ∅ _ _ (he hp.1 hp.2) (u.free p) _ _ (hm.mpr hp).2 hb hr (arrange p P)
    have hs : freeSign G A a u p * freeSign G A a u p = 1 := letterSign_sq _ _
    unfold freeSign at hs
    unfold freeSign at ht
    rw [smul_smul,← mul_assoc,hs,one_mul] at ht
    rw [u.arrange_move,turned_empty p hv,smul_smul ε,TensorProduct.smul_tmul',
      TensorProduct.smul_tmul',ht,show loops (n+1) (u.move p).val.card =
        loops (n+1) p.val.card by rw [hcard]]
  · rw [dite_eq_right (mt hm.mp hp),dite_eq_right hp,smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
