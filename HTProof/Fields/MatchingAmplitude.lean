module

public import HTProof.Fields.ExteriorLetters
public import HTProof.Fields.ConnectedAmplitude
public import HTProof.Fields.WordPermutation

/-!
# Independence of the enumeration of a connected matching

Layer F, for F1 and D3. Keep an arbitrary numbering of the letters.
When the numbering changes, the edge signs and the sign on free
letters cancel those from the Wick factor. Only the order within
each vertex can contribute a sign.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct MvPolynomial Operator
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T n l : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

namespace Reindex

variable (u : Reindex w w' π) (p : Matching w)

theorem move_src (i) : (graph (u.move p)).src (u.edges p i) =
    ((graph p).orient (turned π p)).src i := by
  by_cases hi : i ∈ turned π p <;> simp [graph,orient,u.oriented_edge,hi,u.owner]

theorem move_tgt (i) : (graph (u.move p)).tgt (u.edges p i) =
    ((graph p).orient (turned π p)).tgt i := by
  by_cases hi : i ∈ turned π p <;> simp [graph,orient,u.oriented_edge,hi,u.owner]

theorem move_connected : (graph (u.move p)).Connected ↔ (graph p).Connected := by
  have he : (graph (u.move p)).Adj = ((graph p).orient (turned π p)).Adj := by
    funext i j
    apply propext
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨v,rfl⟩ := (u.edges p).surjective e
      rw [u.move_src,u.move_tgt] at he
      exact ⟨v,he⟩
    · rintro ⟨e,he⟩
      exact ⟨u.edges p e,by rw [u.move_src,u.move_tgt]; exact he⟩
  rw [Connected,he,orient_adj]
  rfl

theorem move_unused : (unused (u.move p)).card = (unused p).card := by
  simpa using (Fintype.card_congr (u.free p)).symm

end Reindex

namespace Operator.PairingData

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (a : Fin l → ι) (L : ℝ) (b : R)

def matchingAmplitude (p : Matching w) : Jets (Fin l) H →ₗ[ℂ] Response σ R :=
  if (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      (TensorProduct.mk ℂ (Grassmann σ) R |>.flip
        (h ^ loops (n+1) p.val.card * b)).comp
        ((φ.exteriorValue (a ∘ freeLabel p) (freeOwner p) (graph p) L).comp
          (arrange p).toLinearMap)
  else 0

theorem matchingAmplitude_eq (p : Matching w) (U : Jets (Fin l) H) :
    G.matchingAmplitude φ h a L b p U =
      if (graph p).Connected ∧ 0 < (unused p).card then
        wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
          (φ.exteriorValue (a ∘ freeLabel p) (freeOwner p) (graph p) L (arrange p U) ⊗ₜ[ℂ]
            (h ^ loops (n+1) p.val.card * b)) else 0 := by
  rw [matchingAmplitude]
  split <;> rfl

theorem matchingAmplitude_move (hG : G.fields.Compatible) (hd : 0 < H+T)
    (u : Reindex w w' π) (p : Matching w) (U : Jets (Fin l) H) :
    G.matchingAmplitude φ h (a ∘ π.symm) L b (u.move p) (rename (Prod.map π id) U) =
      withinSign (oddPlaces G.odd a) w π • G.matchingAmplitude φ h a L b p U := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [matchingAmplitude_eq,matchingAmplitude_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [ite_eq_left (hm.mpr hp),ite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hc : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    rw [u.arrange_move,φ.exterior_move _ _ _ _ hp.2 hd _ _ _ (u.move_src p) (u.move_tgt p)
      _ _ _ hb hr,oddPlaces_move,
      u.factor (s := oddPlaces G.odd a) p (G.fields.pair_parity a) (G.fields.transports a hG π),
      show oddPlaces G.odd (a ∘ freeLabel p) = freeOdd p (oddPlaces G.odd a) from
        G.fields.free_odd a p,← TensorProduct.smul_tmul',
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hc],
      smul_smul,smul_smul]
    congr 1
    have ha := edgeOrder_sq (u.edges p) (H+T)
    have ho := orientation_sq (Reindex.turned π p) (H+T)
    have hf := letterSign_sq (freeOdd p (oddPlaces G.odd a)) (u.free p)
    generalize edgeOrder (u.edges p) (H+T) = x, orientation (Reindex.turned π p) (H+T) = y,
      letterSign (freeOdd p (oddPlaces G.odd a)) (u.free p) = z at *
    linear_combination withinSign (oddPlaces G.odd a) w π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p * (y^2*z^2*ha + z^2*ho + hf)
  · rw [ite_eq_right (mt hm.mp hp),ite_eq_right hp,smul_zero]

end Operator.PairingData
end HTProof.Pairing
end
