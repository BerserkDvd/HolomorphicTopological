module

public import HTProof.Fields.WickWeights
public import HTProof.Fields.InputPermutation

/-!
# Parity of the marked input

Layer F, statement F1. The Laman edge count makes the output of the
inner bracket odd relative to the inputs. Adjoining θ restores input
parity d. Consequently permuting the outer slots, including the
marked one, has the ordinary block sign of degree d.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Koszul

variable {n l H T : ℕ} {w : Fin l → Fin (n+1)} {s : Finset (Fin l)}
  (p : Matching w) (B : Finset (Fin (n+1)))

noncomputable def atBlock (s : Finset (Fin l)) :=
  s.filter fun i => w i ∈ B ∧ rankOf p i ∉ marked ((graph p).edgeSet B)

theorem inner_parity (hd : 0 < H + T) (hw : Parity s w (H+T))
    (he : EdgeParity s (rankOf p) (H+T)) (hl : ((graph p).induced B).Laman H T) :
    (-1 : ℂ) ^ (atBlock p B s).card = (-1 : ℂ) ^ (H+T+1) := by
  let E := (graph p).edgeSet B
  let D := s.filter fun i => rankOf p i ∈ marked E
  have hc : D.card + (atBlock p B s).card = (s.filter fun i => w i ∈ B).card := by
    have ht := Finset.card_filter_add_card_filter_not
      (s := s.filter fun i => w i ∈ B) (fun i => rankOf p i ∈ marked E)
    have heq : (s.filter fun i => w i ∈ B).filter (fun i => rankOf p i ∈ marked E) = D := by
      ext i
      simp only [D, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,rank_inside p B i h.2⟩,h.2⟩⟩
    rw [heq, Finset.filter_filter] at ht
    exact ht
  have hv := fibres_pow s w B
  unfold Parity at hw
  simp only [hw, Finset.prod_const, ← pow_mul] at hv
  have hm := fibres_pow s (rankOf p) (marked E)
  unfold EdgeParity at he
  rw [marked, Finset.prod_map] at hm
  simp only [Fin.coe_castSuccEmb, he, Finset.prod_const, ← pow_mul] at hm
  have ht : (H+T)*B.card = (H+T-1)*E.card + (H+T+1) := by
    have h := ((graph p).tau_induced_univ B (H := H) (T := T)).symm.trans hl.1
    rw [tau, ← edgeSet_card] at h
    unfold E
    zify [hd]
    push_cast at h
    linarith
  rw [← hc, pow_add, ht, pow_add] at hv
  exact mul_left_cancel₀ (pow_ne_zero D.card (by norm_num : (-1 : ℂ) ≠ 0))
    (hv.trans (congrArg (fun t => t * (-1 : ℂ)^(H+T+1)) hm.symm))

/-- Insert one new odd label for θ, leaving all uncontracted labels fixed. -/
noncomputable def markedOdd (s : Finset (Fin l)) : Finset (Fin (l+1)) :=
  insert (Fin.last l) ((s.filter fun i => rankOf p i ∉ marked ((graph p).edgeSet B)).map
    Fin.castSuccEmb)

noncomputable def markedOwner (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1))) :
    Fin (l+1) → Fin (Bᶜ.card+1) :=
  Fin.snoc (α := fun _ => Fin (Bᶜ.card+1)) (collapse B ∘ w) (Fin.last _)

theorem marked_parity (hd : 0 < H + T) (hw : Parity s w (H+T))
    (he : EdgeParity s (rankOf p) (H+T)) (hl : ((graph p).induced B).Laman H T) :
    Parity (markedOdd p B s) (markedOwner w B) (H+T) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hc : count (markedOdd p B s) (markedOwner w B) (Fin.last _) =
        (atBlock p B s).card + 1 := by
      have hf : (markedOdd p B s).filter (fun i => markedOwner w B i = Fin.last _) =
          insert (Fin.last l) ((atBlock p B s).map Fin.castSuccEmb) := by
        ext i
        rw [Finset.mem_filter]
        refine Fin.lastCases ?_ (fun v => ?_) i
        · simp [markedOdd, markedOwner]
        · simp [markedOdd, markedOwner, atBlock, and_comm, and_left_comm]
      rw [count, hf, Finset.card_insert_of_notMem (by simp), Finset.card_map]
    rw [hc, pow_succ, inner_parity p B hd hw he hl, pow_succ, mul_assoc]
    simp
  · have hf : (markedOdd p B s).filter (fun v => markedOwner w B v = i.castSucc) =
        (s.filter fun v => w v = (outerVertex B i).val).map Fin.castSuccEmb := by
      ext v
      rw [Finset.mem_filter]
      refine Fin.lastCases ?_ (fun x => ?_) v
      · simp [markedOdd, markedOwner, (Fin.castSucc_lt_last i).ne.symm]
      · have ho := Finset.mem_compl.mp (outerVertex B i).prop
        have h : collapse B (w x) = i.castSucc ↔ w x = (outerVertex B i).val := by
          rw [← collapse_outer B i, collapse_eq]
          simp [ho]
        have hn (hx : w x = (outerVertex B i).val) :
            rankOf p x ∉ marked ((graph p).edgeSet B) := fun h' =>
          ho (hx ▸ rank_inside p B x h')
        simp [markedOdd, markedOwner, h]
        tauto
    rw [count, hf, Finset.card_map]
    exact hw _

theorem marked_sign (hd : 0 < H + T) (hw : Parity s w (H+T))
    (he : EdgeParity s (rankOf p) (H+T)) (hl : ((graph p).induced B).Laman H T)
    (σ : Equiv.Perm (Fin (Bᶜ.card+1))) :
    signs (markedOdd p B s) (grouped (markedOwner w B)) (grouped (σ ∘ markedOwner w B)) =
      permSign σ (H+T) :=
  signs_grouped_perm (marked_parity p B hd hw he hl) σ

noncomputable def innerRanks (w : Fin l → Fin (n+1)) (B : Finset (Fin (n+1)))
    (hb : B.Nonempty) (i : Fin l) : Fin B.card :=
  if h : w i ∈ B then (innerVertex B).symm ⟨w i,h⟩ else ⟨0,Finset.card_pos.mpr hb⟩

theorem inner_ranks_parity (hb : B.Nonempty) {d : ℕ} (hw : Parity s w d) :
    Parity (s.filter fun i => w i ∈ B) (innerRanks w B hb) d := by
  intro j
  have he : (s.filter fun i => w i ∈ B).filter (fun i => innerRanks w B hb i = j) =
      s.filter (fun i => w i = (innerVertex B j).val) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases hi : w i ∈ B
    · rw [innerRanks, dite_eq_left hi, OrderIso.symm_apply_eq, Subtype.ext_iff]
      simp [hi]
    · have hn : w i ≠ (innerVertex B j).val := fun h => hi (h.symm ▸ (innerVertex B j).prop)
      simp [hi,hn]
  rw [count, he]
  exact hw _

/-- Koszul signs of the two actual permutations on the original
odd letters and the surviving letters augmented by θ. -/
noncomputable def orderSigns (s : Finset (Fin l)) (π : Equiv.Perm (Fin B.card))
    (σ : Equiv.Perm (Fin (Bᶜ.card+1))) : ℂ :=
  signs (markedOdd p B s) (grouped (markedOwner w B)) (grouped (σ ∘ markedOwner w B)) *
    if hb : B.Nonempty then
      signs (s.filter fun i => w i ∈ B) (grouped (innerRanks w B hb))
        (grouped (π ∘ innerRanks w B hb))
    else 1

theorem orderSigns_eq (hd : 0 < H + T) (hw : Parity s w (H+T))
    (he : EdgeParity s (rankOf p) (H+T)) (hl : ((graph p).induced B).Laman H T)
    (hb : B.Nonempty) (π : Equiv.Perm (Fin B.card)) (σ : Equiv.Perm (Fin (Bᶜ.card+1))) :
    orderSigns p B s π σ = permSign σ (H+T) * permSign π (H+T) := by
  rw [orderSigns, marked_sign p B hd hw he hl, dite_eq_left hb,
    signs_grouped_perm (inner_ranks_parity B hb hw)]

end HTProof.Pairing
