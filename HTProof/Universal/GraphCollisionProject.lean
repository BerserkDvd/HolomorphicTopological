module

public import HTProof.Universal.GraphCollisionFactors
public import HTProof.Universal.GraphCollisionTimeSign

/-!
# Projecting the inner factor onto relative coordinates

Layer U, statement U8(d). With arbitrary quotient factors on either
side, the marked coefficient sees only the relative part of the inner
propagators. Thus their root can be set to zero in the Berezin integral.
-/

@[expose] public section

namespace HTProof.Graph.Split

open GraphDir

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) (e : Fin (a + 1))

theorem mem_relDir (j : GraphDir s (a + 1) H T) :
    j ∈ fibreSet (Finset.univ.erase e) ↔ S.relDir j ∈ fibreSet (Finset.univ.erase (S.ein e)) := by
  rcases GraphDir.cases j with ⟨v,c,rfl⟩|⟨i,rfl⟩
  · rw [S.relDir_pos]
    exact iff_of_true (pos_mem_fibreSet _ _ _) (pos_mem_fibreSet _ _ _)
  · rw [S.relDir_time, time_mem_fibreSet, time_mem_fibreSet]
    simp [S.ein_injective.eq_iff]

theorem mem_quotDir (j : GraphDir (r + 1) b H T) :
    j ∈ fibreSet Finset.univ ↔ S.quotDir j ∈ fibreSet (Finset.univ.erase (S.ein e)) := by
  rcases GraphDir.cases j with ⟨v,c,rfl⟩|⟨i,rfl⟩
  · rw [S.quotDir_pos]
    exact iff_of_true (pos_mem_fibreSet _ _ _) (pos_mem_fibreSet _ _ _)
  · rw [S.quotDir_time, time_mem_fibreSet, time_mem_fibreSet]
    simp [(S.ein_ne_eout e i).symm]

noncomputable def markedFunctional (e : Fin (a + 1)) :=
  Grassmann.coeff (Finset.univ.erase (S.ein e)) ∘ₗ fibreMap (n + 1) (m + 1) H T

theorem inner_length (hl : S.inner.Laman H T) :
    (slotList (a + 1) H T).length = (H + T) * s + (Finset.univ.erase e).card := by
  rw [← List.toFinset_card_of_nodup slotList_nodup, slotList_toFinset]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_sum, S.inner.laman_slot_count hl, Nat.add_sub_cancel]

theorem project_inner (hl : S.inner.Laman H T)
    (D : Finset (Slot (m + 1) H T)) (x y : Grassmann (GraphDir (r + 1) b H T)) :
    S.markedFunctional e (Grassmann.ext S.quotDir x * S.innerSlotForm D * Grassmann.ext S.quotDir y) =
      S.markedFunctional e (Grassmann.ext S.quotDir x *
        Grassmann.ext S.relDir (S.inner.slotForm (S.inR D)) * Grassmann.ext S.quotDir y) := by
  let L := S.markedFunctional (H := H) (T := T) e ∘ₗ
    LinearMap.mulRight ℂ (Grassmann.ext S.quotDir y) ∘ₗ
    LinearMap.mulLeft ℂ (Grassmann.ext S.quotDir x)
  let w := fun i : Slot (a + 1) H T =>
    if i ∈ S.inR D then (timeVec i.1 : GraphDir s (a + 1) H T → ℂ) else S.inner.posE i.1 i.2
  refine Grassmann.apply_prod_project S.relDir_injective L _ slotList_nodup
    (fun z t => ?_) (S.innerFactor D) w (S.innerFactor_rel D)
  let κ := Function.extend S.relDir (fun _ => z) (1 : GraphDir (n + 1) (m + 1) H T → ℂ)
  have hκ : κ ∘ S.quotDir = (1 : GraphDir (r + 1) b H T → ℂ) := by
    funext j
    exact Function.extend_apply' (f := S.relDir (H := H) (T := T))
      (fun _ => z) (1 : GraphDir (n + 1) (m + 1) H T → ℂ)
      (S.quotDir j) fun ⟨i, hi⟩ => S.relDir_ne_quotDir i j hi
  have hq (u : Grassmann (GraphDir (r + 1) b H T)) :
      Grassmann.scale κ (Grassmann.ext S.quotDir u) = Grassmann.ext S.quotDir u := by
    rw [Grassmann.scale_ext S.quotDir_injective, hκ, Grassmann.scale_one]
  have h := coeff_fibreMap_scale (Finset.univ.erase (S.ein e)) κ
    (Grassmann.ext S.quotDir x * t * Grassmann.ext S.quotDir y)
  rw [map_mul (Grassmann.scale κ), map_mul (Grassmann.scale κ), hq, hq, Grassmann.prod_extend_one S.relDir_injective _ _ _
    (S.mem_relDir e), Finset.prod_const, Collision.card_fibreSet, ← S.inner_length e hl] at h
  exact h

theorem marked_slotForm_split (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (hl : S.inner.Laman H T) (D : Finset (Slot (m + 1) H T))
    (hsat : (H + T) * s ≤ (S.inR D)ᶜ.card) (x : Grassmann (GraphDir (r + 1) b H T)) :
    S.markedFunctional e (Grassmann.ext S.quotDir x * G.lift.slotForm D) =
      (-1 : ℂ) ^ S.slotInv H T * S.markedFunctional e
        (Grassmann.ext S.quotDir x * Grassmann.ext S.relDir (S.inner.slotForm (S.inR D)) *
          Grassmann.ext S.quotDir (S.outer.lift.slotForm (S.outR D))) := by
  rw [S.slotForm_split D hi ho hsat, mul_smul_comm, ← mul_assoc, map_smul, smul_eq_mul,
    S.project_inner e hl]

end HTProof.Graph.Split
