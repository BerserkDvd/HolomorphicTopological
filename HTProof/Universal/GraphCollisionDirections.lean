module

public import HTProof.Universal.GraphCollisionBerezin
public import HTProof.Universal.GraphSplitSlots

/-!
# Directions on a collision with a moving root

Layer U, statement U8(d). Split the position generators of a test into
inner relative directions and quotient directions including the root.
The discrepancy in each exterior edge vector lies in the span of the
relative differences.
-/

@[expose] public section

namespace HTProof.Graph.Split

open GraphDir

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) m} (S : G.Split s r a b)

def quotVertex (v : Fin (r + 1)) : Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (S.vout i).castSucc) v

@[simp] theorem quotVertex_last : S.quotVertex (Fin.last r) = Fin.last n := by
  simp [quotVertex]

@[simp] theorem quotVertex_cast (i : Fin r) :
    S.quotVertex i.castSucc = (S.vout i).castSucc := by simp [quotVertex]

theorem quotVertex_rightInverse : Function.RightInverse S.quotVertex (outIdx S.vert) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [outIdx_castSucc]

theorem quotVertex_injective : Function.Injective S.quotVertex :=
  S.quotVertex_rightInverse.leftInverse.injective

theorem vin_ne_quotVertex (i : Fin s) (j : Fin (r + 1)) : (S.vin i).castSucc ≠ S.quotVertex j := by
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [S.vin_ne_vout i j]

def relDir (j : GraphDir s a H T) : GraphDir (n + 1) m H T := Collision.rel (S.dirIn j)

def quotDir (j : GraphDir (r + 1) b H T) : GraphDir (n + 1) m H T :=
  Sum.elim (fun i => pos (S.quotVertex (ofLex i).1) (ofLex i).2) (fun e => time (S.eout e)) (ofLex j)

theorem relDir_pos (v : Fin s) (c : Fin H ⊕ₗ Fin T) :
    S.relDir (pos v c : GraphDir s a H T) = pos (S.vin v).castSucc c := rfl

theorem relDir_time (e : Fin a) : S.relDir (time e : GraphDir s a H T) = time (S.ein e) := rfl

theorem quotDir_pos (v : Fin (r + 1)) (c : Fin H ⊕ₗ Fin T) :
    S.quotDir (pos v c : GraphDir (r + 1) b H T) = pos (S.quotVertex v) c := rfl

theorem quotDir_time (e : Fin b) :
    S.quotDir (time e : GraphDir (r + 1) b H T) = time (S.eout e) := rfl

theorem relDir_injective : Function.Injective (S.relDir (H := H) (T := T)) :=
  Collision.rel_injective.comp S.dirIn_injective

theorem quotDir_injective : Function.Injective (S.quotDir (H := H) (T := T)) := by
  intro i j h
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;>
    rcases GraphDir.cases j with ⟨w,d,rfl⟩|⟨f,rfl⟩
  · rw [quotDir_pos, quotDir_pos, pos_inj] at h
    rw [S.quotVertex_injective h.1, h.2]
  · exact absurd h (pos_ne_time _ _ _)
  · exact absurd h.symm (pos_ne_time _ _ _)
  · rw [quotDir_time, quotDir_time, time_inj] at h
    rw [S.eout_injective h]

theorem relDir_ne_quotDir (i : GraphDir s a H T) (j : GraphDir (r + 1) b H T) :
    S.relDir i ≠ S.quotDir j := by
  intro h
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;>
    rcases GraphDir.cases j with ⟨w,d,rfl⟩|⟨f,rfl⟩
  · rw [relDir_pos, quotDir_pos, pos_inj] at h
    exact S.vin_ne_quotVertex v w h.1
  · exact absurd h (pos_ne_time _ _ _)
  · exact absurd h.symm (pos_ne_time _ _ _)
  · rw [relDir_time, quotDir_time, time_inj] at h
    exact S.ein_ne_eout _ _ h

noncomputable def differenceSpan (H T : ℕ) : Submodule ℂ (GraphDir (n + 1) m H T → ℂ) :=
  Submodule.span ℂ (Set.range fun q : Fin s × (Fin H ⊕ₗ Fin T) =>
    (posVec (S.vin q.1).castSucc q.2 - posVec (Fin.last n) q.2 : GraphDir (n + 1) m H T → ℂ))

theorem finrank_differenceSpan : Module.finrank ℂ (S.differenceSpan H T) ≤ (H + T) * s := by
  refine (finrank_range_le_card (R := ℂ) _).trans (le_of_eq ?_)
  simp [mul_comm]

theorem posVec_sub_quotient (v : Fin (n + 1)) (c : Fin H ⊕ₗ Fin T) :
    posVec v c - posVec (S.quotVertex (outIdx S.vert v)) c ∈ S.differenceSpan H T := by
  induction v using Fin.lastCases with
  | last => simp
  | cast v =>
    rw [outIdx_castSucc]
    rcases hh : S.vert v with i | j
    · have he : S.vin i = v := by rw [vin, ← hh, Equiv.symm_apply_apply]
      exact Submodule.subset_span ⟨(i,c), by simp [he]⟩
    · have he : S.vout j = v := by rw [vout, ← hh, Equiv.symm_apply_apply]
      simp [he]

theorem lift_inner_mem (e : Fin a) (c : Fin H ⊕ Fin T) :
    G.lift.posE (S.ein e) c ∈ S.differenceSpan H T := by
  rw [G.lift_posE]
  have h := (S.differenceSpan H T).sub_mem (S.posVec_sub_quotient (G.src (S.ein e)) (toLex c))
    (S.posVec_sub_quotient (G.tgt (S.ein e)) (toLex c))
  simpa only [ein, S.inner_src, S.inner_tgt, sub_sub_sub_cancel_right] using h

theorem lift_outer_sub_mem (e : Fin b) (c : Fin H ⊕ Fin T) :
    G.lift.posE (S.eout e) c - Grassmann.extLin S.quotDir (S.outer.lift.posE e c) ∈
      S.differenceSpan H T := by
  have hpos (v : Fin (r + 1)) : Grassmann.extLin S.quotDir
      (posVec v (toLex c) : GraphDir (r + 1) b H T → ℂ) = posVec (S.quotVertex v) (toLex c) :=
    Grassmann.extLin_single S.quotDir_injective _ 1
  rw [G.lift_posE, S.outer.lift_posE, map_sub, hpos, hpos, sub_sub_sub_comm]
  exact (S.differenceSpan H T).sub_mem (S.posVec_sub_quotient _ _) (S.posVec_sub_quotient _ _)

theorem lift_inner_rel (e : Fin a) (c : Fin H ⊕ Fin T) (j : GraphDir s a H T) :
    G.lift.posE (S.ein e) c (S.relDir j) = S.inner.posE e c j := by
  rw [relDir, Collision.posE_rel, ← S.extLin_dirIn_posE, Grassmann.extLin_apply S.dirIn_injective]

theorem timeVec_inner_rel (e : Fin a) (j : GraphDir s a H T) :
    timeVec (S.ein e) (S.relDir j) = timeVec e j := by
  rw [relDir, Collision.timeVec_rel, ← S.extLin_dirIn_timeVec,
    Grassmann.extLin_apply S.dirIn_injective]

end HTProof.Graph.Split
