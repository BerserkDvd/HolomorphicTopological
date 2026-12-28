module

public import HTProof.Universal.IntrinsicPlanePoly

/-!
# A common polynomial for all marked cuts

Section 7, U8(d). A confined cluster can only use intrinsic edges and
tangent shifts. For a partly marked cluster the mixed polynomial already
belongs to the same allowed subspace.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Filter Topology
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (q : List (Fin m × Fin (h+r)))

def purePoly (t : ℕ) : Momenta n h r :=
  if he : E = Finset.univ ∧ ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q then
    planePoly G t r he.2.choose
  else 0

theorem pure_allowed : purePoly G E q t ∈ allowedSpan D h r := by
  unfold purePoly
  split
  · exact Submodule.smul_mem _ _ (extend_allowed _ _)
  · exact Submodule.zero_mem _

theorem local_pure (hg : G.Connected) (hd : D = Finset.univ) (hv : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hp₀ : 0 < h+t) (hc : 0 < r+s)
    (ht : tau D G E Finset.univ h t r s = 0) (a : Probe n h t r s) :
    localValue D G E q.get a = action a (purePoly G E q t) := by
  unfold purePoly
  split
  next he =>
    have hm := he.2.choose_spec
    generalize he.2.choose = w at *
    rw [he.1] at had ht
    rw [← hm,he.1]
    exact local_plane w hg hd hv had hp₀ hc ht a
  next he =>
    rw [map_zero,localValue]
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (probe_zero q.get a had (fun z hz => ?_) hL).symm)
    by_cases hy : E = Finset.univ
    · left
      obtain ⟨e,j,hj⟩ := (plane_or_normal q).resolve_left (fun h => he ⟨hy,h⟩)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi,shift_zero D G (had (hy.symm ▸ Finset.mem_univ e)),neg_zero]
    · right
      rw [pure D G (on_ambient D z) hz hc _ hd,ite_eq_right hy]

variable (hg : G.Connected) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)

def markedPoly (t : ℕ) (hg : G.Connected) (hd : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) : Momenta n h r :=
  if hu : Dᶜ.Nonempty then mixedPoly D G E q.get t hg hd hu had hc else purePoly G E q t

theorem marked_allowed : markedPoly D G E q t hg hd had hc ∈ allowedSpan D h r := by
  unfold markedPoly
  split
  · exact poly_allowed _ _ _ _ _ _ _ _ _
  · exact pure_allowed _ _ _ _

theorem marked_polynomial (hp₀ : 0 < h+t)
    (ht : tau D G E Finset.univ h t r s = 0) (a : Probe n h t r s) :
    localValue D G E q.get a = action a (markedPoly D G E q t hg hd had hc) := by
  unfold markedPoly
  split
  · exact local_polynomial _ _ _ _ _ _ _ _ _ _
  next hu =>
    have hx : D = Finset.univ := by simpa [Finset.nonempty_iff_ne_empty] using hu
    exact local_pure _ _ _ _ hg hx hd had hp₀ hc ht a

end HTProof.Graph.Defect.Intrinsic
end
