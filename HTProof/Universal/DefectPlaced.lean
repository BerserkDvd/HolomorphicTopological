module

public import HTProof.Universal.DefectTransfer

/-!
# Derivatives in the positions of a set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph. The positions of all vertices are given by those of the vertices in `C` (`Inside`) and
those of the other vertices (`Spectators`) by the linear map `place`. In these coordinates a change
of the position of a vertex in `C` moves this vertex and no other one (`place_step`). A vertex on
the defect can only be moved along the defect (`Allowed`).

The orbit of the vertices in `C` (`Orbit`) is the space of their common translations: along the
defect if a vertex in `C` lies on the defect, and in the whole bulk otherwise. Let `evaluateAt` be
the map to the positions of all vertices in which the vertices in `C` are translated together along
the orbit `O` as well. Let `f` be a function of the positions of all vertices. The derivatives of
the function `f ∘ evaluateAt` in the positions of the vertices in `C` are those of `f` in the
positions of the same vertices (`evaluate_word`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open SplitPositions
open scoped Classical
variable {n h t r s : ℕ} (D C : Finset (Fin n))

/-- If the other vertices are at zero in the coordinates `Spectators`, every vertex outside `C` is
at zero. -/
theorem place_outside (x : Inside D C h t r s) {j : Fin n} (hj : j ∉ C) :
    place D C h t r s (x,0) j = 0 := by
  let z := combine D C h t r s (x,0)
  have he : j ∉ Set.range (takeVertex C) := by
    rintro ⟨i,rfl⟩
    exact hj (innerVertex C i).prop
  have ht : z.1 j = 0 :=
    join_right _ (takeVertex_inj C) (x.1,0) ⟨j,he⟩
  have hn : anchorPos _ r s z.2 (collapse D j) = 0 := by
    by_cases hd : j ∈ D
    · exact pinned_zero D _ hd
    obtain ⟨w,hw⟩ := (outerVertex D).surjective ⟨j,Finset.mem_compl.mpr hd⟩
    have hv : (outerVertex D w).val = j := congrArg Subtype.val hw
    have hu : w ∉ Set.range (takeFree D C) := by
      rintro ⟨i,rfl⟩
      have hx : (outerVertex D (takeFree D C i)).val =
          takeVertex C (outerVertex (innerMarks D C) i) := by
        simp [takeFree]
      exact he ⟨_,hx.symm.trans hv⟩
    rw [← hv,collapse_outer,anchorPos_castSucc]
    exact join_right _ (takeFree_inj D C) (x.2,0) ⟨w,hu⟩
  change (Fin.append (z.1 j).1 (anchorPos _ r s z.2 (collapse D j)).1,
    Fin.append (z.1 j).2 (anchorPos _ r s z.2 (collapse D j)).2) = _
  rw [ht,hn]
  apply Prod.ext <;> ext i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) i <;> simp

/-- A holomorphic direction of a vertex of the graph induced on `C`, as a direction of the same
vertex of the whole graph. -/
def placed (C : Finset (Fin n)) (i : Fin C.card × Fin (h+r)) :=
  (takeVertex C i.1,i.2)

/-- Moving a vertex of the induced graph in an allowed direction moves this vertex of the whole
graph and no other one. -/
theorem place_step {i : Fin C.card × Fin (h+r)}
    (hi : Allowed (innerMarks D C) h r i) (c : ℂ) :
    place D C h t r s (velocity (innerMarks D C) h t r s i c,0) =
      step (t+s) (placed C i) c := by
  funext j
  by_cases hj : j ∈ C
  · obtain ⟨b,hb⟩ := (innerVertex C).surjective ⟨j,hj⟩
    rw [← show (innerVertex C b).val = j from congrArg Subtype.val hb,place_apply,
      merge_combine,velocity_step _ hi]
    change step (t+s) i c b = step (t+s) (placed C i) c (takeVertex C b)
    simp [step,placed,Pi.single_apply,(takeVertex_inj C).eq_iff]
  · have he : j ≠ takeVertex C i.1 := fun h => hj (h.symm ▸ (innerVertex C i.1).prop)
    rw [place_outside D C _ hj]
    simp [step,placed,he]

/-- An iterated derivative with the directions `u ∘ b` along the word `l` is the iterated derivative
with the directions `u` along the word `l.map b`. -/
theorem differentiate_map {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : κ → ℂ → E) (f : E → ℂ) (l : List ι) (b : ι → κ) :
    differentiate (u ∘ b) l f = differentiate u (l.map b) f := by
  simp [differentiate,List.foldl_map]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (O : Orbit (innerMarks D C) h t r s W)

/-- The positions of all vertices as a function of the positions of the vertices in `C`, a common
translation of these vertices along the orbit `O`, and the positions of the other vertices. -/
def evaluateAt : Inside D C h t r s × (W × Spectators D C h t r s) →L[ℝ]
    Positions n (h+r) (t+s) :=
  (place D C h t r s).comp (shifted D C O.ρ)

/-- If the positions of the vertices in `C` are zero, `evaluateAt` puts these vertices at the point
of the orbit given by `w`. -/
theorem evaluate_origin (w : W) (z : Spectators D C h t r s) :
    evaluateAt D C O (0,(w,z)) = place D C h t r s (O.ρ w,z) := by
  change place D C h t r s (0 + O.ρ w,z) = _
  rw [zero_add]

/-- Iterated holomorphic derivatives in the positions of the vertices in `C`, in the coordinates
`evaluateAt`, are those of the function of the positions of all vertices. -/
theorem evaluate_word {p : Positions n (h+r) (t+s) → ℝ}
    {f : Positions n (h+r) (t+s) → ℂ} (hf : Enveloped p f)
    (l : List (Fin C.card × Fin (h+r))) (hl : ∀ i ∈ l, Allowed (innerMarks D C) h r i) :
    differentiate (horizontal (W × Spectators D C h t r s)
        (velocity (innerMarks D C) h t r s)) l (f ∘ evaluateAt D C O) =
      positionWord (l.map (placed C)) f ∘ evaluateAt D C O := by
  rw [differentiate_comp hf _ _ (step (t+s) ∘ placed C) l (by
    intro i hi c
    change place D C h t r s (velocity _ h t r s i c + O.ρ 0,0) = _
    rw [map_zero,add_zero]
    exact place_step D C (hl i hi) c),differentiate_map,differentiate_step]

end HTProof.Graph.Defect
end
