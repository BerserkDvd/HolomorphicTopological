module

public import HTProof.Analysis.GaussRestriction
public import HTProof.Universal.DefectCoordinates

/-!
# Derivatives along the configurations with vertices on the defect

Layer U, for statements U1 and U8(c) of `SPEC.md` with a defect (section 7). The configurations with
the vertices `D` on the defect form a linear subspace of the space of all positions and times. The
linear map `inclusion` describes it by the tangential positions of all vertices, the normal
positions of the vertices outside `D`, and the times. Its inverse on the subspace is `resolve`
(`inclusion_resolve`).

The derivatives which belong to the differentials on this subspace are derivatives in directions of
the subspace (`tangent_vectors`). So they can be computed in the coordinates (`lifted`). Since the
map to the bulk does not decrease the norm (`merge_norm`), Gaussian bounds in the bulk give Gaussian
bounds in the coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open GraphDir
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n))

/-- The configuration in the bulk, with the times, as a linear function of the tangential positions
of all vertices, the normal positions of the vertices outside `D`, and the times. -/
def inclusion (h t r s m : ℕ) : Points D h t r s m →L[ℝ] X n m h t r s :=
  (merge D h t r s).prodMap (ContinuousLinearMap.id ℝ _)

/-- The norm of the coordinates is at most that of the configuration in the bulk. -/
theorem merge_norm (z : JointSpace n Dᶜ.card h t r s) :
    ‖z‖ ≤ ‖merge D h t r s z‖ := by
  have hx (v) := norm_le_pi_norm (merge D h t r s z) v
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
    pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  constructor
  · intro v
    refine le_trans ?_ (hx v)
    rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    constructor
    · intro i
      simpa [merge] using (norm_le_pi_norm (merge D h t r s z v).1 (Fin.castAdd r i)).trans
        (norm_fst_le _)
    · intro i
      simpa [merge] using (norm_le_pi_norm (merge D h t r s z v).2 (Fin.castAdd s i)).trans
        (norm_snd_le _)
  · intro v
    refine le_trans ?_ (hx (outerVertex D v))
    rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    constructor
    · intro i
      simpa [merge,anchorPos_castSucc] using
        (norm_le_pi_norm (merge D h t r s z (outerVertex D v)).1 (Fin.natAdd h i)).trans
          (norm_fst_le _)
    · intro i
      simpa [merge,anchorPos_castSucc] using
        (norm_le_pi_norm (merge D h t r s z (outerVertex D v)).2 (Fin.natAdd t i)).trans
          (norm_snd_le _)

/-- The coordinates of a configuration: the tangential positions of all vertices, the normal
positions of the vertices outside `D`, and the times. -/
def resolve (q : X n m h t r s) : Points D h t r s m :=
  (((tangentPoint q).1,(normalPoint D q).1),q.2)

/-- If the vertices in `D` lie on the defect, a configuration is determined by its coordinates. -/
theorem inclusion_resolve {q : X n m h t r s} (hq : On D q) :
    inclusion D h t r s m (resolve D q) = q := by
  refine Prod.ext (funext fun v => ?_) rfl
  have he : anchorPos _ r s (normalPoint D q).1 (collapse D v) = normalPos q v :=
    normal_eq D hq v
  change (Fin.append ((q.1 v).1 ∘ Fin.castAdd r)
      (anchorPos _ r s (normalPoint D q).1 (collapse D v)).1,
    Fin.append ((q.1 v).2 ∘ Fin.castAdd s)
      (anchorPos _ r s (normalPoint D q).1 (collapse D v)).2) = _
  rw [he]
  exact Prod.ext Fin.append_castAdd_natAdd Fin.append_castAdd_natAdd

/-- The derivatives in the positions and times as derivatives in the coordinates: the directions of
the frame of the bulk are replaced by their coordinates. For a normal direction of a vertex in `D`
this is zero. -/
def lifted (m h t r s : ℕ) : Frame (Points D h t r s m) (J n m h t r s) where
  re j := resolve D ((graphFrame n m (h+r) (t+s)).re j)
  im j := resolve D ((graphFrame n m (h+r) (t+s)).im j)

/-- The directions of the derivatives which belong to the differentials on the defect are directions
of the subspace where the vertices in `D` lie on the defect. -/
theorem tangent_vectors (j : J n m h t r s) (hj : Kept D j) :
    On D ((graphFrame n m (h+r) (t+s)).re j) ∧
    On D ((graphFrame n m (h+r) (t+s)).im j) := by
  rcases GraphDir.cases j with ⟨v,i,rfl⟩ | ⟨e,rfl⟩
  · have hn {w} (hw : w ∈ D) (a) (he : i = normal h t r s a) : w ≠ v :=
      fun hv => hj w hw a (pos_inj.mpr ⟨hv.symm,he⟩)
    rcases hi : ofLex i with a|b
    · have hh (hw : v ∈ D) (c : Fin r) : Fin.natAdd h c ≠ a :=
        fun he => hn hw (.inl c) (ofLex.injective (hi.trans (congrArg Sum.inl he.symm))) rfl
      constructor <;> intro w hw <;> by_cases he : w = v
      all_goals try subst w
      all_goals simp [graphFrame,pos,HTProof.frame, *]
    · have hh (hw : v ∈ D) (c : Fin s) : Fin.natAdd t c ≠ b :=
        fun he => hn hw (.inr c) (ofLex.injective (hi.trans (congrArg Sum.inr he.symm))) rfl
      constructor <;> intro w hw <;> by_cases he : w = v
      all_goals try subst w
      all_goals simp [graphFrame,pos,HTProof.frame, *]
  · simp [On,graphFrame,time]

end HTProof.Graph.Defect
end
