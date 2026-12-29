module

public import HTProof.Universal.DefectRootBulk

/-!
# The differentials of a subgraph and of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `Γ` be a graph with the
vertices `D` on the defect, and `C` a set of vertices. The differentials which are left after the
restriction to the defect are the generators `Dir`. This file describes three maps between such sets
of differentials, for `Γ[C]`, `Γ` and the contracted graph `Γ(C)`. All of them preserve the order of
the differentials.

* `sliceDir` includes the differentials of the positions of the vertices in `C` and of the times of
  the edges in a set `S` into those of `Γ`. The differentials for the complements `Cᶜ` and `Sᶜ` are
  exactly the other ones (`complement_range`).
* `spectatorDir` includes the differentials of the positions of the vertices outside `C`, called
  *spectators*, and of the times into those of the contracted graph `Γ(C)`.
* `rootDir` includes the differentials of the position of the contracted vertex, the *root*. The
  differentials of `Γ(C)` are the disjoint union of the images of these two maps (`rootDir_range`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The differential of the coordinate `a` of the vertex `v` is left on the defect if and only if
`v` is not on the defect or `a` is a direction along the defect. -/
theorem kept_pos (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    Kept D (pos v a : J n m h t r s) ↔ (v ∈ D → ∀ i, a ≠ normal h t r s i) := by
  constructor
  · exact fun h hv i e => h v hv i (pos_inj.mpr ⟨rfl,e⟩)
  · rintro h w hw i he
    obtain ⟨rfl,ha⟩ := pos_inj.mp he
    exact h hw i ha

section
variable {p q : ℕ} (E : Finset (Fin p)) (v : Fin p → Fin n) (e : Fin q → Fin m)

/-- The map of the differentials which is given by a map `v` of the vertices and a map `e` of the
edges. -/
def reindexJ (h t r s : ℕ) (j : J p q h t r s) : J n m h t r s :=
  match ofLex j with
  | .inl a => pos (v (ofLex a).1) (ofLex a).2
  | .inr b => time (e b)

/-- The map `reindexJ` preserves the order if `v` and `e` do. -/
theorem reindex_mono (hv : StrictMono v) (he : StrictMono e) :
    StrictMono (reindexJ v e h t r s) := by
  intro a b hab
  rcases GraphDir.cases a with ⟨i,c,rfl⟩|⟨i,rfl⟩ <;>
    rcases GraphDir.cases b with ⟨j,d,rfl⟩|⟨j,rfl⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact Sum.Lex.inl (Prod.Lex.left _ _ (hv h))
    · have hcd : c < d := by
        by_contra! h'
        rcases h'.eq_or_lt with rfl|h''
        · exact (lt_irrefl _ hab).elim
        · exact (not_lt.mpr (le_of_lt (Sum.Lex.inl (Prod.Lex.right _ h'')))) hab
      exact Sum.Lex.inl (Prod.Lex.right _ hcd)
    · exact False.elim (not_lt.mpr (le_of_lt (Sum.Lex.inl (Prod.Lex.left _ _ h))) hab)
  · exact Sum.Lex.sep _ _
  · exact False.elim (not_lt.mpr (le_of_lt (Sum.Lex.sep _ _)) hab)
  · exact Sum.Lex.inr (he (by simpa [time] using hab))

variable (hm : ∀ i, v i ∈ D ↔ i ∈ E)

include hm in
/-- If exactly the vertices in `E` are sent to the defect, a differential is left on the defect if
and only if its image is. -/
theorem reindex_kept (j : J p q h t r s) :
    Kept D (reindexJ v e h t r s j) ↔ Kept E j := by
  rcases GraphDir.cases j with ⟨i,c,rfl⟩|⟨i,rfl⟩
  · change Kept D (pos (v i) c : J n m h t r s) ↔ _
    rw [kept_pos,kept_pos,hm]
  · exact ⟨fun _ a _ b => (pos_ne_time a _ i).symm,
      fun _ a _ b => (pos_ne_time a _ (e i)).symm⟩

/-- The map of the differentials which are left on the defect, if `v` sends exactly the vertices in
`E` to vertices in `D`. -/
def reindexDir (hm : ∀ i, v i ∈ D ↔ i ∈ E) (h t r s : ℕ) :
    Dir E q h t r s → Dir D m h t r s :=
  fun j => ⟨_,(reindex_kept D E v e hm _).mpr j.prop⟩

/-- The map `reindexDir` preserves the order if `v` and `e` do. -/
theorem reindexDir_mono (hv : StrictMono v) (he : StrictMono e) :
    StrictMono (reindexDir D E v e hm h t r s) :=
  fun _ _ hj => reindex_mono v e hv he hj

/-- A differential which is left on the defect is in the image of `reindexDir` if and only if it is
in the image of `reindexJ`. -/
theorem reindex_range (j : Dir D m h t r s) :
    j ∈ Set.range (reindexDir D E v e hm h t r s) ↔
      j.val ∈ Set.range (reindexJ v e h t r s) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i,(reindex_kept D E v e hm _).mp (hi.symm ▸ j.prop)⟩,Subtype.ext hi⟩
end

/-- The differentials of the positions of the vertices in `C` and of the times of the edges in `S`,
as differentials of the whole graph. -/
def sliceDir (S : Finset (Fin m)) (h t r s : ℕ) :
    Dir (innerMarks D C) S.card h t r s → Dir D m h t r s :=
  reindexDir D _ (fun i => (innerVertex C i).val) (fun i => (S.orderIsoOfFin rfl i).val)
    (by simp [innerMarks]) h t r s

/-- The map `sliceDir` preserves the order. -/
theorem slice_mono (S : Finset (Fin m)) : StrictMono (sliceDir D C S h t r s) :=
  reindexDir_mono _ _ _ _ _ (fun _ _ hi => (innerVertex C).strictMono hi)
    (fun _ _ hi => (S.orderIsoOfFin rfl).strictMono hi)

/-- The differential `j` is that of a coordinate of a vertex in `C` or that of the time of an edge
in `S`. -/
def inSlice (S : Finset (Fin m)) (j : J n m h t r s) : Prop :=
  match ofLex j with
  | .inl a => (ofLex a).1 ∈ C
  | .inr e => e ∈ S

/-- The image of `sliceDir` consists of the differentials with the property `inSlice`. -/
theorem slice_range (S : Finset (Fin m)) (j : Dir D m h t r s) :
    j ∈ Set.range (sliceDir D C S h t r s) ↔ inSlice C S j.val := by
  rw [sliceDir,reindex_range]
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi]
    rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩
    · exact (innerVertex C v).prop
    · exact (S.orderIsoOfFin rfl e).prop
  · generalize j.val = k
    rcases GraphDir.cases k with ⟨v,c,rfl⟩|⟨e,rfl⟩
    · intro hv
      refine ⟨pos ((innerVertex C).symm ⟨v,hv⟩) c,pos_inj.mpr ⟨?_,rfl⟩⟩
      exact congrArg Subtype.val ((innerVertex C).apply_symm_apply _)
    · intro he
      refine ⟨time ((S.orderIsoOfFin rfl).symm ⟨e,he⟩),time_inj.mpr ?_⟩
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)

/-- **The differentials for `Cᶜ` and `Sᶜ`** are exactly those which are not in the image for `C` and
`S`. -/
theorem complement_range (S : Finset (Fin m)) (j : Dir D m h t r s) :
    j ∈ Set.range (sliceDir D Cᶜ Sᶜ h t r s) ↔ j ∉ Set.range (sliceDir D C S h t r s) := by
  rw [slice_range,slice_range]
  generalize j.val = k
  rcases GraphDir.cases k with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;> exact Finset.mem_compl

/-- A vertex outside `C` lies on the defect in the contracted graph if and only if it does in the
graph. -/
theorem outer_cast (i : Fin Cᶜ.card) :
    i.castSucc ∈ outerMarks D C ↔ i ∈ innerMarks D Cᶜ := by
  rw [outerMarks,Finset.mem_image,← collapse_outer C i]
  simp only [collapse_eq,Finset.mem_compl.mp (outerVertex C i).prop,and_false,or_false,
    exists_eq_right,innerMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- The differentials of the positions of the vertices outside `C` and of the times, as
differentials of the contracted graph. -/
def spectatorDir (C : Finset (Fin n)) (m h t r s : ℕ) :
    Dir (innerMarks D Cᶜ) m h t r s → Dir (outerMarks D C) m h t r s :=
  reindexDir (outerMarks D C) _ Fin.castSucc id (outer_cast D C) h t r s

/-- The map `spectatorDir` preserves the order. -/
theorem spectator_mono : StrictMono (spectatorDir D C m h t r s) :=
  reindexDir_mono _ _ _ _ _ (fun _ _ hi => Fin.castSucc_lt_castSucc_iff.mpr hi) strictMono_id

/-- The differentials of the position of the contracted vertex, as differentials of the contracted
graph. -/
def rootDir (C : Finset (Fin n)) (m h t r s : ℕ) :
    Root (innerMarks D C) h t r s → Dir (outerMarks D C) m h t r s :=
  fun a => ⟨pos (Fin.last _) a.val,(kept_pos _ _ _).mpr fun hv =>
    a.prop (innerMarks_nonempty.mpr (root_marked.mp hv))⟩

/-- The map `rootDir` preserves the order. -/
theorem rootDir_mono : StrictMono (rootDir D C m h t r s) :=
  fun _ _ h => Sum.Lex.inl (Prod.Lex.right _ h)

/-- **The differentials of the contracted graph** are the disjoint union of the images of
`spectatorDir` and `rootDir`. -/
theorem rootDir_range (j : Dir (outerMarks D C) m h t r s) :
    j ∈ Set.range (spectatorDir D C m h t r s) ↔ j ∉ Set.range (rootDir D C m h t r s) := by
  rw [spectatorDir,reindex_range]
  constructor
  · rintro ⟨i,hi⟩ ⟨a,rfl⟩
    rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩
    · exact Fin.castSucc_ne_last v (pos_inj.mp hi).1
    · exact pos_ne_time _ _ _ hi.symm
  · rintro hj
    obtain ⟨k,hk⟩ := j
    rcases GraphDir.cases k with ⟨v,c,rfl⟩|⟨e,rfl⟩
    · induction v using Fin.lastCases with
      | last =>
        exact (hj ⟨⟨c,fun h => (kept_pos _ _ _).mp hk
          (root_marked.mpr (innerMarks_nonempty.mp h))⟩,rfl⟩).elim
      | cast i => exact ⟨pos i c,rfl⟩
    · exact ⟨time e,rfl⟩

end HTProof.Graph.Defect
end
