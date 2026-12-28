module

public import HTProof.Universal.DefectRootBulk

/-!
# Ordered inclusions of a cut

Section 7, U8(d). The spectators and exterior clocks form a single
ordered block both before and after contracting the cluster.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

theorem kept_pos (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    Kept D (pos v a : J n m h t r s) ↔ (v ∈ D → ∀ i, a ≠ normal h t r s i) := by
  constructor
  · exact fun h hv i e => h v hv i (pos_inj.mpr ⟨rfl,e⟩)
  · rintro h w hw i he
    obtain ⟨rfl,ha⟩ := pos_inj.mp he
    exact h hw i ha

section
variable {p q : ℕ} (E : Finset (Fin p)) (v : Fin p → Fin n) (e : Fin q → Fin m)

def reindexJ (h t r s : ℕ) (j : J p q h t r s) : J n m h t r s :=
  match ofLex j with
  | .inl a => pos (v (ofLex a).1) (ofLex a).2
  | .inr b => time (e b)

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
theorem reindex_kept (j : J p q h t r s) :
    Kept D (reindexJ v e h t r s j) ↔ Kept E j := by
  rcases GraphDir.cases j with ⟨i,c,rfl⟩|⟨i,rfl⟩
  · change Kept D (pos (v i) c : J n m h t r s) ↔ _
    rw [kept_pos,kept_pos,hm]
  · exact ⟨fun _ a _ b => (pos_ne_time a _ i).symm,
      fun _ a _ b => (pos_ne_time a _ (e i)).symm⟩

def reindexDir (hm : ∀ i, v i ∈ D ↔ i ∈ E) (h t r s : ℕ) :
    Dir E q h t r s → Dir D m h t r s :=
  fun j => ⟨_,(reindex_kept D E v e hm _).mpr j.prop⟩

theorem reindexDir_mono (hv : StrictMono v) (he : StrictMono e) :
    StrictMono (reindexDir D E v e hm h t r s) :=
  fun _ _ hj => reindex_mono v e hv he hj

theorem reindex_range (j : Dir D m h t r s) :
    j ∈ Set.range (reindexDir D E v e hm h t r s) ↔
      j.val ∈ Set.range (reindexJ v e h t r s) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i,(reindex_kept D E v e hm _).mp (hi.symm ▸ j.prop)⟩,Subtype.ext hi⟩
end

def sliceDir (S : Finset (Fin m)) (h t r s : ℕ) :
    Dir (innerMarks D C) S.card h t r s → Dir D m h t r s :=
  reindexDir D _ (fun i => (innerVertex C i).val) (fun i => (S.orderIsoOfFin rfl i).val)
    (by simp [innerMarks]) h t r s

theorem slice_mono (S : Finset (Fin m)) : StrictMono (sliceDir D C S h t r s) :=
  reindexDir_mono _ _ _ _ _ (fun _ _ hi => (innerVertex C).strictMono hi)
    (fun _ _ hi => (S.orderIsoOfFin rfl).strictMono hi)

def inSlice (S : Finset (Fin m)) (j : J n m h t r s) : Prop :=
  match ofLex j with
  | .inl a => (ofLex a).1 ∈ C
  | .inr e => e ∈ S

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

theorem complement_range (S : Finset (Fin m)) (j : Dir D m h t r s) :
    j ∈ Set.range (sliceDir D Cᶜ Sᶜ h t r s) ↔ j ∉ Set.range (sliceDir D C S h t r s) := by
  rw [slice_range,slice_range]
  generalize j.val = k
  rcases GraphDir.cases k with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;> exact Finset.mem_compl

theorem outer_cast (i : Fin Cᶜ.card) :
    i.castSucc ∈ outerMarks D C ↔ i ∈ innerMarks D Cᶜ := by
  rw [outerMarks,Finset.mem_image,← collapse_outer C i]
  simp only [collapse_eq,Finset.mem_compl.mp (outerVertex C i).prop,and_false,or_false,
    exists_eq_right,innerMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

def spectatorDir (C : Finset (Fin n)) (m h t r s : ℕ) :
    Dir (innerMarks D Cᶜ) m h t r s → Dir (outerMarks D C) m h t r s :=
  reindexDir (outerMarks D C) _ Fin.castSucc id (outer_cast D C) h t r s

theorem spectator_mono : StrictMono (spectatorDir D C m h t r s) :=
  reindexDir_mono _ _ _ _ _ (fun _ _ hi => Fin.castSucc_lt_castSucc_iff.mpr hi) strictMono_id

def rootDir (C : Finset (Fin n)) (m h t r s : ℕ) :
    Root (innerMarks D C) h t r s → Dir (outerMarks D C) m h t r s :=
  fun a => ⟨pos (Fin.last _) a.val,(kept_pos _ _ _).mpr fun hv =>
    a.prop (innerMarks_nonempty.mpr (root_marked.mp hv))⟩

theorem rootDir_mono : StrictMono (rootDir D C m h t r s) :=
  fun _ _ h => Sum.Lex.inl (Prod.Lex.right _ h)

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
