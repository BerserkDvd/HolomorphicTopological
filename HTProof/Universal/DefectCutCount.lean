module

public import HTProof.Universal.DefectDirSum

/-!
# The signs of separating the differentials of a set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ` with vertices on the defect. This file computes the signs `beforeSign` and `afterSign`
of `DefectCutPull.lean`, which come from separating the differentials of `Γ[C]` from the others in
the product of all differentials.

The exponent of the first sign is the number of pairs in the wrong order (`slice_count`,
`before_eq`). There are three kinds of pairs: two differentials of positions, counted by
`positionInv` with the number of the directions of the vertices; the differential of a time and one
of a position; and two differentials of times, counted by `crossings`. The second sign has only
pairs of the second kind, because the contracted vertex is the last one (`after_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The number of the pairs of a differential of the position of a vertex `i ∈ C` and one of a
vertex `j ∉ C` with `j < i`. -/
def positionInv (h t r s : ℕ) :=
  ∑ i, ∑ j, if i ∈ C ∧ j ∉ C ∧ j < i then width D h t r s i * width D h t r s j else 0

variable (S : Finset (Fin m))

/-- For a differential `j` which belongs to `C` and `S`, the number of the differentials before `j`
which do not belong to them. For the others it is zero. -/
def earlier (j : Dir D m h t r s) :=
  ∑ i : Dir D m h t r s, if inSlice C S j.val ∧ ¬inSlice C S i.val ∧ i < j then 1 else 0

/-- The number `earlier` for the differential of a position. -/
theorem earlier_pos (v : Fin n) (a : AtVertex D h t r s v) :
    earlier D C S (posDir D m v a) =
      ∑ w, if v ∈ C ∧ w ∉ C ∧ w < v then width D h t r s w else 0 := by
  rw [earlier,dir_sum]
  have he (w : Fin n) (b : AtVertex D h t r s w) :
      (inSlice C S (posDir D m v a).val ∧ ¬inSlice C S (posDir D m w b).val ∧
        posDir D m w b < posDir D m v a) ↔ (v ∈ C ∧ w ∉ C ∧ w < v) := by
    refine ⟨fun ⟨hv,hw,h⟩ => ⟨hv,hw,?_⟩,
      fun ⟨hv,hw,h⟩ => ⟨hv,hw,Sum.Lex.inl (Prod.Lex.left _ _ h)⟩⟩
    rcases lt_trichotomy w v with h'|rfl|h'
    · exact h'
    · exact (hw hv).elim
    · exact False.elim (lt_asymm h (Sum.Lex.inl (Prod.Lex.left _ _ h')))
  have ht (e : Fin m) : ¬ clockDir D h t r s e < posDir D m v a :=
    not_lt.mpr (le_of_lt (Sum.Lex.sep _ _))
  simp only [he,ht,and_false,ite_false,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  split <;> simp_all only [Finset.sum_const,Finset.card_univ,smul_eq_mul,
    vertex_card,mul_one,mul_zero]

/-- The number `earlier` for the differential of a time. -/
theorem earlier_time (e : Fin m) :
    earlier D C S (clockDir D h t r s e) =
      if e ∈ S then (∑ i ∈ Cᶜ, width D h t r s i) + (Sᶜ.filter fun j => j < e).card else 0 := by
  rw [earlier,dir_sum]
  have ha (v : Fin n) (a : AtVertex D h t r s v) : posDir D m v a < clockDir D h t r s e :=
    Sum.Lex.sep _ _
  have hb (i : Fin m) : clockDir D h t r s i < clockDir D h t r s e ↔ i < e := by
    change (time i : J n m h t r s) < time e ↔ _
    simp [time]
  have hp (v : Fin n) (a : AtVertex D h t r s v) :
      inSlice C S (posDir D m v a).val ↔ v ∈ C := Iff.rfl
  have ht (i : Fin m) : inSlice C S (clockDir D h t r s i).val ↔ i ∈ S := Iff.rfl
  have hc : Cᶜ = Finset.univ.filter (fun i => i ∉ C) := by ext; simp
  have hs : Sᶜ = Finset.univ.filter (fun i => i ∉ S) := by ext; simp
  simp only [hp,ht,ha,hb,and_true]
  by_cases he : e ∈ S
  · simp only [he,true_and,ite_true,hc,hs,Finset.filter_filter,Finset.sum_filter]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ C <;> simp [hv,vertex_card]
    · simp [Finset.sum_boole]
  · simp [he]

/-- **The number of pairs in the wrong order** when the differentials for `C` and `S` are moved to
the front. -/
theorem slice_count :
    cutCount (fun j : Dir D m h t r s => inSlice C S j.val) =
      positionInv D C h t r s + S.card * (∑ i ∈ Cᶜ, width D h t r s i) + crossings S Sᶜ := by
  change ∑ j : Dir D m h t r s, earlier D C S j = _
  rw [dir_sum]
  simp only [earlier_pos,earlier_time,Finset.sum_const,Finset.card_univ,vertex_card,
    smul_eq_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_add_distrib]
  rw [← add_assoc,crossings,positionInv]
  simp only [Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]

/-- **The sign `beforeSign`** is `(-1)^N`, where `N` is the number of the pairs of a differential of
`Γ[C]` and a later differential of `Γ` which does not belong to `Γ[C]`. -/
theorem before_eq :
    beforeSign D G C h t r s = (-1 : ℂ)^(positionInv D Cᶜ h t r s +
      (G.edgeSet C)ᶜ.card * (∑ i ∈ C, width D h t r s i) +
      crossings (G.edgeSet C)ᶜ (G.edgeSet C)) := by
  rw [beforeSign,splitSign_eq (slice_mono _ _ _) (slice_mono _ _ _)
    (fun j => inSlice Cᶜ (G.edgeSet C)ᶜ j.val) (fun j => (slice_range _ _ _ j).symm)
    (fun j => by rw [← slice_range D,complement_range,not_not]),slice_count,compl_compl,compl_compl]

/-- The differentials of the contracted graph which do not belong to the contracted vertex are the
image of `spectatorDir`. -/
theorem last_block (j : Dir (outerMarks D C) m h t r s) :
    inSlice ({Fin.last Cᶜ.card}ᶜ) (Finset.univ : Finset (Fin m)) j.val ↔
      j ∈ Set.range (spectatorDir D C m h t r s) := by
  rw [rootDir_range]
  obtain ⟨k,hk⟩ := j
  rcases GraphDir.cases k with ⟨v,a,rfl⟩|⟨e,rfl⟩
  · change v ∈ ({Fin.last Cᶜ.card}ᶜ : Finset _) ↔ _
    rw [Finset.mem_compl,Finset.mem_singleton]
    refine ⟨fun h ⟨i,hi⟩ => h (pos_inj.mp (congrArg Subtype.val hi)).1.symm,?_⟩
    rintro h rfl
    exact h ⟨⟨a,fun ht => (kept_pos _ _ _).mp hk
      (root_marked.mpr (innerMarks_nonempty.mp ht))⟩,rfl⟩
  · exact ⟨fun _ ⟨i,hi⟩ => pos_ne_time _ _ _ (congrArg Subtype.val hi),fun _ => Finset.mem_univ e⟩

/-- **The sign `afterSign`** is `(-1)^(a ρ)`, where `a` is the number of the edges outside `Γ[C]`
and `ρ` is the number of the directions of the contracted vertex. -/
theorem after_eq :
    afterSign D G C h t r s = (-1 : ℂ)^((G.edgeSet C)ᶜ.card *
      Fintype.card (Root (innerMarks D C) h t r s)) := by
  rw [afterSign,splitSign_eq (spectator_mono _ _) (rootDir_mono _ _)
    (fun j => inSlice ({Fin.last Cᶜ.card}ᶜ) Finset.univ j.val) (last_block _ _)
    (fun j => by rw [last_block,rootDir_range,not_not]),slice_count]
  have hz : positionInv (outerMarks D C) {Fin.last Cᶜ.card}ᶜ h t r s = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    simp only [Finset.mem_compl,Finset.mem_singleton,not_not]
    rintro ⟨_,rfl,h⟩
    exact (Fin.le_last i).not_gt h
  simp [hz,crossings,width,root_card,root_marked,innerMarks_nonempty]

/-- The square of `afterSign` is one. -/
theorem after_sq :
    afterSign D G C h t r s * afterSign D G C h t r s = 1 := by
  rw [after_eq,← mul_pow]
  simp

end HTProof.Graph.Defect
end
