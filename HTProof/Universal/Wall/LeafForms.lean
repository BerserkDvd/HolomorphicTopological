module

public import HTProof.Universal.Wall.Leaf
public import HTProof.Analysis.FrontGenerators
public import HTProof.Universal.IntrinsicPureOrder
public import HTProof.Universal.IntrinsicWickAmplitude

/-!
# The forms for a graph with a leaf

Layer U, for statement D13 of `SPEC.md`. The graph `G.withLeaf v` has a new first vertex on the
wall and a new first edge. Its forms contain the differentials of the positions and the times for
`G` (`oldDir`), the differentials of the position of the new vertex along the wall (`newDir`), which
are the first ones of all, and the differential of the time of the new edge. The propagators and
heat kernels of the old edges are those of `G` (`propagatorPart_old`, `heatPart_old`), and the test
form `leafForm a` is that of `G` (`pullForm_old`), written with more differentials.

If the old edges and the test form give `B`, and the new edge gives `x`, the coefficient of the
differentials of all positions in `x B` depends only on the Berezin integral of `x` over the
position of the new vertex (`coeff_leaf`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.WallLeaf
open Grassmann GraphDir
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n))

theorem zero_mem : (0 : Fin (n+1)) ∈ leafMarks D := Finset.mem_insert_self _ _

/-! ### The differentials -/

/-- The differentials for the old graph among those for the graph with a leaf. -/
def oldDir (m h t r s : ℕ) (j : Dir D m h t r s) : Dir (leafMarks D) (m+1) h t r s :=
  ⟨match ofLex j.1 with
    | .inl b => pos (ofLex b).1.succ (ofLex b).2
    | .inr e => GraphDir.time e.succ, fun v hv i he => by
    obtain ⟨j, hj⟩ := j
    rcases GraphDir.cases j with ⟨w, a, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨rfl, h2⟩ := pos_inj.mp (show pos w.succ a = pos v (normal h t r s i) from he)
      exact hj w ((mem_leafMarks D w).mp hv) i (pos_inj.mpr ⟨rfl, h2⟩)
    · exact pos_ne_time _ _ _ (Eq.symm he)⟩

/-- The differentials of the position of the new vertex. -/
def newDir (m h t r s : ℕ) (u : Fin h ⊕ₗ Fin t) : Dir (leafMarks D) (m+1) h t r s :=
  leftDir (leafMarks D) (m+1) h t r s (pos 0 u)

theorem oldDir_strictMono : StrictMono (oldDir D m h t r s) := by
  rintro ⟨j, hj⟩ ⟨k, hk⟩ hjk
  replace hjk : j < k := hjk
  rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases GraphDir.cases k with ⟨w, b, rfl⟩ | ⟨f, rfl⟩
  · change pos v.succ a < pos w.succ b
    have h1 := Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hjk)
    refine Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (h1.imp (fun h => ?_) fun h => ?_))
    · exact Fin.succ_lt_succ_iff.mpr h
    · exact ⟨congrArg Fin.succ h.1, h.2⟩
  · exact Sum.Lex.sep _ _
  · exact absurd hjk (lt_asymm (show pos w b < GraphDir.time e from Sum.Lex.sep _ _))
  · exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.succ_lt_succ_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp hjk))

theorem newDir_strictMono : StrictMono (newDir D m h t r s) := fun _ _ hw =>
  left_mono (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, hw⟩)))

theorem oldDir_clock (e : Fin m) :
    oldDir D m h t r s (clockDir D h t r s e) = clockDir (leafMarks D) h t r s e.succ := rfl

/-- The differentials of the new vertex are the first ones. -/
theorem newDir_lt (u : Fin h ⊕ₗ Fin t) (j : Dir D m h t r s) :
    newDir D m h t r s u < oldDir D m h t r s j := by
  obtain ⟨j, hj⟩ := j
  rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩
  · exact Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inl (Fin.succ_pos v)))
  · exact Sum.Lex.sep _ _

theorem oldDir_ne (j : Dir D m h t r s) :
    oldDir D m h t r s j ≠ clockDir (leafMarks D) h t r s 0 := by
  obtain ⟨j, hj⟩ := j
  intro he
  have h1 := congrArg Subtype.val he
  rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩
  · exact pos_ne_time _ _ _ h1
  · exact Fin.succ_ne_zero e (time_inj.mp h1)

theorem newDir_ne (u : Fin h ⊕ₗ Fin t) (e : Fin (m+1)) :
    newDir D m h t r s u ≠ clockDir (leafMarks D) h t r s e :=
  fun he => pos_ne_time _ _ _ (congrArg Subtype.val he)

/-- There are no other differentials than those of the old graph, of the new position and of the new
time. -/
theorem dir_cases (j : Dir (leafMarks D) (m+1) h t r s) :
    j = clockDir (leafMarks D) h t r s 0 ∨ (∃ u, newDir D m h t r s u = j) ∨
      ∃ i, oldDir D m h t r s i = j := by
  obtain ⟨j, hj⟩ := j
  rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩
  · refine Fin.cases (fun hj => .inr (.inl ?_)) (fun w hj => .inr (.inr ?_)) v hj
    · rcases split_dir (h := h) (t := t) (r := r) (s := s) (ofLex a) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨toLex i, Subtype.ext (pos_inj.mpr ⟨rfl, hi⟩)⟩
      · exact absurd (pos_inj.mpr ⟨rfl, hi.symm⟩) (hj 0 (zero_mem D) i)
    · exact ⟨⟨pos w a, fun v hv i he => hj v.succ ((mem_leafMarks D v).mpr hv) i
        (pos_inj.mpr ⟨congrArg _ (pos_inj.mp he).1, (pos_inj.mp he).2⟩)⟩, rfl⟩
  · refine Fin.cases (fun hj => .inl rfl) (fun e hj => .inr (.inr ⟨?_, ?_⟩)) e hj
    exacts [clockDir D h t r s e, rfl]

/-! ### The Berezin integral over the position of the new vertex -/

/-- The directions along the wall, in their order. -/
def wallDirs (h t : ℕ) : List (Fin h ⊕ₗ Fin t) :=
  List.ofFn (fun a : Fin h => Sum.inlₗ a) ++ List.ofFn fun b : Fin t => Sum.inrₗ b

theorem wallDirs_pairwise (h t : ℕ) : (wallDirs h t).Pairwise (· < ·) := by
  rw [wallDirs, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
  refine ⟨fun i j h => Sum.Lex.inl h, fun i j h => Sum.Lex.inr h, fun a ha b hb => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact Sum.Lex.sep _ _

theorem mem_wallDirs (u : Fin h ⊕ₗ Fin t) : u ∈ wallDirs h t := by
  revert u
  refine Lex.rec ?_
  rintro (a | b)
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨b, rfl⟩)

/-- The differentials of the new position, in their order. -/
def newList (m h t r s : ℕ) : List (Dir (leafMarks D) (m+1) h t r s) :=
  (wallDirs h t).map (newDir D m h t r s)

/-- The increasing map `oldDir` as an embedding. -/
def oldEmb (m h t r s : ℕ) : Dir D m h t r s ↪ Dir (leafMarks D) (m+1) h t r s :=
  ⟨oldDir D m h t r s, (oldDir_strictMono D).injective⟩

/-- The differentials of all positions for the graph with a leaf: those of the new vertex come
first. -/
theorem mem_output_leaf (j : Dir (leafMarks D) (m+1) h t r s) :
    j ∈ output (leafMarks D) h t r s ∅ ↔
      j ∈ newList D m h t r s ∨ j ∈ (output D h t r s ∅).map (oldEmb D m h t r s) := by
  rw [mem_positions, newList, List.mem_map, Finset.mem_map]
  rcases dir_cases D j with rfl | ⟨u, rfl⟩ | ⟨i, rfl⟩
  · refine iff_of_false (fun h => h 0 rfl) (not_or.mpr ⟨?_, ?_⟩)
    · rintro ⟨u, -, hu⟩
      exact newDir_ne D u 0 hu
    · rintro ⟨i, -, hi⟩
      exact oldDir_ne D i hi
  · exact iff_of_true (newDir_ne D u) (.inl ⟨u, mem_wallDirs u, rfl⟩)
  · refine ⟨fun hi => .inr ⟨i, (mem_positions D).mpr fun e he => hi e.succ (he ▸ rfl), rfl⟩, ?_⟩
    rintro (⟨u, -, hu⟩ | ⟨i', hi, he⟩) e
    · exact absurd hu (newDir_lt D u i).ne
    · obtain rfl := (oldDir_strictMono D).injective he
      refine Fin.cases (oldDir_ne D i') (fun e h1 => ?_) e
      exact (mem_positions D).mp hi e ((oldDir_strictMono D).injective h1)

/-- **The coefficient of the differentials of all positions**, for a form of the old graph with
another form in front of it: only the Berezin integral of the latter over the new position
matters. -/
theorem coeff_leaf (x : Grassmann (Dir (leafMarks D) (m+1) h t r s))
    (B : Grassmann (Dir D m h t r s)) :
    coeff (output (leafMarks D) h t r s ∅) (x * Grassmann.ext (oldDir D m h t r s) B) =
      coeff ((output D h t r s ∅).map (oldEmb D m h t r s))
        (berezin (newList D m h t r s) x * Grassmann.ext (oldDir D m h t r s) B) := by
  have h1 : (newList D m h t r s).Pairwise (· < ·) :=
    (wallDirs_pairwise h t).map _ fun _ _ h => newDir_strictMono D h
  rw [coeff_block h1 (fun i hi j hj => ?_) (mem_output_leaf D), berezin_mul_right fun j hj => ?_]
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hj
    exact contract_ext (fun i => (newDir_lt D u i).ne') B
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hi
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact newDir_lt D u i

/-! ### The forms of the old edges -/

/-- Forget the position of the new vertex and the time of the new edge. -/
def forget (n m h t r s : ℕ) : X (n+1) (m+1) h t r s →L[ℝ] X n m h t r s :=
  (ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj (Fin.succ w)).prodMap
    (ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (Fin.succ e))

/-- The differential of a function of the positions of the old vertices and of the old times. -/
theorem symVec_forget (L : X n m h t r s →L[ℝ] ℂ) :
    (frame (leafMarks D) (m+1) h t r s).symVec (L.comp (forget n m h t r s)) =
      extLin (oldDir D m h t r s) ((frame D m h t r s).symVec L) := by
  let F := frame (leafMarks D) (m+1) h t r s
  have h1 {k : ℕ} {A : Type} [Zero A] (i j : Fin k) (x : A) :
      (Pi.single i.succ x : Fin (k+1) → A) j.succ = (Pi.single i x : Fin k → A) j := by
    simp [Pi.single_apply]
  funext j
  by_cases hj : ∃ i, oldDir D m h t r s i = j
  · obtain ⟨⟨j, hj⟩, rfl⟩ := hj
    have h2 : forget n m h t r s (F.re (oldDir D m h t r s ⟨j, hj⟩)) =
        (frame D m h t r s).re ⟨j, hj⟩ ∧ forget n m h t r s (F.im (oldDir D m h t r s ⟨j, hj⟩)) =
          (frame D m h t r s).im ⟨j, hj⟩ := by
      rcases GraphDir.cases j with ⟨v, a, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨Prod.ext (funext fun w => h1 v w _) rfl, Prod.ext (funext fun w => h1 v w _) rfl⟩
      · exact ⟨Prod.ext rfl (funext fun f => h1 e f 1), rfl⟩
    rw [extLin_apply (oldDir_strictMono D).injective]
    simp only [Frame.symVec, ContinuousLinearMap.comp_apply, h2.1, h2.2, F]
  · have h2 : forget n m h t r s (F.re j) = 0 ∧ forget n m h t r s (F.im j) = 0 := by
      rcases dir_cases D j with rfl | ⟨u, rfl⟩ | hi
      exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd hi hj]
    rw [extLin_apply_of_notMem _ _ (not_exists.mp hj)]
    simp only [Frame.symVec, ContinuousLinearMap.comp_apply, h2.1, h2.2, map_zero, mul_zero,
      add_zero, F]

section Edges

variable (G : Graph n m) (v : Fin n) (E : Finset (Fin m)) (e : Fin m)
  {q : X (n+1) (m+1) h t r s} (hq : 0 < q.2 e.succ)
include hq

/-- The forms of the old edges. -/
theorem edge_old : edge (leafMarks D) (G.withLeaf v) (leafEdges E) h t r s e.succ 0 q =
    Grassmann.ext (oldDir D m h t r s) (edge D G E h t r s e 0 (forget n m h t r s q)) := by
  have h1 : (G.withLeaf v).edgeMap e.succ = (G.edgeMap e).comp (forget n m h t r s) :=
    ContinuousLinearMap.ext fun p => rfl
  unfold edge
  by_cases he : e ∈ E
  · rw [ite_eq_left ((mem_leafEdges E e).mpr he), ite_eq_left he, h1,
      ← ContinuousLinearMap.comp_assoc]
    exact propagatorAlong_comp_linear _ _ _ _ (symVec_forget D) _ _ hq
  · rw [ite_eq_right (mt (mem_leafEdges E e).mp he), ite_eq_right he, h1]
    exact propagatorAlong_comp_linear _ _ _ _ (symVec_forget D) _ _ hq

/-- **The propagators of the old edges.** -/
theorem propagatorPart_old :
    propagatorPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t r s e.succ q =
      Grassmann.ext (oldDir D m h t r s)
        (propagatorPart D G E h t r s e (forget n m h t r s q)) := by
  rw [propagatorPart, edge_old D G v E e hq, ← oldDir_clock,
    contract_ext_same (oldDir_strictMono D).injective]
  rfl

/-- **The heat kernels of the old edges.** -/
theorem heatPart_old :
    heatPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t r s e.succ q =
      Grassmann.ext (oldDir D m h t r s) (heatPart D G E h t r s e (forget n m h t r s q)) := by
  rw [heatPart, heatPart, propagatorPart_old D G v E e hq, edge_old D G v E e hq, map_sub, map_mul,
    ext_θ (oldDir_strictMono D).injective, oldDir_clock]

end Edges

/-- **The test form of the graph with a leaf**, written with the differentials for that graph. -/
theorem pullForm_old (x : Grassmann (PosDir n (h+r) (t+s))) :
    pullForm (leafMarks D) (m+1) h t r s (Grassmann.ext leafDir x) =
      Grassmann.ext (oldDir D m h t r s) (pullForm D m h t r s x) := by
  have h1 : (pullForm (leafMarks D) (m+1) h t r s).comp (Grassmann.ext leafDir) =
      (Grassmann.ext (oldDir D m h t r s)).comp (pullForm D m h t r s) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, pullForm,
      Pi.basisFun_apply, ext_ι, posEmbed, ExteriorAlgebra.map_apply_ι]
    refine congrArg (ExteriorAlgebra.ι ℂ) (funext fun j => ?_)
    rw [extLin_single leafDir.injective]
    rcases dir_cases D j with rfl | ⟨u, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
    · rw [extLin_apply_of_notMem _ _ fun i => oldDir_ne D i]
      rfl
    · rw [extLin_apply_of_notMem _ _ fun i => (newDir_lt D u i).ne']
      rfl
    · rw [extLin_apply (oldDir_strictMono D).injective]
      rcases GraphDir.cases j with ⟨w, a, rfl⟩ | ⟨e, rfl⟩
      · change (Pi.single (leafDir i) 1 : PosDir (n+1) (h+r) (t+s) → ℂ) (leafDir (toLex (w, a))) =
          (Pi.single i 1 : PosDir n (h+r) (t+s) → ℂ) (toLex (w, a))
        simp [Pi.single_apply]
      · rfl
  exact DFunLike.congr_fun h1 x

end HTProof.Graph.Defect.Intrinsic.WallLeaf
end
