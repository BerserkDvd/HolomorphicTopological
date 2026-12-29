module

public import HTProof.Universal.DefectFrame

/-!
# Common translations of the vertices of a graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The positions of the vertices
of a graph, with those in `D` on the defect, form the vector space `Config D h t r s`. The subspace
`translations` consists of the configurations in which all vertices are at the same point. This
point lies on the defect if `D` is not empty.

Let `v` be a vertex, and let it belong to `D` if `D` is not empty. A configuration in `translations`
is determined by the position of `v` (`displacement_inj`), and the position of `v` in any
configuration is also its position in a configuration in `translations` (`atVertex_range`). So there
is a linear projection onto `translations` which does not change the position of `v`
(`translation_projection`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (v : Fin n)

/-- The positions of the vertices of a graph with those in `D` on the defect: the positions of all
vertices along the defect and the normal positions of the vertices in the bulk. -/
abbrev Config (h t r s : ℕ) := JointSpace n Dᶜ.card h t r s

/-- The configurations in which all vertices are at the same point. -/
def translations (h t r s : ℕ) : Submodule ℝ (Config D h t r s) where
  carrier := {x | ∀ i j, merge D h t r s x i = merge D h t r s x j}
  zero_mem' := by intro i j; rw [map_zero]; rfl
  add_mem' := by
    intro x y hx hy i j
    simp only [map_add,Pi.add_apply,hx i j,hy i j]
  smul_mem' := by
    intro c x hx i j
    simp only [map_smul,Pi.smul_apply,hx i j]

/-- The position of the vertex `v` as a point of the bulk. -/
def atVertex (h t r s : ℕ) : Config D h t r s →L[ℝ] Space (h+r) (t+s) :=
  (ContinuousLinearMap.proj v).comp (merge D h t r s)

/-- The common point of the vertices, as the position of `v`. -/
def displacement (h t r s : ℕ) : translations D h t r s →L[ℝ] Space (h+r) (t+s) :=
  (atVertex D v h t r s).comp (translations D h t r s).subtypeL

/-- A configuration is determined by the points of the bulk at which the vertices lie. -/
theorem merge_inj : Function.Injective (merge D h t r s) := by
  intro x y he
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine (merge_norm D _).trans ?_
  rw [map_sub,he,sub_self,norm_zero]

/-- A configuration in which all vertices are at the same point is determined by this point. -/
theorem displacement_inj : Function.Injective (displacement D v h t r s) := by
  intro x y he
  exact Subtype.ext (merge_inj D (funext fun i =>
    (x.prop i v).trans (he.trans (y.prop i v).symm)))

/-- Let `v` belong to `D` if `D` is not empty. The position of `v` in any configuration is the
common point of a configuration in `translations`. -/
theorem atVertex_range (hv : D.Nonempty → v ∈ D) (x : Config D h t r s) :
    ∃ w, displacement D v h t r s w = atVertex D v h t r s x := by
  let u := anchorPos _ r s x.2 (collapse D v)
  let z : Config D h t r s := (fun _ => x.1 v,fun _ => u)
  have hh (i : Fin n) : anchorPos _ r s z.2 (collapse D i) = u := by
    by_cases hi : i ∈ D
    · rw [pinned_zero D _ hi]
      exact (pinned_zero D x.2 (hv ⟨i,hi⟩)).symm
    obtain ⟨j,hj⟩ := (outerVertex D).surjective ⟨i,Finset.mem_compl.mpr hi⟩
    rw [← show (outerVertex D j).val = i from congrArg Subtype.val hj,
      collapse_outer,anchorPos_castSucc]
  have he (i : Fin n) : merge D h t r s z i = merge D h t r s x v := by
    exact congrArg (fun b : Space r s => (Fin.append (x.1 v).1 b.1,Fin.append (x.1 v).2 b.2)) (hh i)
  exact ⟨⟨z,fun i j => (he i).trans (he j).symm⟩,he v⟩

/-- Let `v` belong to `D` if `D` is not empty. There is a linear projection onto `translations`
which does not change the position of `v`. -/
theorem translation_projection (hv : D.Nonempty → v ∈ D) :
    ∃ P : Config D h t r s →L[ℝ] translations D h t r s,
      (∀ w, P w.val = w) ∧ ∀ x, displacement D v h t r s (P x) = atVertex D v h t r s x := by
  obtain ⟨L,hL⟩ := (displacement D v h t r s).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (displacement_inj D v))
  let P := L.toContinuousLinearMap.comp (atVertex D v h t r s)
  refine ⟨P,fun w => LinearMap.congr_fun hL w,fun x => ?_⟩
  obtain ⟨w,hw⟩ := atVertex_range D v hv x
  change displacement D v h t r s (L (atVertex D v h t r s x)) = _
  have hh : L (displacement D v h t r s w) = w := LinearMap.congr_fun hL w
  rw [← hw,hh]

/-- There is a linear map which gives the configuration from the points of the bulk at which the
vertices lie. -/
theorem projection :
    ∃ P : Positions n (h+r) (t+s) →L[ℝ] Config D h t r s, ∀ x, P (merge D h t r s x) = x := by
  obtain ⟨P,hP⟩ := (merge D h t r s).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (merge_inj D))
  exact ⟨P.toContinuousLinearMap,fun x => LinearMap.congr_fun hP x⟩

end HTProof.Graph.Defect
end
