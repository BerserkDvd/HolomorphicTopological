module

public import HTProof.Universal.DefectCutDir

/-!
# The restriction of forms to the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ` with the vertices `D` on the defect. When the vertices in `C` are contracted to one
vertex, the differentials of their positions become those of the contracted vertex, and the
differentials `dt_e` of the edges of `Γ[C]` become zero. This gives the map `cutPull` from the forms
of `Γ` to those of the contracted graph `Γ(C)`. It is compatible with the restriction to the defect
(`cut_pullForm`).

Let `relativeVolume` be the form of `Γ[C]` whose product with a form gives, up to a sign, the top
coefficient of the restriction of this form to a common position of the vertices in `C`. For a form
`z` of `Γ`, the top coefficient of `z` times this relative volume is, up to a sign, the top
coefficient of `cutPull z` (`cut_top`). The sign is the product of `beforeSign`, `afterSign` and
`(-1)^ρ`, where `ρ` is the number of the directions in which the contracted vertex can be moved. The
first two signs are computed in `DefectCutCount.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The restriction `proj` to the defect sends a differential which is left on the defect to
itself. -/
theorem projected_basis (j : Dir D m h t r s) :
    proj D m h t r s (Pi.single j.val 1) = Pi.single j 1 := by
  funext k
  have he : k.val = j.val ↔ k = j := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  simp [proj,Pi.single_apply,he]

/-- The map `innerForms` of the differentials of `Γ[C]` is the inclusion `sliceDir`. -/
theorem inner_ext : innerForms D G C h t r s = extLin (sliceDir D C (G.edgeSet C) h t r s) := by
  apply (Pi.basisFun ℂ _).ext
  intro j
  rw [Pi.basisFun_apply,extLin_single (slice_mono _ _ _).injective,← projected_basis,
    innerForms_single,← projected_basis]
  congr 1
  obtain ⟨i,hi⟩ := j
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;> rfl

/-- The image of a differential under the contraction of `C`. The differential of a coordinate of a
vertex `v` goes to that of the image of `v`, the differential `dt_e` of an edge outside `Γ[C]` to
itself, and `dt_e` of an edge of `Γ[C]` to zero. -/
def cutVector (h t r s : ℕ) (j : J n m h t r s) :
    Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s → ℂ :=
  match ofLex j with
  | .inl a => proj _ _ _ _ _ _ (posVec (collapse C (ofLex a).1) (ofLex a).2)
  | .inr e => if he : e ∈ (G.edgeSet C)ᶜ then
      proj _ _ _ _ _ _ (timeVec ((G.outerEdge C).symm ⟨e,he⟩)) else 0

/-- The linear map of the differentials given by `cutVector`. -/
def cutLinear (h t r s : ℕ) : (Dir D m h t r s → ℂ) →ₗ[ℂ]
    (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (fun j => cutVector D G C h t r s j.val)

/-- **The restriction of forms to the contracted graph** `Γ(C)`. -/
def cutPull (h t r s : ℕ) : Grassmann (Dir D m h t r s) →ₐ[ℂ]
    Grassmann (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) :=
  ExteriorAlgebra.map (cutLinear D G C h t r s)

/-- The contraction sends the differential of a coordinate of `v` to that of the image of `v`. -/
theorem cut_position (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    cutLinear D G C h t r s (proj D m h t r s (posVec v a)) =
      proj (outerMarks D C) _ h t r s (posVec (collapse C v) a) :=
  lift_projected D (cutVector D G C h t r s)
    (fun _ hw i => proj_normal _ (Finset.mem_image_of_mem (collapse C) hw) i) (pos v a)

/-- The contraction sends `dt_e` to itself for an edge `e` outside `Γ[C]`, and to zero for an edge
of `Γ[C]`. -/
theorem cut_clock (e : Fin m) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec e)) =
      if he : e ∈ (G.edgeSet C)ᶜ then proj (outerMarks D C) _ h t r s
        (timeVec ((G.outerEdge C).symm ⟨e,he⟩)) else 0 :=
  lift_projected D (cutVector D G C h t r s)
    (fun _ hw i => proj_normal _ (Finset.mem_image_of_mem (collapse C) hw) i) (time e)

/-- The contraction sends the differentials of the times of the edges outside `Γ[C]` to those of the
contracted graph. -/
theorem cut_outer (e : Fin (G.edgeSet C)ᶜ.card) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec (G.outerEdge C e))) =
      proj (outerMarks D C) _ h t r s (timeVec e) := by
  rw [cut_clock,dite_eq_left (G.outerEdge C e).prop]
  simp

/-- The contraction sends the differentials of the times of the edges of `Γ[C]` to zero. -/
theorem cut_inner (e : Fin (G.edgeSet C).card) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec (G.innerEdge C e))) = 0 := by
  rw [cut_clock,dite_eq_right (fun h => Finset.mem_compl.mp h (G.innerEdge C e).prop)]

/-- **The contraction is compatible with the restriction to the defect** for forms in the
positions. -/
theorem cut_pullForm (a : Grassmann (PosDir n (h+r) (t+s))) :
    cutPull D G C h t r s (pullForm D m h t r s a) =
      pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s (partialPull (collapse C) a) := by
  suffices (cutPull D G C h t r s).comp (pullForm D m h t r s) =
      (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s).comp
        (partialPull (collapse C)) from DFunLike.congr_fun this a
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
  rw [Pi.basisFun_apply]
  change cutPull D G C h t r s (pullForm D m h t r s (θ j)) =
    pullForm (outerMarks D C) _ h t r s (partialPull (collapse C) (θ j))
  revert j
  refine Lex.rec ?_
  rintro ⟨v,i⟩
  rw [partialPull_θ,pullForm,pullForm,AlgHom.comp_apply,AlgHom.comp_apply,posEmbed_θ,posEmbed_θ,
    θ,θ,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,cutPull,ExteriorAlgebra.map_apply_ι]
  exact congrArg _ (cut_position D G C v i)

/-- Two homomorphisms of Grassmann algebras are equal if they agree on the generators. -/
theorem equal_on_θ {I K : Type} [LinearOrder I] [Fintype I]
    {f g : Grassmann I →ₐ[ℂ] Grassmann K} (h : ∀ i, f (θ i) = g (θ i)) : f = g := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
  rw [Pi.basisFun_apply]
  exact h j

/-- A generator on the defect is the restriction of the corresponding generator in the bulk. -/
theorem projected_θ (j : Dir D m h t r s) :
    θ j = ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single j.val 1)) := by
  rw [θ,projected_basis]
  congr 1
  funext k
  by_cases h : k = j <;> simp [h]

/-- The contraction does not change the differentials of the vertices outside `C` and of the edges
outside `Γ[C]`: a form in these differentials becomes the same form in the differentials of the
contracted graph. -/
theorem cut_spectator
    (x : Grassmann (Dir (innerMarks D Cᶜ) (G.edgeSet C)ᶜ.card h t r s)) :
    cutPull D G C h t r s (ext (sliceDir D Cᶜ (G.edgeSet C)ᶜ h t r s) x) =
      ext (spectatorDir D C _ h t r s) x := by
  suffices (cutPull D G C h t r s).comp (ext (sliceDir D Cᶜ (G.edgeSet C)ᶜ h t r s)) =
      ext (spectatorDir D C _ h t r s) from DFunLike.congr_fun this x
  refine equal_on_θ (fun j => ?_)
  change cutPull D G C h t r s (ext (sliceDir D Cᶜ (G.edgeSet C)ᶜ h t r s) (θ j)) =
    ext (spectatorDir D C _ h t r s) (θ j)
  rw [ext_θ (slice_mono _ _ _).injective,ext_θ (spectator_mono _ _).injective,
    projected_θ,projected_θ,cutPull,ExteriorAlgebra.map_apply_ι]
  obtain ⟨i,hi⟩ := j
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩
  · change ExteriorAlgebra.ι ℂ (cutLinear D G C h t r s
      (proj D m h t r s (posVec (outerVertex C v) c))) = _
    rw [cut_position,collapse_outer]
    rfl
  · exact congrArg _ (cut_outer D G C e)

/-- The image of the differential of a coordinate `a` of a vertex in `C` is the differential of the
coordinate `a` of the contracted vertex. -/
theorem root_image (v : Fin C.card) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    ext (rootDir D C m h t r s)
      (ExteriorAlgebra.ι ℂ (rootVector (innerMarks D C) h t r s
        (pos v a : J C.card 0 h t r s))) =
      ExteriorAlgebra.ι ℂ (proj (outerMarks D C) m h t r s (posVec (Fin.last _) a)) := by
  by_cases ha : Live (innerMarks D C) h t r s a
  · rw [← root_position,root_kept v (⟨a,ha⟩ : Root (innerMarks D C) h t r s),
      ext_θ (rootDir_mono _ _).injective,projected_θ]
    rfl
  · unfold Live at ha
    push Not at ha
    obtain ⟨hd,i,rfl⟩ := ha
    rw [root_normal _ hd,proj_normal _ (root_marked.mpr (innerMarks_nonempty.mp hd)),
      map_zero,map_zero,map_zero]

/-- The contraction of a form of `Γ[C]` is its restriction to a common position of the vertices in
`C`. -/
theorem cut_cluster (x : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)) :
    cutPull D G C h t r s (ext (sliceDir D C (G.edgeSet C) h t r s) x) =
      ext (rootDir D C (G.edgeSet C)ᶜ.card h t r s)
        (rootPull (innerMarks D C) _ h t r s x) := by
  suffices (cutPull D G C h t r s).comp (ext (sliceDir D C (G.edgeSet C) h t r s)) =
      (ext (rootDir D C (G.edgeSet C)ᶜ.card h t r s)).comp
        (rootPull (innerMarks D C) _ h t r s) from DFunLike.congr_fun this x
  refine equal_on_θ (fun j => ?_)
  change cutPull D G C h t r s (ext (sliceDir D C (G.edgeSet C) h t r s) (θ j)) =
    ext (rootDir D C _ h t r s) (rootPull (innerMarks D C) _ h t r s (θ j))
  rw [ext_θ (slice_mono _ _ _).injective,projected_θ,projected_θ,
    root_generator,cutPull,ExteriorAlgebra.map_apply_ι]
  obtain ⟨i,hi⟩ := j
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩
  · change ExteriorAlgebra.ι ℂ (cutLinear D G C h t r s
      (proj D m h t r s (posVec (innerVertex C v) c))) = _
    rw [cut_position,(collapse_last C _).mpr (innerVertex C v).prop]
    exact (root_image D C v c).symm
  · change ExteriorAlgebra.ι ℂ (cutLinear D G C h t r s (proj D m h t r s
      (timeVec (G.innerEdge C e)))) = ext _ (ExteriorAlgebra.ι ℂ 0)
    rw [cut_inner,map_zero,map_zero,map_zero]

/-- The sign for moving, in the product of all differentials of `Γ`, those outside `C` and `Γ[C]` in
front of those of `Γ[C]`. -/
def beforeSign (h t r s : ℕ) :=
  splitSign (sliceDir D Cᶜ (G.edgeSet C)ᶜ h t r s) (sliceDir D C (G.edgeSet C) h t r s)

/-- The sign for moving, in the product of all differentials of `Γ(C)`, the other ones in front of
those of the contracted vertex. -/
def afterSign (h t r s : ℕ) :=
  splitSign (spectatorDir D C (G.edgeSet C)ᶜ.card h t r s)
    (rootDir D C (G.edgeSet C)ᶜ.card h t r s)

/-- **The top coefficient of a form times the relative volume of `C`** is, up to signs, the top
coefficient of the restriction of the form to the contracted graph. -/
theorem cut_top (z : Grassmann (Dir D m h t r s)) :
    afterSign D G C h t r s * coeff Finset.univ
      (z * ExteriorAlgebra.map (innerForms D G C h t r s)
        (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s)) =
      (beforeSign D G C h t r s * (-1 : ℂ)^Fintype.card (Root (innerMarks D C) h t r s)) *
        coeff Finset.univ (cutPull D G C h t r s z) := by
  rw [inner_ext]
  exact contract_top (slice_mono D Cᶜ (G.edgeSet C)ᶜ).injective
    (slice_mono D C (G.edgeSet C)).injective
    (fun i j he => (complement_range D C _ _).mp ⟨i,he⟩ ⟨j,rfl⟩)
    (fun j => (or_iff_not_imp_left.mpr fun h =>
      of_not_not (mt (complement_range D C _ j).mpr h)))
    (spectator_mono D C).injective (rootDir_mono D C).injective
    (fun i j he => (rootDir_range D C _).mp ⟨i,he⟩ ⟨j,rfl⟩)
    (rootPull (innerMarks D C) _ h t r s) (cutPull D G C h t r s)
    (fun x => (involute_map _ x).symm) (cut_spectator D G C) (cut_cluster D G C) z

end HTProof.Graph.Defect
end
