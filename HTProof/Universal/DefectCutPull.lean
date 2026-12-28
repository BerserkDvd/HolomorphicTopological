module

public import HTProof.Universal.DefectCutDir

/-!
# Pullback to a partial diagonal

Section 7, U8(d). The only clocks on the diagonal belong to the exterior
edges. Projection onto the defect commutes with the contraction.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

theorem projected_basis (j : Dir D m h t r s) :
    proj D m h t r s (Pi.single j.val 1) = Pi.single j 1 := by
  funext k
  have he : k.val = j.val ↔ k = j := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  simp [proj,Pi.single_apply,he]

theorem inner_ext : innerForms D G C h t r s = extLin (sliceDir D C (G.edgeSet C) h t r s) := by
  apply (Pi.basisFun ℂ _).ext
  intro j
  rw [Pi.basisFun_apply,extLin_single (slice_mono _ _ _).injective,← projected_basis,
    innerForms_single,← projected_basis]
  congr 1
  obtain ⟨i,hi⟩ := j
  rcases GraphDir.cases i with ⟨v,c,rfl⟩|⟨e,rfl⟩ <;> rfl

def cutVector (h t r s : ℕ) (j : J n m h t r s) :
    Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s → ℂ :=
  match ofLex j with
  | .inl a => proj _ _ _ _ _ _ (posVec (collapse C (ofLex a).1) (ofLex a).2)
  | .inr e => if he : e ∈ (G.edgeSet C)ᶜ then
      proj _ _ _ _ _ _ (timeVec ((G.outerEdge C).symm ⟨e,he⟩)) else 0

def cutLinear (h t r s : ℕ) : (Dir D m h t r s → ℂ) →ₗ[ℂ]
    (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s → ℂ) :=
  (Pi.basisFun ℂ _).constr ℂ (fun j => cutVector D G C h t r s j.val)

def cutPull (h t r s : ℕ) : Grassmann (Dir D m h t r s) →ₐ[ℂ]
    Grassmann (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) :=
  ExteriorAlgebra.map (cutLinear D G C h t r s)

theorem cut_position (v : Fin n) (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    cutLinear D G C h t r s (proj D m h t r s (posVec v a)) =
      proj (outerMarks D C) _ h t r s (posVec (collapse C v) a) :=
  lift_projected D (cutVector D G C h t r s)
    (fun _ hw i => proj_normal _ (Finset.mem_image_of_mem (collapse C) hw) i) (pos v a)

theorem cut_clock (e : Fin m) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec e)) =
      if he : e ∈ (G.edgeSet C)ᶜ then proj (outerMarks D C) _ h t r s
        (timeVec ((G.outerEdge C).symm ⟨e,he⟩)) else 0 :=
  lift_projected D (cutVector D G C h t r s)
    (fun _ hw i => proj_normal _ (Finset.mem_image_of_mem (collapse C) hw) i) (time e)

theorem cut_outer (e : Fin (G.edgeSet C)ᶜ.card) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec (G.outerEdge C e))) =
      proj (outerMarks D C) _ h t r s (timeVec e) := by
  rw [cut_clock,dite_eq_left (G.outerEdge C e).prop]
  simp

theorem cut_inner (e : Fin (G.edgeSet C).card) :
    cutLinear D G C h t r s (proj D m h t r s (timeVec (G.innerEdge C e))) = 0 := by
  rw [cut_clock,dite_eq_right (fun h => Finset.mem_compl.mp h (G.innerEdge C e).prop)]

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

theorem equal_on_θ {I K : Type} [LinearOrder I] [Fintype I]
    {f g : Grassmann I →ₐ[ℂ] Grassmann K} (h : ∀ i, f (θ i) = g (θ i)) : f = g := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
  rw [Pi.basisFun_apply]
  exact h j

theorem projected_θ (j : Dir D m h t r s) :
    θ j = ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single j.val 1)) := by
  rw [θ,projected_basis]
  congr 1
  funext k
  by_cases h : k = j <;> simp [h]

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

def beforeSign (h t r s : ℕ) :=
  splitSign (sliceDir D Cᶜ (G.edgeSet C)ᶜ h t r s) (sliceDir D C (G.edgeSet C) h t r s)

def afterSign (h t r s : ℕ) :=
  splitSign (spectatorDir D C (G.edgeSet C)ᶜ.card h t r s)
    (rootDir D C (G.edgeSet C)ᶜ.card h t r s)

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
