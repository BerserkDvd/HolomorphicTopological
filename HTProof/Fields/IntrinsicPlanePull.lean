module

public import HTProof.Fields.DefectDifferentials
public import HTProof.Universal.IntrinsicPureTest

/-!
# The restriction of the differentials of test forms to the defect

Layer F, for statement D8 of `SPEC.md`, section 7. A test form of `k` letters is a form in the
positions of the letters. In a graph the position of a letter becomes the position of its vertex
(`partialPull`). If all vertices are on the defect, the form is restricted to the defect: the
differentials in the normal directions become zero (`restrictForm`). These two operations commute
(`restrict_partial`). For the test forms of letters the restriction gives the test forms of the
restricted test field (`restrict_diffs`), or zero if a differential in a normal direction occurs
(`restrict_zero`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 160000
open Graph Graph.Defect Grassmann Operator
open Graph.Defect.Intrinsic (restrictForm tangentIndex_inj includePlane planeTest)
variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n : ℕ}

/-- A differential along the defect is not changed by the restriction. -/
theorem restrict_tip (v : Fin n) (b : Directions h t) :
    restrictForm n h t r s (θ (tip v h t r s b)) = θ (toLex (v,b)) := by
  change restrictForm _ _ _ _ _ (θ (Graph.Defect.Intrinsic.tangentIndex n h t r s (toLex (v,b)))) = _
  rw [restrictForm,θ,relabel_ι,θ]
  congr 1
  funext j
  simp [Pi.single_apply,tangentIndex_inj.eq_iff]

/-- A differential in a normal direction is restricted to zero. -/
theorem restrict_normal (v : Fin n) (b : Fin r ⊕ Fin s) :
    restrictForm n h t r s (θ (toLex (v,normal h t r s b))) = 0 := by
  rw [restrictForm,θ,relabel_ι]
  convert map_zero (ExteriorAlgebra.ι ℂ (M := PosDir n h t → ℂ)) using 2
  funext j
  apply Pi.single_eq_of_ne
  exact fun he => complementary _ b (congrArg (fun a => (ofLex a).2) he)

/-- **The restriction to the defect commutes with the identification of positions** of letters at
the same vertex. -/
theorem restrict_partial (ρ : Fin k → Fin n) (D : Grassmann (PosDir k (h+r) (t+s))) :
    restrictForm n h t r s (partialPull ρ D) = partialPull ρ (restrictForm k h t r s D) := by
  have he : (restrictForm n h t r s).comp (partialPull ρ) =
      (partialPull ρ).comp (restrictForm k h t r s) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change restrictForm n h t r s (partialPull ρ (θ j)) = partialPull ρ (restrictForm k h t r s (θ j))
    revert j
    refine Lex.rec ?_
    rintro ⟨v,i⟩
    rw [partialPull_θ]
    rcases split_dir i with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · change restrictForm n h t r s (θ (tip (ρ v) h t r s (toLex b))) =
        partialPull ρ (restrictForm k h t r s (θ (tip v h t r s (toLex b))))
      rw [restrict_tip,restrict_tip,partialPull_θ]
      rfl
    · rw [restrict_normal,map_zero]
      exact restrict_normal _ _
  exact DFunLike.congr_fun he D

/-- The restriction of a product of differentials along the defect, in the position of the letter
`i`. -/
theorem restrict_slot (i : Fin k) (A : Finset (Directions h t)) :
    restrictForm k h t r s (monomial ((A.map (tangent h t r s)).map (slot i _ _))) =
    (monomial (A.map (slot i _ _))) := by
  rw [monomial_sorted,monomial_sorted,← ((slot_mono (h:=h+r) (t:=t+s) i).strictMonoOn (s := A.map (tangent h t r s))).map_finsetSort,
    ← ((tangent_mono (h:=h) (t:=t) (r:=r) (s:=s)).strictMonoOn (s := A)).map_finsetSort,← ((slot_mono (h:=h) (t:=t) i).strictMonoOn (s := A)).map_finsetSort,
    map_list_prod]
  simp only [List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun j _ => ?_
  exact restrict_tip i j

variable (φ : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι) (j : Fin k → J)

/-- If a component of the test field contains a differential in a normal direction, the product of
the differentials of the letters is restricted to zero. -/
theorem restrict_zero (ha : ¬ Tangential h t r s φ x j) :
    restrictForm k h t r s (φ.differentials x j) = 0 := by
  unfold Tangential at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨b,hb⟩ := normal_witness hi
  unfold TestField.differentials
  apply map_ordered_zero _ _ i
  apply map_monomial_zero _ _ (Finset.mem_map_of_mem _ hb)
  exact restrict_normal _ _

/-- If the components of the test field contain only differentials along the defect, the restriction
of their product is that of the restricted test field. -/
theorem restrict_diffs (p : Fin k → Fin r → ℕ) (ha : Tangential h t r s φ x j) :
    restrictForm k h t r s (φ.differentials x j) =
      (restrict odd h t r s φ).differentials (jetLabels x p) j := by
  unfold TestField.differentials
  rw [← AlgHom.id_apply (R := ℂ) (A := Grassmann (PosDir k h t)) (orderedProduct _)]
  apply map_ordered_eq
  intro i
  obtain ⟨A,hA⟩ := ha i
  change restrictForm k h t r s (monomial ((φ.forms (x i) (j i)).map (slot i _ _))) =
    monomial ((pull h t r s (φ.forms (x i) (j i))).map (slot i _ _))
  rw [← hA,pull_map,restrict_slot]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
