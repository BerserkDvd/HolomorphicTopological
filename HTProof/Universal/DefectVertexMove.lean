module

public import HTProof.Universal.DefectEdgeSymmetry
public import HTProof.Universal.DefectVertexSign

/-!
# The integral of a graph after a permutation of the vertices

Layer U, for statement U4(a) of `SPEC.md` with a defect (section 7). Let `π` be a permutation of the
vertices of a graph which maps the set `D` of the vertices on the defect to the set `E`. It permutes
the tangential positions of all vertices and the normal positions of the vertices in the bulk
(`changeConfig`). This change of variables preserves the volume (`config_volume`). If the vertices
of the graph and those of the test form are permuted by `π`, the integral of the graph, at fixed
times and over the times in `(0,L]`, is multiplied by `(-1)^N` with `N = vertexInv D π`
(`fibre_vertices`, `graphValue_vertices`). This is the sign of the permutation of the differentials
of the positions.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

open MeasureTheory

/-- The bijection between the numbers of the vertices in the bulk before and after the permutation
`π`. -/
def changeFree (he : ∀ i, π i ∈ E ↔ i ∈ D) : Fin Dᶜ.card ≃ Fin Eᶜ.card :=
  (outerVertex D).toEquiv.trans ((π.subtypeEquiv (p := fun i => i ∈ Dᶜ)
    (q := fun i => i ∈ Eᶜ) (by simp [he])).trans (outerVertex E).symm.toEquiv)

/-- The change of variables: the new position of the vertex `π v` is the old position of `v`. -/
def changeConfig (h t r s : ℕ) (he : ∀ i, π i ∈ E ↔ i ∈ D) :
    Config D h t r s ≃ᵐ Config E h t r s :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space h t) π).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Space r s) (changeFree D E π he))

/-- The change of variables preserves the volume. -/
theorem config_volume :
    MeasurePreserving (changeConfig D E π h t r s he) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => Space h t) π).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Space r s) (changeFree D E π he))

/-- In the bulk the position of `π v` after the change of variables is that of `v` before. -/
theorem config_merge (x : Config D h t r s) (v : Fin n) :
    merge E h t r s (changeConfig D E π h t r s he x) (π v) = merge D h t r s x v := by
  rw [merge_parts,merge_parts]
  have hx : (changeConfig D E π h t r s he x).1 (π v) = x.1 v :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space h t) π x.1 v
  rw [hx]
  by_cases hv : v ∈ D
  · rw [pinned_zero D _ hv,pinned_zero E _ ((he v).mpr hv)]
  · obtain ⟨i,hi⟩ := (outerVertex D).surjective ⟨v,Finset.mem_compl.mpr hv⟩
    have h₁ : (outerVertex D i).val = v := congrArg Subtype.val hi
    have h₂ : (outerVertex E (changeFree D E π he i)).val = π v := by
      simp [changeFree,h₁]
    rw [← h₂,← h₁,collapse_outer,collapse_outer]
    rw [anchorPos_castSucc,anchorPos_castSucc]
    exact congrArg (fun z => joinSpace h t r s (x.1 (outerVertex D i).val,z))
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space r s) (changeFree D E π he) x.2 i)

variable (A : Graph n m) (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))
  {τ : Times m} (ht : ∀ i, 0 < τ i)

include ht in
/-- The form of the graph with permuted vertices and permuted test form is the original form with
permuted differentials, at the permuted positions. -/
theorem source_vertices (x : Positions n (h+r) (t+s)) :
    source (A.permVertices π) q (permForm π a) (x,τ) =
      relabel (permDirV π) (source A q a (x ∘ π,τ)) := by
  have hprod := prod_propagatorAlong_permPos (fun e => A.edgeMap (H := h+r) (T := t+s) e)
    (fun e p => rfl) 0 π (p := (x,τ)) ht
  have hform : (A.permVertices π).testForm (permForm π a) 0 (x,τ) =
      Grassmann.relabel (permDirV π) (A.testForm a 0 (permPos π (x,τ))) := by
    simp only [Graph.testForm,Pi.mul_apply]
    rw [map_mul (Grassmann.relabel (permDirV π)),← posEmbed_relabel]
    exact congrArg _ hprod
  rw [source,source,← testForm_eq_lift,← testForm_eq_lift,hform,map_smul]
  simp only [Graph.zFactor,Graph.lift_anchoredEdgeMap,Graph.permVertices_edgeMap,
    ContinuousLinearMap.comp_apply]
  rfl

include ht he in
/-- A permutation of the vertices of the graph and of the test form multiplies the integral over the
positions, at fixed positive times, by `(-1)^N`, with `N = vertexInv D π`. -/
theorem fibre_vertices :
    positionFibre E (A.permVertices π) q (permForm π a) τ =
      (-1 : ℂ)^vertexInv D π h t r s * positionFibre D A q a τ := by
  rw [positionFibre,positionFibre,← integral_const_mul,← (config_volume D E π he).integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [position_top _ _ _ _ ht,position_top _ _ _ _ ht,source_vertices π _ _ _ ht,
    show merge E h t r s (changeConfig D E π h t r s he x) ∘ π =
      merge D h t r s x from funext (config_merge D E π he x),top_vertices D E π he]

include he in
/-- **A permutation of the vertices** of the graph and of the test form, which maps the vertices `D`
on the defect to `E`, multiplies the integral of the graph by `(-1)^N`, with `N = vertexInv D π`. -/
theorem graphValue_vertices (L : ℝ) :
    graphValue E (A.permVertices π) q (permForm π a) L =
      (-1 : ℂ)^vertexInv D π h t r s * graphValue D A q a L := by
  rw [graphValue,graphValue,← integral_const_mul]
  exact setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ =>
    fibre_vertices D E π he A a q (fun i => (hτ i (Set.mem_univ _)).1)

end HTProof.Graph.Defect
end
