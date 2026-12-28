module

public import HTProof.Analysis.BoxSliceLimit
public import HTProof.Universal.GraphExteriorBound
public import HTProof.Universal.GraphCollisionTrace

/-!
# The lower face sum as absolutely convergent mixed moment integrals

Layer U, statement U8(d). This formula applies at every positive upper
time, without hypotheses on the proper traces. `Graph.u8d` identifies the
integrals with the insertions of I.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1)) {L : ℝ}
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem integrableOn_collisionTrace (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) {C : Finset (Fin (n + 1))}
    (hc : C ∈ G.properLamanSets H T) (hs : (G.contract C).Sparse H T) (hL : 0 < L) :
    IntegrableOn (G.collisionTrace f q C) (cube _ L) := by
  have hmax := ((G.mem_properBlocks _).mp (G.contract_mem_blocks hg hd hc hs)).2
  refine integrableOn_of_slices (face (G.wD f q)) hL ?_ _ ?_
  · intro e
    obtain ⟨B,hi,hb⟩ := G.maximal_ray_bound hg hd hf q hL hmax e
    refine ⟨B,hi,fun x y hv hx r hr hrL hlow => ⟨?_, hb x y hv hx r hr hrL hlow⟩⟩
    have hm : MeasurableSet (ratios x y e.val) := measurableSet_region _ _
    refine (hi.mono_set (ratios_subset hv e.val)).mono'
      (ContinuousOn.aestronglyMeasurable ?_ hm)
      ((ae_restrict_iff' hm).mpr (.of_forall (hb x y hv hx r hr hrL hlow)))
    exact ((G.continuousOn_face hg hf q e.val hr).comp
      (continuous_rescale (x ∘ e.val.succAbove) r).continuousOn
      (fun _ hu => rescale_mem hv hr hrL hu)).const_smul (∏ i, factor (x ∘ e.val.succAbove) r i)
  · intro t ht
    exact (G.tendsto_fixedExterior hg hd hf q hc t (fun j => (ht j (Set.mem_univ _)).1)).congr'
      (eventually_nhdsWithin_of_forall fun _ hr => (G.slicedInner_eq (a := f) q t hr).symm)

/-- The proper Laman sets that contribute to the mixed moment formula. -/
noncomputable def maximalLamanSets (H T : ℕ) : Finset (Finset (Fin (n + 1))) := by
  classical
  exact (G.properLamanSets H T).filter fun C => (G.contract C).Sparse H T

/-- **Fixed-scale lower faces for every connected graph, in mixed moments.**
The inner integral is absolutely convergent by `Split.integrableOn_limitFace`,
and the exterior integral by `integrableOn_collisionTrace`. -/
theorem u8d_mixed (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD f q ε L e ε) (𝓝[>] 0)
      (𝓝 (G.wholeTerm f q + ∑ C ∈ G.maximalLamanSets H T,
        ∫ t in cube _ L, G.collisionTrace f q C t)) := by
  classical
  let A := fun C => if (G.contract C).Sparse H T then
    ∫ t in cube _ L, G.collisionTrace f q C t else 0
  have h := G.lowerFlux_of_vertex_traces hg hd hf q hL (G.collisionTrace f q) A
    (fun C _ hs => ite_eq_right hs)
    (fun C hc hs => ⟨G.integrableOn_collisionTrace hg hd hf q hc hs hL, (ite_eq_left hs).symm⟩)
    (fun C hc _ _ _ hv hx => G.tendsto_inner_of_fixedExterior hg hd hf q hL hv hx _
      (G.tendsto_fixedExterior hg hd hf q hc))
  rw [maximalLamanSets, Finset.sum_filter, ← h, G.lowerFlux_eq hg hd hf q hL]
  exact G.tendsto_lowerFaces hg hd hf q hL

end HTProof.Graph
