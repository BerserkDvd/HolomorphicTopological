module

public import HTProof.Universal.DefectCompact
public import HTProof.Universal.DefectSubgraph

/-!
# Testing the induced graph by an orbit representative

Layer U, for section 7 of `SPEC.md`, U8(d). The kernel of a graph is invariant under all common
translations of its vertices which preserve the defect (`pair_translate`). So the flux of a graph
through an upper face of an edge in a tight set `C` is that of the graph induced on `C`, for any
representative of the integral over the positions of the other vertices (`flow_representative`), in
particular for a test form (`compact_flow`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (b : Grassmann (PosDir n (h+r) (t+s)))
  (i : Fin m) (τ : Times m)

/-- The kernel is invariant under the common translations which preserve the defect. -/
theorem pair_translate (ht : ∀ i, 0 < τ i)
    (x : Config D h t r s) (w : translations D h t r s) :
    pointPair D G u b i τ (x + w.val) = pointPair D G u b i τ x := by
  let p := ambient D (x+w.val,τ)
  let q := ambient D (x,τ)
  have he (e : Fin m) : G.edgeMap e p = G.edgeMap e q := by
    simp only [p,q,ambient,edgeMap_apply,map_add,Pi.add_apply,w.prop (G.src e) (G.tgt e),
      add_sub_add_right_eq_sub]
  have hz : G.lift.zFactor u p = G.lift.zFactor u q := by
    simp only [zFactor,lift_anchoredEdgeMap,he]
  have hh : product D G h t r s 0 p = product D G h t r s 0 q := by
    rw [product,Pi.list_prod_apply,Pi.list_prod_apply,List.map_ofFn,List.map_ofFn]
    congr 2
    funext e
    change propagatorAlong (frame D m h t r s) (G.edgeMap e) 0 p =
      propagatorAlong (frame D m h t r s) (G.edgeMap e) 0 q
    rw [propagatorAlong_apply _ _ _ (ht e),propagatorAlong_apply _ _ _ (ht e)]
    simp only [vecsAlong,he]
  change G.lift.zFactor u p * traceForm D G i p b = G.lift.zFactor u q * traceForm D G i q b
  rw [hz,traceForm,traceForm,hh]

/-- The normalization of the volume is not zero. -/
theorem normalization_ne : normalization D h r ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- Against the kernel of a graph, a function has the same integral as its representative. -/
theorem represent_flow (ht : ∀ i, 0 < τ i) {a : Probe n h t r s}
    {f : Config D h t r s → ℂ} (hr : Representative D f b a) (c : ℂ)
    (hi : Integrable (fun x => c * pointPair D G u b i τ x * f x)) :
    (∫ x, c * pointPair D G u b i τ x * f x) =
      c / normalization D h r * flow D G u a.a i τ := by
  obtain ⟨g,hg,h⟩ := hr
  rw [h _ (fun x w => by rw [pair_translate D G u b i τ ht x w]) hi,flow,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [field_trace (D := D) u a.a (x,τ) ht]
  simp only [pointPair,ambient,hg,map_smul,smul_eq_mul]
  field_simp [normalization_ne]

variable (C : Finset (Fin n)) (a : TestForm n (h+r) (t+s))

/-- **The flux of the graph as a flux of the graph induced on `C`**, for a representative `B` of the
integral over the positions of the spectators. -/
theorem flow_representative (hg : G.Connected) (ha : IsTestData a)
    {τ : ↥(G.edgeSet C)ᶜ → ℝ} {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) b y)
    {B : Probe C.card h t r s}
    (hB : Representative (innerMarks D C) (smear D G C u a y τ) b B) :
    ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  intro ν hp he i
  obtain ⟨hi,hf⟩ := flow_smear D G C u a hg ha hy hp he i
  exact hf.trans (represent_flow _ _ _ b i _ (fun _ => hp _) hB _ hi)

/-- There is a test form `B` which represents the spectators for all edges in `C` and all times of
the edges in `C`. -/
theorem compact_flow (hg : G.Connected) (ha : IsTestData a) (ht : tau D G C h t r s = 0)
    (hn : C.Nonempty) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ B : Probe C.card h t r s, ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ ht'
  obtain ⟨B,hB⟩ := (exteriorScalar_decays D G C u a y τ ha hτ).representative D hg hn b
  exact ⟨B,flow_representative D G u C a hg ha hy hB⟩

end HTProof.Graph.Defect
end
