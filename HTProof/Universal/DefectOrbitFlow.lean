module

public import HTProof.Universal.DefectCompact
public import HTProof.Universal.DefectSubgraph

/-!
# Testing the induced graph by an orbit representative

Section 7, U8(d). The marked kernel is invariant under all common
translations allowed by the marks. Its flux on the compactly supported
representative agrees exactly with the original integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (b : Grassmann (PosDir n (h+r) (t+s)))
  (i : Fin m) (τ : Times m)

def pointPair (x : Config D h t r s) :=
  let p := ambient D (x,τ)
  G.lift.zFactor u p * traceForm D G i p b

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

theorem normalization_ne : normalization D h r ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'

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

open SplitPositions

private theorem finite_rest {k : ℕ} (i : Fin k → Fin n) :
    SigmaFinite (volume : Measure (Rest i → Space h t)) :=
  Measure.pi.sigmaFinite (fun _ : Rest i => (volume : Measure (Space h t)))

private theorem finite_prod {A B : Type} [MeasureSpace A] [MeasureSpace B]
    (_ha : SigmaFinite (volume : Measure A)) (_hb : SigmaFinite (volume : Measure B)) :
    SFinite (volume : Measure (A × B)) := inferInstance

variable (C : Finset (Fin n)) (a : TestForm n (h+r) (t+s))

theorem spectator_integrable {F : Config D h t r s → ℂ} (hf : Integrable F) :
    Integrable (fun x : Inside D C h t r s => ∫ w, F (combine D C h t r s (x,w))) := by
  have hs : SFinite (volume : Measure (Spectators D C h t r s)) :=
    finite_prod (finite_rest (takeVertex C)) (finite_rest (takeFree D C))
  have hh : Integrable (fun z => F (combine D C h t r s z))
      ((volume : Measure (Inside D C h t r s)).prod (volume : Measure (Spectators D C h t r s))) :=
    (combine_volume D C).integrable_comp_of_integrable hf
  exact hh.integral_prod_left

local instance ambientBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

def Normalized (b : Grassmann (PosDir n (h+r) (t+s))) (y : Grassmann (Dir D m h t r s)) :=
  ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
    (∀ j, 0 < q.2 j) → pulse D G u e q = (G.lift.zFactor u q * traceForm D G e q b) • y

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
  let M := innerMarks D C
  let K := pointPair M (G.induced C) (G.innerWord C u).get b i (fun j => ν (G.innerEdge C j))
  let F := fun z => field D G u a (time (G.innerEdge C i)) (z,ν)
  have hi : Integrable F := (dominated D u hg ha hp (time (G.innerEdge C i))).integrable
  have hh : (fun x => ∫ w, F (combine D C h t r s (x,w))) =
      fun x => normalization D h r * K x * smear D G C u a y τ x := by
    funext x
    rw [smear,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    let z := combine D C h t r s (x,w)
    have H : externalTest D G C u (a (merge D h t r s z)) (ambient D (z,ν)) =
        externalTest D G C u (a (merge D h t r s z)) (ambient D (z,frozen (G.edgeSet C) τ)) := by
      refine externalTest_eq D G C u (p := ambient D (z,ν))
        (q := ambient D (z,frozen (G.edgeSet C) τ)) rfl (fun j hj => ?_) (fun j _ => hp j) _
      change ν j = frozen (G.edgeSet C) τ j
      rw [frozen,dite_eq_left (Finset.mem_compl.mpr hj)]
      exact he ⟨j,Finset.mem_compl.mpr hj⟩
    dsimp only [F]
    rw [field_inside D G C u a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),
      map_smul,smul_eq_mul,mul_assoc (normalization D h r) (K x)]
    exact congrArg (fun L : Grassmann (Dir M (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
      normalization D h r * (K x * L y)) H
  have hi' := spectator_integrable D C hi
  rw [hh] at hi'
  change (∫ z, F z) = _
  rw [position_fubini D C hi]
  exact (congrArg (fun U : Inside D C h t r s → ℂ => ∫ x, U x) hh).trans
    (represent_flow M (G.induced C) _ b i _ (fun j => hp _) hB _ hi')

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
  obtain ⟨B,hB⟩ := smear_compact D G C u a y τ hg ha hτ hn b
  exact ⟨B,flow_representative D G u C a hg ha hy hB⟩

end HTProof.Graph.Defect
end
