module

public import HTProof.Universal.IntrinsicObserved
public import HTProof.Universal.DefectOrbitFlow

/-!
# Testing the induced graph by an orbit representative

Section 7, U8(d). The marked kernel is invariant under all common
translations allowed by the marks. Its flux on the compactly supported
representative agrees exactly with the original integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r)) (b : Grassmann (PosDir n (h+r) (t+s)))
  (i : Fin m) (τ : Times m)

def pointPair (x : Config D h t r s) :=
  let p := ambient D (x,τ)
  G.lift.zFactor u p * traceForm D G E i p b

theorem pair_translate (ht : ∀ i, 0 < τ i)
    (x : Config D h t r s) (w : translations D h t r s) :
    pointPair D G E u b i τ (x + w.val) = pointPair D G E u b i τ x := by
  let p := ambient D (x+w.val,τ)
  let q := ambient D (x,τ)
  have he (e : Fin m) : G.edgeMap e p = G.edgeMap e q := by
    simp only [p,q,ambient,edgeMap_apply,map_add,Pi.add_apply,w.prop (G.src e) (G.tgt e),
      add_sub_add_right_eq_sub]
  have hz : G.lift.zFactor u p = G.lift.zFactor u q := by
    simp only [zFactor,lift_anchoredEdgeMap,he]
  have hh : product D G E h t r s 0 p = product D G E h t r s 0 q := by
    rw [product,Pi.list_prod_apply,Pi.list_prod_apply,List.map_ofFn,List.map_ofFn]
    congr 2
    funext e
    change edge D G E h t r s e 0 p = edge D G E h t r s e 0 q
    unfold edge
    split <;> rw [propagatorAlong_apply _ _ _ (ht e),propagatorAlong_apply _ _ _ (ht e)] <;>
      simp only [vecsAlong,ContinuousLinearMap.comp_apply,he]
  change G.lift.zFactor u p * traceForm D G E i p b = G.lift.zFactor u q * traceForm D G E i q b
  rw [hz,traceForm,traceForm,hh]

theorem represent_flow (had : E ⊆ G.edgeSet D) (ht : ∀ i, 0 < τ i) {a : Probe n h t r s}
    {f : Config D h t r s → ℂ} (hr : Representative D f b a) (c : ℂ)
    (hi : Integrable (fun x => c * pointPair D G E u b i τ x * f x)) :
    (∫ x, c * pointPair D G E u b i τ x * f x) =
      c / normalization D h r * flow D G E u a.a i τ := by
  obtain ⟨g,hg,h⟩ := hr
  rw [h _ (fun x w => by rw [pair_translate D G E u b i τ ht x w]) hi,flow,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [field_trace had u a.a (x,τ) ht]
  simp only [pointPair,ambient,hg,map_smul,smul_eq_mul]
  field_simp [normalization_ne]

variable (C : Finset (Fin n)) (a : TestForm n (h+r) (t+s))

local instance ambientBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

def Normalized (b : Grassmann (PosDir n (h+r) (t+s))) (y : Grassmann (Dir D m h t r s)) :=
  ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
    (∀ j, 0 < q.2 j) → pulse D G E u e q = (G.lift.zFactor u q * traceForm D G E e q b) • y

theorem inner_allowed (had : E ⊆ G.edgeSet D) :
    innerSpecies G E C ⊆ (G.induced C).edgeSet (innerMarks D C) := by
  rw [← inner_species (G := G) (E := G.edgeSet D) rfl]
  exact fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,had (Finset.mem_filter.mp hi).2⟩

theorem flow_representative (had : E ⊆ G.edgeSet D) (hg : G.Connected) (ha : IsTestData a)
    {τ : ↥(G.edgeSet C)ᶜ → ℝ} {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) (innerSpecies G E C) b y)
    {B : Probe C.card h t r s}
    (hB : Representative (innerMarks D C) (smear D G E C u a y τ) b B) :
    ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G E u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  intro ν hp he i
  let M := innerMarks D C
  let K := pointPair M (G.induced C) (innerSpecies G E C) (G.innerWord C u).get b i (fun j => ν (G.innerEdge C j))
  let F := fun z => field D G E u a (GraphDir.time (G.innerEdge C i)) (z,ν)
  have hi : Integrable F := (dominated D E u hg ha hp (GraphDir.time (G.innerEdge C i))).integrable
  have hh : (fun x => ∫ w, F (combine D C h t r s (x,w))) =
      fun x => normalization D h r * K x * smear D G E C u a y τ x := by
    funext x
    rw [smear,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    let z := combine D C h t r s (x,w)
    have H : externalTest D G E C u (a (merge D h t r s z)) (ambient D (z,ν)) =
        externalTest D G E C u (a (merge D h t r s z)) (ambient D (z,frozen (G.edgeSet C) τ)) := by
      refine externalTest_eq D G E C u (p := ambient D (z,ν))
        (q := ambient D (z,frozen (G.edgeSet C) τ)) rfl (fun j hj => ?_) _
      change ν j = frozen (G.edgeSet C) τ j
      rw [frozen,dite_eq_left (Finset.mem_compl.mpr hj)]
      exact he ⟨j,Finset.mem_compl.mpr hj⟩
    dsimp only [F]
    rw [field_inside D G E C u had a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),
      map_smul,smul_eq_mul,mul_assoc (normalization D h r) (K x)]
    exact congrArg (fun L : Grassmann (Dir M (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
      normalization D h r * (K x * L y)) H
  have hi' := spectator_integrable D C hi
  rw [hh] at hi'
  change (∫ z, F z) = _
  rw [position_fubini D C hi]
  exact (congrArg (fun U : Inside D C h t r s → ℂ => ∫ x, U x) hh).trans
    (represent_flow M (G.induced C) _ _ b i _ (inner_allowed D G E C had) (fun j => hp _) hB _ hi')

theorem compact_flow (had : E ⊆ G.edgeSet D) (hg : G.Connected) (ha : IsTestData a) (ht : tau D G E C h t r s = 0)
    (hn : C.Nonempty) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ B : Probe C.card h t r s, ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G E u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) (innerSpecies G E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ _ ht'
  obtain ⟨B,hB⟩ := smear_compact D E G C u a y τ hg ha hτ hn b
  exact ⟨B,flow_representative D G E u C a had hg ha hy hB⟩

end HTProof.Graph.Defect.Intrinsic
end
