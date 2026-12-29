module

public import HTProof.Universal.DefectSpectator

/-!
# Integrating the spectators before a collision

Layer U, for section 7 of `SPEC.md`, U8(d). Let `C` be a tight set of vertices of a graph. At fixed
times of the edges outside `C`, the integral `smear` over the positions of the other vertices is a
function of the positions of the vertices in `C`, which does not depend on the times of the edges in
`C` (`frozen`). The flux of the graph through an upper face of an edge in `C` is the integral of the
corresponding kernel of the graph induced on `C` (`pointPair`) times this function (`flow_smear`).
One function works for every edge in `C` and for all positive times of the edges in `C`
(`smear_flow`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

section Times

variable {S : Finset (Fin m)} {τ : ↥(Sᶜ) → ℝ}

/-- The times `τ` of the edges outside `S`, and the time one for the edges in `S`. -/
def frozen (S : Finset (Fin m)) (τ : ↥(Sᶜ) → ℝ) (i : Fin m) : ℝ :=
  if hi : i ∈ Sᶜ then τ ⟨i,hi⟩ else 1

/-- The frozen times are positive. -/
theorem frozen_pos (ht : ∀ e, 0 < τ e) (i : Fin m) : 0 < frozen S τ i := by
  unfold frozen
  split
  · exact ht _
  · exact one_pos

/-- Outside `S` the times `ν` are the frozen ones, if they are the times `τ` there. -/
theorem frozen_eq {ν : Times m} (he : ∀ j : ↥(Sᶜ), ν j = τ j) {j : Fin m} (hj : j ∉ S) :
    ν j = frozen S τ j := by
  rw [frozen,dite_eq_left (Finset.mem_compl.mpr hj)]
  exact he ⟨j,Finset.mem_compl.mpr hj⟩

end Times

/-- The value of the exterior test at the inner form `y`, at fixed times `τ` of the edges outside
`C`, as a function of all positions. -/
def exteriorScalar (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) (x : Positions n (h+r) (t+s)) : ℂ :=
  externalTest D G C u (a x) (x,frozen (G.edgeSet C) τ) y

/-- The integral of the exterior test over the positions of the spectators, as a function of the
positions of the vertices in `C`. -/
def smear (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) : Inside D C h t r s → ℂ :=
  overSpectators D C (exteriorScalar D G C u a y τ)

/-- The kernel of the graph integral on an upper face of the edge `i`, for the constant test form
`b`. -/
def pointPair (b : Grassmann (PosDir n (h+r) (t+s))) (i : Fin m) (τ : Times m)
    (x : JointSpace n Dᶜ.card h t r s) : ℂ :=
  let p := ambient D (x,τ)
  G.lift.zFactor u p * traceForm D G i p b

/-- The integral of the kernel times a function `f`. -/
def scalarFlow (b : Grassmann (PosDir n (h+r) (t+s))) (f : JointSpace n Dᶜ.card h t r s → ℂ)
    (e : Fin m) (ν : Times m) :=
  ∫ x : JointSpace n Dᶜ.card h t r s, pointPair D G u b e ν x * f x

/-- **The flux of a graph through an upper face of an edge in `C`** is the integral of the kernel of
the graph induced on `C` times the integral over the positions of the spectators. -/
theorem flow_smear (hg : G.Connected) (ha : IsTestData a) {τ : ↥(G.edgeSet C)ᶜ → ℝ}
    {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) b y) {ν : Times m} (hp : ∀ e, 0 < ν e)
    (he : ∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) (i : Fin (G.edgeSet C).card) :
    let K := fun x => normalization D h r * pointPair (innerMarks D C) (G.induced C)
      (G.innerWord C u).get b i (fun l => ν (G.innerEdge C l)) x
    Integrable (fun x => K x * smear D G C u a y τ x) ∧
      flow D G u a (G.innerEdge C i) ν = ∫ x, K x * smear D G C u a y τ x := by
  refine integral_overSpectators D C
    (dominated D u hg ha hp (time (G.innerEdge C i))).integrable fun x w => ?_
  have H := externalTest_eq D G C u (p := ambient D (combine D C h t r s (x,w),ν))
    (q := ambient D (combine D C h t r s (x,w),frozen (G.edgeSet C) τ)) rfl
    (fun j hj => frozen_eq he hj) (fun j _ => hp j) (a (place D C h t r s (x,w)))
  rw [field_inside D G C u a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),map_smul,smul_eq_mul]
  exact (congrArg (fun F : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
    normalization D h r * (_ * F y)) H).trans (mul_assoc _ _ _).symm

/-- **The reduction to the graph induced on a tight set `C`.** The same constant test form `b` and
the same function `smear` serve for all edges in `C` and all positive times. -/
theorem smear_flow (hg : G.Connected) (ha : IsTestData a) (ht : tau D G C h t r s = 0) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)),
    ∀ (τ : ↥(G.edgeSet C)ᶜ → ℝ) (ν : Times m), (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G u a (G.innerEdge C i) ν = normalization D h r *
        scalarFlow (innerMarks D C) (G.induced C) (G.innerWord C u).get b
          (smear D G C u a y τ) i (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ ht'
  refine ⟨b,y,fun τ ν hp he i => (flow_smear D G C u a hg ha hy hp he i).2.trans ?_⟩
  simp only [mul_assoc,integral_const_mul,scalarFlow]

end HTProof.Graph.Defect
end
