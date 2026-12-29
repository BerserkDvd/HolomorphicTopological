module

public import HTProof.Universal.DefectSmear
public import HTProof.Universal.IntrinsicLine

/-!
# The integral over the positions of the other vertices, for two kinds of edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7), for a graph whose edges in `E`
have propagators along the defect. Let `C` be a set of vertices. At fixed times of the edges outside
of the graph `Γ[C]` induced on `C`, the test form and these edges give a function of all positions
(`exteriorScalar`). Its integral over the positions of the vertices which are not in `C` is `smear`.
The flux of the graph through an upper face of an edge in `Γ[C]` is the integral of the kernel of
`Γ[C]` times `smear` (`flow_smear`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The function of all positions which is given by the test form and the edges outside of `Γ[C]`,
at fixed times `τ` of these edges, for the component `y` of the forms of `Γ[C]`. -/
def exteriorScalar (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) (x : Positions n (h+r) (t+s)) : ℂ :=
  externalTest D G E C u (a x) (x,frozen (G.edgeSet C) τ) y

/-- The integral of `exteriorScalar` over the positions of the vertices which are not in `C`, as a
function of the positions of the vertices in `C`. -/
def smear (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) : Inside D C h t r s → ℂ :=
  overSpectators D C (exteriorScalar D G E C u a y τ)

/-- The kernel of the graph integral on an upper face of the edge `i`, for the constant test form
`b`. -/
def pointPair (b : Grassmann (PosDir n (h+r) (t+s))) (i : Fin m) (τ : Times m)
    (x : JointSpace n Dᶜ.card h t r s) : ℂ :=
  let p := ambient D (x,τ)
  G.lift.zFactor u p * traceForm D G E i p b

/-- **The flux of a graph through an upper face of an edge in `Γ[C]`** is the integral of the kernel
of `Γ[C]` times the integral `smear` over the positions of the other vertices. -/
theorem flow_smear (had : E ⊆ G.edgeSet D) (hg : G.Connected) (ha : IsTestData a)
    {τ : ↥(G.edgeSet C)ᶜ → ℝ} {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) (innerSpecies G E C) b y) {ν : Times m}
    (hp : ∀ e, 0 < ν e) (he : ∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) (i : Fin (G.edgeSet C).card) :
    let K := fun x => normalization D h r * pointPair (innerMarks D C) (G.induced C)
      (innerSpecies G E C) (G.innerWord C u).get b i (fun l => ν (G.innerEdge C l)) x
    Integrable (fun x => K x * smear D G E C u a y τ x) ∧
      flow D G E u a (G.innerEdge C i) ν = ∫ x, K x * smear D G E C u a y τ x := by
  refine integral_overSpectators D C
    (dominated D E u hg ha hp (GraphDir.time (G.innerEdge C i))).integrable fun x w => ?_
  have H := externalTest_eq D G E C u (p := ambient D (combine D C h t r s (x,w),ν))
    (q := ambient D (combine D C h t r s (x,w),frozen (G.edgeSet C) τ)) rfl
    (fun j hj => frozen_eq he hj) (a (place D C h t r s (x,w)))
  rw [field_inside D G E C u had a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),map_smul,
    smul_eq_mul]
  exact (congrArg (fun F : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
    normalization D h r * (_ * F y)) H).trans (mul_assoc _ _ _).symm

end HTProof.Graph.Defect.Intrinsic
end
