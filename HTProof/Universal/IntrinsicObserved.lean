module

public import HTProof.Universal.IntrinsicSmear
public import HTProof.Universal.IntrinsicExteriorTest
public import HTProof.Universal.DefectCompact

/-!
# Decay in the positions of the other vertices, for two kinds of edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7), for a graph whose edges in `E`
have propagators along the defect. Let `C` be a set of vertices, and let the times of the edges
outside of the induced graph `Γ[C]` be fixed and positive. The function `exteriorScalar` of
`IntrinsicSmear.lean`, which is given by the test form and these edges, decays in the positions of
the vertices which are not in `C` (`exteriorScalar_decays`, in the sense of `DecaysOutside` in
`DefectObserved.lean`). So its integral over these positions has a representative with compact
support (`DecaysOutside.representative`), and its derivatives can be computed under the integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The function `exteriorScalar` decays in the positions of the vertices which are not in `C`, for
positive times. -/
theorem exteriorScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (exteriorScalar D G E C u a y τ) := by
  obtain ⟨v,c,hc,hb⟩ := external_bound D G E C u a ha (frozen_pos ht)
  exact ⟨v,c,hc,hb y⟩

end HTProof.Graph.Defect.Intrinsic
end
