module

public import HTProof.Universal.IntrinsicWickPhase

/-!
# The signs of Wick's theorem for graphs with bulk and defect vertices

Layer U, for section 7 of `SPEC.md`. Let the bulk have dimension `d` and the defect dimension `p`. A
mixed graph has bulk edges, whose forms `𝒫_e` have degree `d`, and defect edges, whose forms have
degree `p`. Its raw amplitude is the coefficient of `dt_1 ⋯ dt_m` in the integral of `a 𝒫_1 ⋯ 𝒫_m`.
In Wick's theorem the propagators `P_e`, the coefficients of `dt_e`, stand in front of the remaining
fields. Moving them there gives the sign `mixedOrder`. The boundary terms of the graph have the sign
`mixedMaster`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic

open scoped Classical

variable {n m : ℕ} (D : Finset (Fin n)) (F : Finset (Fin m)) (h t r s : ℕ)

/-- The number of edges whose forms have even degree. -/
def evenEdges : ℕ :=
  (if Even (h+t) then F.card else 0) + if Even (h+r+(t+s)) then Fᶜ.card else 0

/-- The number of vertices whose positions have odd dimension. -/
def oddVertices : ℕ :=
  (if Even (h+t) then 0 else D.card) + if Even (h+r+(t+s)) then 0 else Dᶜ.card

/-- The sign of the amplitude of a graph in Wick's theorem, relative to the raw amplitude. The
factor `wickPhase` depends on the order of the two kinds of edges. -/
def mixedOrder : ℂ := wickPhase F h t r s *
  (-1) ^ ((evenEdges F h t r s).choose 2 + evenEdges F h t r s * oddVertices D h t r s)

/-- The sign of the boundary terms of a graph in Wick's theorem, relative to the raw ones. -/
def mixedMaster : ℂ := -(wickPhase F h t r s *
  (-1) ^ ((evenEdges F h t r s + 1).choose 2 + evenEdges F h t r s * oddVertices D h t r s))

end HTProof.Graph.Defect.Intrinsic
end
