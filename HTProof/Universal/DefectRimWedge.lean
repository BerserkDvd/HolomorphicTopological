module

public import HTProof.Universal.DefectCutWedge
public import HTProof.Universal.DefectRimSeparate

/-!
# The sign of a marked edge outside a contracted set of vertices

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The differential of the Schwinger
time of an edge `j` outside the set `C` of vertices is inserted into the integrand. The functional
`rimTop` on forms is minus the top coefficient after this differential is multiplied from the left.
The minus sign appears when the differential is moved into the argument of the parity automorphism
`involute`, which occurs in the functional `externalTest` (`cut_mark`).

By `cut_external` the value of `externalTest` at the form `relativeVolume` of the graph induced on
`C` is the value of `rimTop` for the contracted graph at the test form times the propagators of the
edges outside `C`, up to the factors of the derivatives and the sign `cutSign`. This is the same
sign as without the marked edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The differential of the time of the edge `e`, on the configurations with the vertices in `D` on
the defect. -/
def clock (e : Fin m) (h t r s : ℕ) :=
  ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))

/-- Minus the top coefficient after multiplication by the differential of the time of `e` from the
left. -/
def rimTop (e : Fin m) (h t r s : ℕ) : Module.Dual ℂ (Grassmann (Dir D m h t r s)) :=
  -(coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (clock D e h t r s))

/-- The pull-back `cutPull` to the contracted graph maps the differential of the time of an edge
outside `C` to that of the same edge. -/
theorem clock_cut (j : Fin (G.edgeSet C)ᶜ.card) :
    cutPull D G C h t r s (clock D (G.outerEdge C j).val h t r s) =
      clock (outerMarks D C) j h t r s := by
  rw [cutPull,clock,ExteriorAlgebra.map_apply_ι,cut_outer]
  rfl

variable (j : Fin (G.edgeSet C)ᶜ.card)

/-- The top coefficient of the product of the differential of the time of `j`, a form `involute x`,
the propagators of the edges outside `C` and the form `relativeVolume` of the induced graph is, up
to a sign, the value of `rimTop` for the contracted graph at the pull-back `cutPull` of `x` times
these propagators. -/
theorem cut_mark {q : X n m h t r s} (hp : ∀ i, 0 < q.2 (G.outerEdge C i))
    (x : Grassmann (Dir D m h t r s)) :
    coeff Finset.univ (clock D (G.outerEdge C j).val h t r s *
      (involute x * outside D G C q *
        cutVolume D G C h t r s)) =
      afterSign D G C h t r s *
        (beforeSign D G C h t r s * (-1 : ℂ)^Fintype.card (Root (innerMarks D C) h t r s)) *
        (-1 : ℂ)^(Fintype.card (Dir (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s) +
          wedgeDegree G C h t r s) *
        rimTop (outerMarks D C) j h t r s
          (cutPull D G C h t r s x * cutPull D G C h t r s (outside D G C q)) := by
  let w := clock D (G.outerEdge C j).val h t r s
  have hw : involute w = -w := CliffordAlgebra.involute_ι _
  have he := cut_top D G C (involute (w * x) * outside D G C q)
  have hh := congrArg (afterSign D G C h t r s * ·) he
  rw [← mul_assoc,after_sq,one_mul,wedge_flip D G C hp,map_mul (cutPull D G C h t r s),
    map_mul (cutPull D G C h t r s),map_mul involute,hw,neg_mul,neg_mul,neg_mul,map_neg] at hh
  unfold w at hh
  rw [clock_cut] at hh
  rw [← mul_assoc,← mul_assoc,cutVolume,← neg_neg (coeff _ _),hh]
  simp only [rimTop,LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_assoc]
  ring

/-- **The value of `externalTest` at the form `relativeVolume`** is, up to the sign `cutSign` and
the factors of the derivatives, the value of `rimTop` for the contracted graph at the test form,
with the differentials of the positions of the vertices in `C` identified, times the propagators of
the edges outside `C`. -/
theorem cut_external {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : Grassmann (PosDir n (h+r) (t+s))) {q : X n m h t r s}
    (hp : ∀ i, 0 < q.2 (G.outerEdge C i)) :
    externalTest (G.outerEdge C j).val D G C u a q
      (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) =
      cutSign D G C h t r s * outsideShift G C u q *
        rimTop (outerMarks D C) j h t r s (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
          (partialPull (collapse C) a) * cutPull D G C h t r s (outside D G C q)) := by
  have hh := cut_mark D G C j hp (pullForm D m h t r s a)
  rw [cut_pullForm] at hh
  simp only [externalTest,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,smul_eq_mul]
  rw [mul_assoc (involute _),← cutVolume,volume_move D G C hp,mul_smul_comm,mul_smul_comm,
    map_smul,smul_eq_mul,← mul_assoc (involute _),← clock,hh,cutSign]
  ring

end HTProof.Graph.Defect.Rim
end
