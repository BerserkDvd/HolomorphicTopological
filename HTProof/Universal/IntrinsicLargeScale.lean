module

public import HTProof.Universal.HeatRescale
public import HTProof.Universal.UpperFaces

/-!
# The upper faces of a graph with a defect at large scales

Layer U, for D1 in section 7 of `SPEC.md`. The defect has codimension `r + s > 0`. A diagram has
vertices in the bulk and on the defect. Its bulk edges have `h + r` complex and `t + s` real
dimensions, its defect edges have `h` and `t`. The upper face of the edge `e` at the scale `L`
(`Diagram.upper`) is the integral of the component without `dt_e` over the positions, and then over
the other times in `(0, L]`, at `t_e = L`. It converges for every `L > 0`
(`Diagram.upper_integrable`). Its sign `Diagram.faceSign` does not depend on `L`.

Let the test form `a` have compact support in the positions of all vertices, and let `h + t > 0`, so
that every edge has positive dimension. Then each upper face tends to zero for `L → ∞`
(`Diagram.upper_large`), and so does their sum (`Diagram.upperSum_large`).

For the proof let `x_j` be the difference of the positions of the ends of the edge `j`. The integral
over the positions at the times `t` is that at the times `t' = t / (1 + t)` for the test form
`a' = exp (∑_j |x_j|²) a`, times the number

  `∏_j κ_j^(H_j) (√κ_j)^(T_j) · ∏_i κ_(q i) · ∏_(j ≠ e) κ_j`,  where `κ_j = 1 / (1 + t_j)`

(`integratePos_heat`). Here `H_j` and `T_j` are the dimensions of the edge `j`, and the word `q`
lists the edges of the holomorphic derivatives. One form `a'` serves both kinds of edges: the ends
of a defect edge lie on the defect, so that its Gaussian also has the exponent `|x_j|² / t_j`.
Because of its compact support `a'` is again test data. So the integrals at the times `t'`, which
are less than one, have the bounds of `test_converges`. With these bounds and the number above the
integral over the face tends to zero (`Majorized.tendsto_face_large`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.Diagram

open MeasureTheory Filter Topology

variable {h t r s : ℕ} (d : Diagram h t r s)

/-- **An upper face at large scales.** If the test form has compact support in the positions of all
vertices, the face on which the time of the edge `e` is `L` tends to zero for `L → ∞`. -/
theorem upper_large (hd : 0 < h+t) (hc : 0 < r+s) (ha : d.Compact) (e : Fin (d.m+1)) :
    Tendsto (d.upper e) atTop (𝓝 0) := by
  have hb := (test_converges d.connected d.marked d.unmarked d.allowed hc d.q
    (d.test.heatTest ha d.G.lift fun _ => 1) (Finset.univ.erase e)).bound one_pos
  simp only [one_smul] at hb
  have hf := (hb.tendsto_face_large e (edgeDim_pos hd d.E r s) (fun i => (d.q i).1)
    fun _ hτ => integratePos_heat d.allowed d.q d.a _ hτ).const_mul (d.faceSign e)
  rw [mul_zero] at hf
  refine hf.congr fun L => ?_
  rw [← integral_const_mul]
  rfl

/-- **The upper faces at large scales.** If the test form has compact support in the positions of
all vertices, the sum of the upper faces tends to zero for `L → ∞`. -/
theorem upperSum_large (hd : 0 < h+t) (hc : 0 < r+s) (ha : d.Compact) :
    Tendsto d.upperSum atTop (𝓝 0) := by
  have hs := tendsto_finsetSum Finset.univ fun e _ => d.upper_large hd hc ha e
  rw [Finset.sum_const_zero] at hs
  exact hs

end HTProof.Graph.Defect.Intrinsic.Diagram
end
