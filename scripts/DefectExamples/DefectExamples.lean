module

public import DefectExamples.Dimensions
public import DefectExamples.LevelJump
public import DefectExamples.Line
public import DefectExamples.Pole
public import DefectExamples.ProjectiveLine

/-!
# Examples with one defect, for clients of `HTProof.Defect`

From the root of the repository, run `lake -d scripts/DefectExamples build`.

* `coverage`: for all dimensions with `h+t > 0` and `r+s > 0` a gauge theory on `ℂ^(h+r) × ℝ^(t+s)`
  with matter on the defect `ℂ^h × ℝ^t` and with a nonzero interaction there. `solve` gives the
  solutions for every nilpotent Lie algebra, and `atPoint` the operators at a point.
* `jump_iff`: the jump of the Chern–Simons level at a surface with chiral matter in `ℂ × ℝ`, and
  `fermion_needs_jump`: a chiral fermion without such a jump is not a theory.
* `level_iff`: the same condition for chiral matter on a surface of any codimension, where the level
  is a propagator from the surface. `pole_iff`: for a surface in `ℂ²` the level needs a pole.
* `ProjectiveLine.solution`: a particle with a projective symmetry on a line in abelian BF theory,
  from the free fields to the solution. The anomaly is cancelled by a term in the bulk whose
  coefficient depends on the position, and `ProjectiveLine.no_solution`: not without the source of
  this term.
* `line`: matter in any representation on a line in Chern–Simons theory on `ℝ³`, with the
  differential on the interactions of the line.
-/
