module

public import HTProof.Fields.DefectSquareTrace
public import HTProof.Fields.DefectJacobiGraph

/-!
# The upper faces of the contracted graphs tend to zero at small scales

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). The sum `traced` over the upper
faces of the contracted graphs of a graph tends to zero for `L → 0` (`traced_limit`). The term of a
set `B` of vertices tends to the action of the term `Marked.nested` of the quadratic identity on the
test form, up to a sign and the normalization of the volume (`traced_eq`, `Marked.paired_limit`). If
this term is not zero, the sign does not depend on `B` (`trace_support`). So the sum of the limits
is zero by the quadratic identity (`Marked.jacobi_test`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
open Koszul JetWord
variable {n m k l h t r s : ℕ}

variable (hc : 0 < r+s) (d : Diagram h t r s)

/-- The factor `adjustment` of the graph with `B` contracted, divided by the sign of the term of `B`
in the quadratic identity. -/
def traceFactor (B : Finset (Fin d.n)) :=
  adjustment (Upper.mk 0) (outerMarks d.D B) h t r s *
    (-1 : ℂ)^Rim.degree d.D B h t r s

/-- The sum over the upper faces of the contracted graphs is the sum of the terms
`Graph.Defect.Diagram.paired` of Stokes' theorem, each multiplied by its factor `traceFactor`. -/
theorem traced_eq (L : ℝ) :
    traced hc d L =
      ∑ B ∈ Finset.univ.erase Finset.univ, traceFactor d B * d.paired hc B L := by
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [traceFactor,Diagram.paired,mul_assoc,← mul_assoc ((-1 : ℂ)^_),negOne_sq,one_mul]
  rfl

/-- If the term of `B` in the quadratic identity is not zero, the factor `traceFactor` is the sign
`globalPhase`, which does not depend on `B`. -/
theorem trace_support (B : Finset (Fin d.n)) :
    traceFactor d B • Marked.nested d.D d.G B t hc d.q =
      globalPhase h t r s • Marked.nested d.D d.G B t hc d.q := by
  by_cases ht : Graph.Defect.tau d.D d.G Finset.univ h t r s = 1
  case neg => rw [Marked.nested_zero _ _ _ hc _ ht,smul_zero,smul_zero]
  by_cases hi : Graph.Defect.tau d.D d.G B h t r s = 0
  case neg =>
    have hz : cutOperator d.D d.G B d.q t hc = 0 := dite_eq_right (fun h => hi h.1)
    simp [Marked.nested,hz]
  have ho : Graph.Defect.tau (outerMarks d.D B) (d.G.contract B) Finset.univ h t r s = 0 := by
    rw [contract_tau (Finset.mem_univ _),show Graph.expand B Finset.univ = Finset.univ by
      ext; simp,hi,ht]
    decide
  rw [traceFactor,upper_phase _ _ _ _ d.marked hc ho,mul_assoc,negOne_sq,mul_one]

/-- **The sum over the upper faces of the contracted graphs** of a graph tends to zero for
`L → 0`. -/
theorem traced_limit :
    Tendsto (traced hc d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let a : Probe d.n h t r s := ⟨d.a,d.test⟩
  have hl := tendsto_finsetSum (Finset.univ.erase (Finset.univ : Finset (Fin d.n)))
    (fun B hB => (Marked.paired_limit hc d B (Finset.mem_erase.mp hB).1).const_mul (traceFactor d B))
  have he (B) :
      traceFactor d B * (vertexFactor h * Graph.Defect.action a (Marked.nested d.D d.G B t hc d.q)) =
        vertexFactor h * (globalPhase h t r s * Graph.Defect.action a (Marked.nested d.D d.G B t hc d.q)) := by
    have hh := congrArg (Graph.Defect.action a) (trace_support hc d B)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
    rw [mul_left_comm,hh]
  have hz := Marked.jacobi_test d.D hc d.G d.connected d.marked d.q a
  simp only [a] at he hz
  simp only [he,← Finset.mul_sum,← map_sum,hz,mul_zero] at hl
  exact hl.congr' (Eventually.of_forall fun L => (traced_eq hc d L).symm)

/-- For a formal sum `x` of graphs the sum over the upper faces of the contracted graphs tends to
zero for `L → 0`, after any linear function `p` of the values. -/
theorem traced_series {M : Type} [AddCommGroup M] [Module ℂ M] (p : Module.Dual ℂ M)
    (x : Series h t r s M) :
    Tendsto (fun L => p (Series.eval (fun d => traced hc d L) x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he (f : Diagram h t r s → ℂ) :
      Series.eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [he,map_sum,map_smul]
  simpa using tendsto_finsetSum x.support
    (fun d _ => (traced_limit hc d).smul (tendsto_const_nhds (x := p (x d))))


end HTProof.Pairing.Defect.Oriented
end
