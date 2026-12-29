module

public import HTProof.Universal.Wall.FormValues
public import HTProof.Universal.DefectSurface
public import HTProof.Universal.IntrinsicGraphValue

/-!
# The value and the anomaly of a graph as integrals over the times

Layer U, for statement D13 of `SPEC.md`. For a graph with vertices of both kinds and with a modified
test form `M a` the value is `graphValue`, the function of the library, for this form
(`Diagram.valueWith_canonical`). The anomaly is, up to a sign, the sum of the upper faces of the
vector field `flow` for the form `M a`, minus the value for the form `M' a` in place of the
differential (`Diagram.anomalyWith_canonical`). The forms need not be smooth.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Grassmann GraphDir
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s) (M M' : FormMap (h+r) (t+s))

/-- The value of a graph with the form `M a`. -/
theorem valueWith_canonical (L : ℝ) :
    d.valueWith M L = graphValue d.D d.G d.E d.q (M _ d.a) L := by
  unfold valueWith densityWith Intrinsic.density
  rw [output_top]
  rfl

/-- The coefficient of the times of all edges but `e` is a component of the vector field `flow`, for
any form `a`. -/
theorem flow_eq (a : TestForm d.n (h+r) (t+s)) (e : Fin (d.m+1)) {τ : Times (d.m+1)}
    (hp : τ ∈ posTimes (d.m+1)) :
    (-1 : ℂ)^d.positionDegree * flow d.D d.G d.E d.q a e τ = d.faceSign e *
      integratePos (Intrinsic.density d.D d.G d.E h t r s d.q a (Finset.univ.erase e)) τ := by
  rw [flow, integratePos, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [field, current, LinearMap.comp_apply, LinearMap.mulLeft_apply, top,
    LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, d.projected_time,
    projected _ _ _ _ _ d.allowed (z, τ) hp, mul_smul_comm, map_smul, smul_eq_mul, faceSign,
    Intrinsic.density, d.erase]
  rw [coeff_univ_θ_mul (d.dt e)]
  ring_nf
  congr 9 <;> exact Subsingleton.elim _ _

/-- **The anomaly of a graph** with the form `M a` and with `M' a` for its differential: the upper
faces of the vector field for `M a` minus the value for `M' a`. -/
theorem anomalyWith_canonical {L : ℝ} (hL : 0 < L) : d.anomalyWith M M' L =
    (-1 : ℂ)^d.positionDegree * (rimFlux (flow d.D d.G d.E d.q (M _ d.a)) L -
      graphValue d.D d.G d.E d.q (M' _ d.a) L) := by
  rw [mul_sub, ← valueWith_canonical, rim_eq _ hL, Finset.mul_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun e _ => ?_)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun x hx => ?_
  exact (d.flow_eq (M _ d.a) e (insertNth_pos e hL fun i => (hx i (Set.mem_univ _)).1)).symm

end HTProof.Graph.Defect.Intrinsic.Diagram
end
