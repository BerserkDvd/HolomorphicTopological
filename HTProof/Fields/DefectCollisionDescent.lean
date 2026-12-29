module

public import HTProof.Fields.DefectWardRight

/-!
# The vector field on the defect depends only on the two couplings

Layer F, for statement D3 of `SPEC.md` with a defect (section 7), for the sums of
`DefectOriented.lean`. The component `eta` of the vector field on the defect is defined for
presentations of the couplings by words. It does not depend on the presentations (`eta_congr`), and
neither does the anomaly (`anomaly_congr`).

The proof. The sum over the upper faces at the scale `L` does not depend on the presentations
(`surface_congr`), by the same argument as for the action (`order_congr`). Its limit for `L → 0`
consists of the terms in which all vertices of a graph come together (`radial`). They are the
integral of `eta` on a test field, and an interaction on the defect is determined by its integrals
on all test fields.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

variable (B' : Presentation G P (h+r+(t+s)) g)
  (Y' : Presentation (labels G.odd h t r) P (h+t) δ)

/-- The sum over the upper faces of the graphs with the words `e v` at the vertices is the
contribution `value` at a scale of the type `Graph.Defect.Upper`. -/
theorem surface_value (e : Fin (n+1) → B.Index ⊕ Y.Index) (hn : 0 < n) :
    faceSign (marked e) h t r s •
      Marked.graphSeries (Graph.Defect.Upper.mk L) (tuple φ B Y e) =
    value φ B Y e (Graph.Defect.Upper.mk L) := by
  rw [tuple,value]
  split
  · rename_i hd
    rw [Marked.integral_evaluate _ _ _ _ _ _ _ _ hn hd]
    rfl
  · rw [map_zero,smul_zero]

/-- The sum over the upper faces of all graphs is a sum over the tuples of words of the two
couplings. -/
theorem surface_eval (b : ℕ) :
    Marked.graphSeries (Graph.Defect.Upper.mk L) (faces φ B Y b) =
      ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
        ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, value φ B Y e (Graph.Defect.Upper.mk L) := by
  simp only [faces,weighted,map_sum,map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·)
    (Finset.sum_congr rfl fun e _ => surface_value φ B Y e (Nat.succ_pos _))

include hG hc hL in
/-- The sum over the upper faces does not depend on the presentations of the couplings. -/
theorem surface_congr (b : ℕ) :
    Marked.graphSeries (Graph.Defect.Upper.mk L) (faces φ B Y b) =
      Marked.graphSeries (Graph.Defect.Upper.mk L) (faces φ B' Y' b) := by
  rw [surface_eval,surface_eval]
  have hp : 0 < Graph.Defect.Upper.mk L := hL
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [order_congr φ B Y hG hc hp B' Y' (Nat.succ_pos k)]

omit [LinearOrder σ] [Fintype σ] in
/-- The sum over the upper faces tends for `L → 0` to the terms in which all vertices of a graph
come together. -/
theorem radial (p : Module.Dual ℂ (Response σ R)) (x : Mixed h t r s σ R)
    (hc : 0 < r+s) :
    Tendsto (fun L => p (Marked.graphSeries (Graph.Defect.Upper.mk L) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (p x.collision)) := by
  have he (f : Graph.Defect.Diagram h t r s → ℂ) :
      Graph.Defect.Series.eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [Marked.graphSeries,Graph.Defect.Series.collision,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (Graph.Defect.surface_limit d hc).smul tendsto_const_nhds

include hG hc in
/-- The terms in which all vertices of a graph come together do not depend on the presentations of
the couplings. -/
theorem collision_congr (b : ℕ) :
    (faces φ B Y b).collision = (faces φ B' Y' b).collision := by
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  refine hp ?_
  rw [map_sub,sub_eq_zero]
  have he : (fun L => p (Marked.graphSeries (Graph.Defect.Upper.mk L) (faces φ B Y b))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun L => p (Marked.graphSeries (Graph.Defect.Upper.mk L) (faces φ B' Y' b)) :=
    eventually_nhdsWithin_of_forall fun L hL => congrArg p (surface_congr φ B Y hG hc hL B' Y' b)
  exact tendsto_nhds_unique ((radial p (faces φ B Y b) hc).congr' he)
    (radial p (faces φ B' Y' b) hc)

include hG in
/-- **The component of the vector field on the defect does not depend on the presentations** of the
two couplings. -/
theorem eta_congr : eta B Y hc = eta B' Y' hc := by
  refine sub_eq_zero.mp ((integral_eq_zero_iff G.odd t s (eta B Y hc - eta B' Y' hc)).mp ?_)
  intro σ J _ _ _ ψ
  erw [map_sub]
  rw [← collision_eta,← collision_eta,collision_congr ψ B Y hG hc B' Y',sub_self]

include hL in
/-- **The anomaly at the scale `L` does not depend on the presentations** of the two couplings. -/
theorem anomaly_congr : anomaly φ B Y hG hc L = anomaly φ B' Y' hG hc L := by
  have he : direction B Y hc = direction B' Y' hc := by
    apply Subtype.ext
    exact congrArg ((-1 : ℂ)^(r+s) • ·) (eta_congr B Y hG hc B' Y')
  rw [ward_right φ B Y hG hc hL (by omega),ward_right φ B' Y' hG hc hL (by omega),he]

end HTProof.Pairing.Defect.Oriented
end
