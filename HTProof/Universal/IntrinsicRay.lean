module

public import HTProof.Universal.IntrinsicBoxes
public import HTProof.Universal.IntrinsicFaceEstimate
public import HTProof.Universal.GraphCollisionRay

/-!
# An integrable bound for the faces on which some times go to zero

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let the codimension of the defect be positive, and let the Schwinger times of some edges go to zero
with a common scale, while the other times are kept. The density on the face of an edge `e` is the
integral over the positions of the component of the form of the graph without `dt_e`, with a sign
(`faces`, `vector`). The file brings the bounds for these densities into the form which is needed
for the lemmas of layer A on the faces of a box.

* `sector_bound`: a bound for the density on the face of an edge, for times in `(0, L]` which
  increase in an order `σ` with the strict rank inequality `FaceGap`. The constant does not depend
  on the order.
* `marked_bound`: the density on the face `t_e = c`, multiplied by the product of the other times
  and by `√c`, is at most a constant times the square root of each time (`MarkedBound`). So the
  rescaled densities have an integrable bound which does not depend on the scale.
* `inner_of_ray`: if the rescaled densities converge at every point, the integrals over the faces of
  the edges whose times go to zero converge to the integrals of the limits.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ}
  {x y : Times (d.m+1)}

/-- The density on the upper face `t_e = a` is the function `vector` of the edge `e` at this
point. -/
theorem faces_eq (e : Fin (d.m+1)) {a : ℝ} (ha : 0 < a)
    {u : Times d.m} (hu : ∀ i, 0 < u i) :
    d.faces e a u = d.vector e (Fin.insertNth (α := fun _ => ℝ) e a u) :=
  (d.vector_eq e (insertNth_pos e ha hu)).symm

/-- The density on an upper face is continuous in the other times. -/
theorem faces_continuous (e : Fin (d.m+1)) (a : ℝ) (ha : 0 < a) (_ : a ≤ L) :
    ContinuousOn (d.faces e a) (BoxTrace.cube _ L) := by
  let ins := Fin.insertNth (α := fun _ => ℝ) e a
  have hi : Continuous ins :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  apply ContinuousOn.congr (f := d.vector e ∘ ins)
  · exact fun u hu => ((d.vector_diff e
      (insertNth_pos e ha fun i => (hu i (Set.mem_univ _)).1)).continuousAt.comp
        hi.continuousAt).continuousWithinAt
  · exact fun u hu => d.faces_eq e ha (fun i => (hu i (Set.mem_univ _)).1)

include hc

/-- **The bound in an order of the times.** Let the times in `(0, L]` increase in the order `σ`, let
the inequality `FaceGap` hold for this order, and let `t_j` be the time at the place `j` of the
order. The density on the face of the edge `e`, times the product of the other times, is at most
`C √t_j` if `tail` is true, and at most `C √t_i / √t_j` for every edge `i` if `tail` is false. One
constant `C` serves for all orders. -/
theorem sector_bound (tail : Bool) (hL : 0 < L) (e : Fin (d.m+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (d.m+1), (∀ i, 0 < u i) → (∀ i, u i ≤ L) →
      ∀ σ : Equiv.Perm (Fin (d.m+1)), Monotone (u ∘ σ) → ∀ j,
      FaceGap tail d.D d.G h t r s e σ j → ∀ i,
        ‖d.vector e u‖ * (∏ l ∈ Finset.univ.erase e, u l) * weightFactor tail (u (σ j)) ≤
          C * Real.sqrt (u (if tail then σ j else i)) := by
  let A := {p : Equiv.Perm (Fin (d.m+1)) × Fin (d.m+1) //
    FaceGap tail d.D d.G h t r s e p.1 p.2}
  choose C h0 hb using fun p : A =>
    (test_weighted (Finset.notMem_erase e Finset.univ)
      p.prop d.connected d.marked d.unmarked d.allowed hc d.q d.test).weight hL
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun p _ => h0 p)
  refine ⟨‖d.faceSign e‖ * ∑ p, C p, mul_nonneg (norm_nonneg _) hn, fun u hu ht σ hm j hj i => ?_⟩
  let p : A := ⟨(σ,j),hj⟩
  have he := Finset.single_le_sum (f := C) (fun p _ => h0 p) (Finset.mem_univ p)
  rw [d.vector_eq e hu,norm_mul,mul_assoc ‖d.faceSign e‖,mul_assoc ‖d.faceSign e‖,
    mul_assoc ‖d.faceSign e‖]
  exact mul_le_mul_of_nonneg_left ((hb p u hu ht hm i).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- The bound `sector_bound` for `tail = false`, multiplied by `√t_j`. -/
theorem interior_bound (hL : 0 < L) (e : Fin (d.m+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (d.m+1), (∀ i, 0 < u i) → (∀ i, u i ≤ L) →
      ∀ σ : Equiv.Perm (Fin (d.m+1)), Monotone (u ∘ σ) → ∀ j,
      FaceGap false d.D d.G h t r s e σ j → ∀ i,
        ‖d.vector e u‖ * (∏ l ∈ Finset.univ.erase e, u l) * Real.sqrt (u (σ j)) ≤
          C * Real.sqrt (u i) :=
  d.sector_bound hc false hL e

/-- The densities on the upper faces satisfy `MarkedBound`: multiplied by the other times and by the
square root of the fixed time, they are at most a constant times the square root of each time. -/
theorem marked_bound (hL : 0 < L) : MarkedBound d.faces L := by
  intro e
  obtain ⟨C,hC,hb⟩ := d.interior_bound hc hL e
  refine ⟨C,hC,fun a ha hle u hu i => ?_⟩
  let v := Fin.insertNth (α := fun _ => ℝ) e a u
  have ht : ∀ j, v j ≤ L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [v,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨hle,fun j => (hu j (Set.mem_univ _)).2⟩
  let σ := Tuple.sort v
  have hp := fun j => (hu j (Set.mem_univ _)).1
  have h := hb v (insertNth_pos e ha hp) ht σ (Tuple.monotone_sort v) (σ.symm e)
    (fun _ _ _ _ h1 h2 => False.elim (by simp at h2; omega)) i
  rw [σ.apply_symm_apply] at h
  rw [d.faces_eq e ha hp]
  simpa only [v,prod_erase_insertNth,Fin.insertNth_apply_same] using h

/-- **Limits at fixed ratios of the times suffice.** If the rescaled densities on the faces of the
edges whose times go to zero converge at every point, then the sum of the integrals over these faces
converges to the sum of the integrals of the limits. -/
theorem inner_of_ray (hL : 0 < L) (hv : Valid L x y)
    (p : Fin (d.m+1) → Times d.m → ℂ)
    (hp : ∀ e ∈ zeros x, ∀ u ∈ ratios x y e,
      Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 (p e u))) :
    Tendsto (inner d.faces x y) (𝓝[>] 0)
      (𝓝 (∑ e ∈ zeros x, ∫ u in ratios x y e, p e u)) :=
  BoxTrace.tendsto_inner_of_ray _ (d.marked_bound hc hL) d.faces_continuous hL hv p hp

end HTProof.Graph.Defect.Intrinsic.Diagram
end
