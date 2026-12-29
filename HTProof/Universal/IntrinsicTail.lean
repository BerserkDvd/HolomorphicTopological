module

public import HTProof.Universal.IntrinsicMove

/-!
# Faces on which the time of a linked edge stays positive

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The codimension of the defect
is positive.

The flux `vector` through the face of an edge `e` is the integral over the positions of the
component of the form of the graph without `dt_e`, with a sign. Two edges `e` and `f` are called
linked (`Linked`) if the fluxes through their faces are proportional to their Schwinger times at all
positive times. This is so for two edges between vertices in a set `C` with `τ(Γ[C]) = 0`
(`tight_link`), and the relation is transitive (`link_trans`).

On the lower face `t_e = ε` let the time of an edge linked to `e` be at least a number `c > 0`. Then
the flux through the face is at most a constant times `ε^δ ∏ t_i^(-1+δ)` with `δ = 1/(2(m+1))`,
where the product is over the other times (`linked_bound`). The product is integrable, and so this
part of the lower face tends to zero with the cutoff `ε`. The theorem on the limit is in
`IntrinsicConcentration.lean`. The bound without a linked edge is `vector_bound`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}

/-- The fluxes through the faces of the edges `e` and `f` are proportional to the times of these
edges, at all positive times. -/
def Linked (e f : Fin (d.m+1)) : Prop :=
  ∀ u : Times (d.m+1), (∀ i, 0 < u i) → (u f : ℂ) * d.vector e u = (u e : ℂ) * d.vector f u

/-- The relation `Linked` is transitive. -/
theorem link_trans {e f g : Fin (d.m+1)} (hef : d.Linked e f) (hfg : d.Linked f g) :
    d.Linked e g := by
  intro u hu
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hu f).ne')
  rw [mul_left_comm,hef u hu,mul_left_comm (u g : ℂ),hfg u hu,mul_left_comm]

/-- Two edges between vertices in a set `C` with `τ(Γ[C]) = 0` are linked. -/
theorem tight_link {C : Finset (Fin d.n)} (ht : tau d.D d.G d.E C h t r s = 0)
    {e f : Fin (d.m+1)} (he : e ∈ d.G.edgeList C) (hf : f ∈ d.G.edgeList C) :
    d.Linked e f := fun _ hp => d.tight_vector ht he hf hp

variable (hc : 0 < r+s)
include hc

/-- For times in `(0, L]` the fluxes through all faces are bounded by a constant times the product
of the powers of the times with the exponent `-1 + 1/(2(m+1))`. -/
theorem vector_bound (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, ∀ u ∈ cube (d.m+1) L,
      ‖d.vector e u‖ ≤ C * ∏ i, u i ^ exponent d.m := by
  have hb (e : Fin (d.m+1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ cube (d.m+1) L,
      ‖d.vector e u‖ ≤ C * ∏ i, u i ^ exponent d.m := by
    have hi := test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test
      (Finset.univ.erase e)
    obtain ⟨C,hC,hb⟩ := scaled_bound (f := integratePos _) hL (hi.bound hL)
    refine ⟨‖d.faceSign e‖ * C,by positivity,fun u hu => ?_⟩
    rw [d.vector_eq e (fun i => (hu i (Set.mem_univ _)).1),norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)
  choose C hn hb using hb
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C i,hn i,fun e u hu => (hb e u hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hi e (Finset.mem_univ _))
    (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu j (Set.mem_univ _)).1.le _)

/-- **The bound on a face with a linked edge.** If on the face `t_e = ε` the time of an edge linked
to `e` is at least `c > 0`, then the flux is bounded by a positive power of `ε` times an integrable
product of powers of the other times. -/
theorem linked_bound (hL : 0 < L) (hp : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, ∀ ε : ℝ, 0 < ε → ε ≤ L → ∀ x ∈ cube d.m L,
      let u := Fin.insertNth (α := fun _ => ℝ) e ε x
      (∃ f, d.Linked e f ∧ c ≤ u f) →
      ‖d.vector e u‖ ≤ (C * ε ^ (exponent d.m + 1)) * ∏ i, x i ^ exponent d.m := by
  obtain ⟨C,hC,hb⟩ := d.vector_bound hc hL
  refine ⟨C/c,by positivity,?_⟩
  intro e ε hε hle x hx u h
  obtain ⟨f,hf,hc'⟩ := h
  have hu : u ∈ cube (d.m+1) L := by
    intro i _
    rcases Fin.eq_self_or_eq_succAbove e i with rfl|⟨j,rfl⟩
    · simpa only [u,Fin.insertNth_apply_same] using (show ε ∈ Set.Ioc (0 : ℝ) L from ⟨hε,hle⟩)
    · simpa only [u,Fin.insertNth_apply_succAbove] using hx j (Set.mem_univ _)
  have hv := congrArg norm (hf u (fun i => (hu i (Set.mem_univ _)).1))
  have he : u e = ε := Fin.insertNth_apply_same _ _ _
  rw [norm_mul,norm_mul,he,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hε.le,
    Real.norm_of_nonneg (hp.trans_le hc').le] at hv
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)).trans (hv.le.trans ?_)
  refine (mul_le_mul_of_nonneg_left (hb f u hu) hε.le).trans_eq ?_
  rw [Fin.prod_univ_succAbove _ e,he,Real.rpow_add_one hε.ne']
  simp only [u,Fin.insertNth_apply_succAbove]
  field_simp

end Diagram
end HTProof.Graph.Defect.Intrinsic
end
