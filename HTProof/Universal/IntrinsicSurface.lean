module

public import HTProof.Universal.DefectSurface
public import HTProof.Universal.IntrinsicPolynomial
public import HTProof.Universal.IntrinsicShift

/-!
# Integration by parts for the integral over the upper faces

Layer U, for statements U4(b) and U8(d) of `SPEC.md` with a defect (section 7). The graph is
connected and has vertices on the defect and in the bulk, and the codimension of the defect is
positive.

* `probe_vertex`: let `j` be a holomorphic direction in which the vertex `v` can move (`Allowed`).
  The integral `probeFlux` over the upper faces, for the derivative of the test form in this
  coordinate of `v`, is minus the sum over the edges at `v`, with the sign of their direction, of
  the integrals with a further derivative in the shift of the edge.
* `mixed_perm`: the polynomial `mixedPoly` in the momenta does not depend on the order of the
  derivatives in the shifts.
* `slice_integrable`: the densities on the upper faces are absolutely integrable over the other
  Schwinger times, so that the sums can be exchanged with the integrals.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n m h t r s : ℕ}

/-- The flux through the upper face `t_e = L` is absolutely integrable over the other times in
`(0, L]`. -/
theorem slice_integrable (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
    (e : Fin (d.m+1)) : IntegrableOn (slice d.vector L e) (cube d.m L) volume := by
  refine (d.upper_integrable hc hL e).congr ?_
  filter_upwards [ae_restrict_mem (BoxTrace.measurableSet_region _ _)] with τ hτ
  exact (d.vector_eq e (insertNth_pos e hL fun i => (hτ i (Set.mem_univ _)).1)).symm

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)

/-- The polynomial `mixedPoly` does not depend on the order of the derivatives in the shifts. -/
theorem mixed_perm
    {u v : List (Fin m × Fin (h+r))} (hperm : u.Perm v) :
    mixedPoly D G E u.get t hg hd hu had hc = mixedPoly D G E v.get t hg hd hu had hc := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p :=
    G.lift.zFactor_perm (by rwa [List.ofFn_get,List.ofFn_get]) p
  have eq : (fun a : Probe n h t r s => localValue D G E u.get a) =
      fun a => localValue D G E v.get a := by
    simp only [localValue,probeFlux,flow,field,source,kernel,Pi.mul_apply,Form.ofFun,mult_eq D G E _ had,he]
  let R := fun (f : Probe n h t r s → ℂ) (P : Momenta n h r) =>
    P ∈ allowedSpan D h r ∧ (¬ Laman D G E h t r s → P = 0) ∧
    ∀ a, f a = action a P
  have choose_eq {f g : Probe n h t r s → ℂ} (h₁ : ∃ P, R f P) (h₂ : ∃ P, R g P)
      (e : f = g) : h₁.choose = h₂.choose := by subst g; rfl
  exact choose_eq (exists_polynomial D G E u.get hg hd hu had hc)
    (exists_polynomial D G E v.get hg hd hu had hc) eq

variable (q : List (Fin m × Fin (h+r))) (a : Probe n h t r s)
  (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
include hc hg hd hu had hv

/-- **Statement U4(b) for the sum of the upper faces.** For the derivative of the test form in the
coordinate `j` of the vertex `v` it is minus the sum over the edges at `v`, with signs, of the
integrals with a further derivative in the shift of the edge. -/
theorem probe_vertex {L : ℝ} (hL : 0 < L) :
    probeFlux D G E q.get (⟨_,a.test.partialJet id [(v,j)]⟩ : Probe n h t r s) L =
      ∑ e, -(G.lift.incidence e v : ℂ) * probeFlux D G E ((e,j)::q).get a L := by
  cases m with
  | zero => simp [probeFlux,rimFlux]
  | succ m =>
    let d (e) : Diagram h t r s := ⟨n,m,_,D,hd,hu,G,hg,E,had,a.a,a.test,((e,j)::q).get⟩
    have hi := rim_sum (m := m) Finset.univ hL (fun e => -(G.lift.incidence e v : ℂ))
      (fun i => (d i).vector) (fun i => slice_integrable (d i) hc hL)
    unfold probeFlux
    refine Eq.trans (rim_congr hL ?_) hi
    intro e τ ht
    rw [flow_vertex D G E had q a.a hg a.test v j hv e ht,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end HTProof.Graph.Defect.Intrinsic
end
