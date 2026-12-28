module

public import HTProof.Universal.IntrinsicShift
public import HTProof.Universal.IntrinsicPolynomial

/-! # U4(b) and U8(d). Mixed shifts on the radial flux and local polynomial. -/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n m h t r s : ℕ}

theorem slice_integrable (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
    (e : Fin (d.m+1)) : IntegrableOn (slice d.vector L e) (cube d.m L) volume := by
  refine (d.upper_integrable hc hL e).congr ?_
  filter_upwards [ae_restrict_mem (BoxTrace.measurableSet_region _ _)] with τ hτ
  exact (d.vector_eq e (insertNth_pos e hL fun i => (hτ i (Set.mem_univ _)).1)).symm

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)

theorem mixed_perm
    {u v : List (Fin m × Fin (h+r))} (hperm : u.Perm v) :
    mixedPoly D G E u.get t hg hd hu had hc = mixedPoly D G E v.get t hg hd hu had hc := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p := by
    let Y := fun i : Fin m × Fin (h+r) => -yCoord i.2 (G.lift.anchoredEdgeMap i.1 p)
    have hs (w : List (Fin m × Fin (h+r))) : (w.map Y).prod = ∏ j, Y (w.get j) := by
      rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    exact (hs u).symm.trans (((hperm.map Y).prod_eq).trans (hs v))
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
