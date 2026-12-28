module

public import HTProof.Universal.IntrinsicBinary
public import HTProof.Universal.IntrinsicConcentration

/-!
# Positive-scale reduction of the two-colour anomaly

Section 7, U8(d). At any scale the critical sector is exactly local.
The bulk-edge sector of the remainder is a sum over proper cuts.
The other terms have intrinsic propagators and strictly positive excess.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}

def Residual : Prop := d.Survives ∧ 0 < d.excess ∧ d.E.Nonempty

def cuts (hc : 0 < r+s) (L : ℝ) :=
  if d.E = ∅ then allCuts d.D d.G h t r s hc d.q d.a L else 0

theorem reduction (hc : 0 < r+s) (hL : 0 < L) :
    d.anomaly L = d.collision + d.cuts hc L +
      if d.Residual then d.anomaly L else 0 := by
  by_cases he : d.E = ∅
  · rw [cuts,ite_eq_left he,ite_eq_right (fun h => h.2.2.ne_empty he : ¬d.Residual),add_zero]
    exact d.cuts_empty hc he hL
  rw [cuts,ite_eq_right he,add_zero]
  by_cases hv : d.Survives
  · rcases (d.excess_nonneg hv).eq_or_lt with hz|hz
    · have h₁ : d.E = d.G.edgeSet d.D := by
        obtain ⟨_,hq,hp,z,hn⟩ := hv
        exact Intrinsic.selection d.D d.G hq hp hc z d.allowed hn
      have ht : d.Tight := ⟨hz.symm,h₁,d.sparse_of_survives hv⟩
      rw [ite_eq_right (fun h => h.2.1.ne hz : ¬d.Residual),add_zero,d.anomaly_tight hc ht hL]
    · have hr : d.Residual := ⟨hv,hz,Finset.nonempty_iff_ne_empty.mpr he⟩
      rw [ite_eq_left hr,d.collision_zero hc (fun ht => hz.ne ht.1.symm),zero_add]
  · rw [ite_eq_right (fun h => hv h.1 : ¬d.Residual),add_zero,d.anomaly_zero hv hL]
    have he : Tendsto d.anomaly (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hp =>
        (d.anomaly_zero hv hp).symm)
    exact tendsto_nhds_unique he (d.collapse hc)

end Diagram

namespace Series
variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  (hc : 0 < r+s) {L : ℝ}

def cuts (L : ℝ) := eval (fun d => d.cuts hc L) x

def residual (L : ℝ) :=
  ∑ d ∈ x.support.filter (fun d => d.Residual), d.anomaly L • x d

include hc in
theorem critical_eq (hL : 0 < L) : x.critical L = x.collision := by
  rw [x.collision_eq hc,Finset.sum_filter]
  change (∑ d ∈ x.support, (if d.Tight then d.anomaly L else 0) • x d) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · next ht => rw [d.anomaly_tight hc ht hL]
  · rw [zero_smul]

theorem reduction (hL : 0 < L) :
    x.anomaly L = x.collision + x.cuts hc L + x.residual L := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,cuts,residual,he,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [d.reduction hc hL,add_smul,add_smul]
  split <;> simp

end Series
end HTProof.Graph.Defect.Intrinsic
end
