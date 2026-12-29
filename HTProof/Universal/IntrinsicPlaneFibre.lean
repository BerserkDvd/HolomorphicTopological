module

public import HTProof.Universal.IntrinsicCutOperator

/-!
# Integrability over the times, also for graphs on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`. The dimension and the codimension of the defect are positive.

If a subgraph is contracted, all remaining vertices can lie on the defect, and the convergence
theorem `test_converges` for graphs with bulk vertices does not apply. In this case the integral
`positionFibre` over the positions is zero, unless all edges are defect edges and the derivatives in
the shifts are tangential. Then it is the integral of the graph in `ℂ^h × ℝ^t`, without a defect,
with the restricted test form (`plane_fibre`).

Together with `test_converges` this shows for every connected graph with an edge and a vertex on the
defect that the integral over the positions is absolutely integrable over the Schwinger times in
`(0, L]` (`positionFibre_integrable`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Grassmann
variable {n m h t r s k l : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {E : Finset (Fin m)} (u : Fin k → Fin m × Fin (h+r)) (a : Probe n h t r s)

/-- If all vertices and edges are on the defect and the factors of the derivatives are those of a
word `w` of tangential derivatives, then the integral over the positions is that of the graph in
`ℂ^h × ℝ^t` with the test form restricted to the defect. -/
theorem plane_fibre (w : Fin l → Fin m × Fin h) (hd : D = Finset.univ)
    (hu : ∀ z : Points D h t r s m, G.lift.zFactor u (ambient D z) =
      G.lift.zFactor w (z.1.1,z.2)) (τ : Times m) (hp : ∀ i, 0 < τ i) :
    positionFibre D G Finset.univ u a.a τ = coeff Finset.univ (G.wD (planeTest a) w τ) := by
  have hc : Dᶜ.card = 0 := by simp [hd]
  rw [positionFibre,wD_eq_wA,coeff_wA_eq_integral,← plane_integral (r := r) (s := s) hd]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hz := hu (x,τ)
  have he := tangent_product D G (q := ambient D (x,τ)) hp (0 : Fin m → Fin (h+r) → ℂ)
  rw [tangent_ambient] at he
  simp only [positionKernel,full_coeff,normalization,hc,mul_zero,add_zero]
  rw [show G.lift.zFactor u (merge D h t r s x,τ) = G.lift.zFactor w (x.1,τ) from hz,
    show product D G Finset.univ h t r s 0 (merge D h t r s x,τ) = _ from he,
    restrict_pull hd,ambient_plane hd,tangentTest,AlgHom.comp_apply,Grassmann.ext,← left_eq,
    ← map_mul,left_top hd]
  simp only [planeTest,anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap]
  rw [mul_assoc,mul_left_comm]
  rfl

/-- **The integral over the positions is absolutely integrable over the times in `(0, L]`**, for
every connected graph with an edge and a vertex on the defect. All vertices may be on the defect. -/
theorem positionFibre_integrable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (hm : 0 < m) (hg : G.Connected) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D)
    (hp₀ : 0 < h+t) (hc : 0 < r+s) (ha : IsTestData a) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (positionFibre D G E u a) (cube m L) := by
  cases m with
  | zero => omega
  | succ m =>
    by_cases hu : Dᶜ.Nonempty
    · have h := (test_converges hg hd hu had hc u ha Finset.univ).absolute hL
      unfold density at h
      rw [output_top] at h
      exact h
    have hx : D = Finset.univ := by simpa [Finset.nonempty_iff_ne_empty] using hu
    have zero (hz : ∀ z : Points D h t r s (m+1), (∀ i, 0 < z.2 i) →
        G.lift.zFactor u (ambient D z) = 0 ∨ product D G E h t r s 0 (ambient D z) = 0) :
        IntegrableOn (positionFibre D G E u a) (cube (m+1) L) := by
      refine (integrableOn_zero (μ := volume) (s := cube (m+1) L)).congr_fun ?_
        (BoxTrace.measurableSet_region _ _)
      intro τ hτ
      symm
      apply integral_eq_zero_of_ae
      refine .of_forall fun x => ?_
      rcases hz (x,τ) (fun i => (hτ i (Set.mem_univ _)).1) with h|h <;>
        simp [positionKernel,ambient] at h ⊢ <;> simp [h]
    by_cases he : E = Finset.univ
    case neg =>
      refine zero (fun z hp => .inr ?_)
      rw [pure D G (on_ambient D z) hp hc _ hx,ite_eq_right he]
    subst E
    rcases split_word (t := t) (s := s) D G u with hz|⟨b,c,w,v,hv⟩
    · exact zero (fun z _ => .inl (hz z))
    have hi : G.edgeSet D = Finset.univ := Finset.eq_univ_of_forall fun i => had (Finset.mem_univ i)
    have h0 : c = 0 := by
      by_contra! hc
      have j := (v ⟨0,Nat.pos_of_ne_zero hc⟩).1.isLt
      simp [hi] at j
    subst c
    let B : Probe n h t r s := ⟨a,ha⟩
    refine (G.integrableOn_wD hg hp₀ (plane_test B) w hL).congr_fun ?_
      (BoxTrace.measurableSet_region _ _)
    intro τ hτ
    exact (plane_fibre (G := G) u B w hx (fun z => by rw [hv]; simp [zFactor]) τ
      (fun i => (hτ i (Set.mem_univ _)).1)).symm

end HTProof.Graph.Defect.Intrinsic
end
