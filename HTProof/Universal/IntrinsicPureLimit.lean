module

public import HTProof.Universal.IntrinsicPureFlow

/-!
# The three types of induced collision

Section 7, U8(d). An unmarked graph has the ordinary bulk limit, a
partly marked graph has the mixed limit, and a wholly marked graph
uses the intrinsic theory on the restricted probe. Normal derivatives
on a wholly intrinsic graph give zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n m h t r s k l : ℕ} {D : Finset (Fin n)}
  {G : Graph n m} {E : Finset (Fin m)} (u : Fin k → Fin m × Fin (h+r))
  (a : Probe n h t r s)

theorem probe_empty {L : ℝ} (hL : 0 < L) :
    probeFlux D G ∅ u a L = Defect.probeFlux D G u a L := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [probeFlux,Defect.probeFlux,rimFlux,rimFlux]
    refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube ?_
    intro y hy
    let τ := Fin.insertNth (α := fun _ => ℝ) e L (L • y)
    have hp : ∀ i, 0 < τ i := insertNth_pos e hL (fun i => mul_pos hL (hy i (Set.mem_univ i)).1)
    have he : flow D G ∅ u a.a e τ = Defect.flow D G u a.a e τ := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      dsimp only
      rw [field_trace (Finset.empty_subset _) _ _ _ hp,Defect.field_trace _ _ _ hp]
      simp only [traceForm,Defect.traceForm,no_intrinsic]
    exact congrArg (fun z => (L : ℂ)^m * ((-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * z)) he

theorem probe_zero (had : E ⊆ G.edgeSet D)
    (hz : ∀ z : Points D h t r s m, (∀ i, 0 < z.2 i) →
      G.lift.zFactor u (ambient D z) = 0 ∨ product D G E h t r s 0 (ambient D z) = 0)
    {L : ℝ} (hL : 0 < L) : probeFlux D G E u a L = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [probeFlux,rimFlux]
    apply Finset.sum_eq_zero
    intro e _
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    let τ := Fin.insertNth (α := fun _ => ℝ) e L (L • y)
    have hp : ∀ i, 0 < τ i := insertNth_pos e hL (fun i => mul_pos hL (hy i (Set.mem_univ i)).1)
    have he : flow D G E u a.a e τ = 0 := by
      apply integral_eq_zero_of_ae
      refine .of_forall fun x => ?_
      dsimp only
      rw [field_trace had _ _ _ hp]
      rcases hz (x,τ) hp with h|h <;> simp [traceForm,h]
    change (L : ℂ)^m * (_ * flow D G E u a.a e τ) = 0
    rw [he,mul_zero,mul_zero]

theorem pure_limit {G : Graph (n+1) (m+1)} {D : Finset (Fin (n+1))}
    (u : Fin k → Fin (m+1) × Fin (h+r)) (w : Fin l → Fin (m+1) × Fin h)
    (a : Probe (n+1) h t r s) (hg : G.Connected) (ht : 0 < h+t)
    (hd : D = Finset.univ)
    (hu : ∀ z : Points D h t r s (m+1), G.lift.zFactor u (ambient D z) =
      G.lift.zFactor w (z.1.1,z.2)) :
    Tendsto (probeFlux D G Finset.univ u a) (𝓝[>] 0) (𝓝 (G.wholeTerm (planeTest a) w)) := by
  have ha := plane_test a
  have h := (G.tendsto_wholeTerm hg ht ha w).add
    ((G.u8b hg ht ha.d w).const_mul ((-1 : ℂ)^((h+t)*(n+1))))
  rw [mul_zero,add_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  have hl : 0 < L := hL
  rw [G.lowerFlux_eq hg ht ha w hl,sub_add_cancel,probeFlux,rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.upperFace_eq_integral _ _ hl]
  apply setIntegral_congr_fun measurableSet_timeCube
  intro y hy
  have hp := insertNth_pos e hl (t' := L • y)
    (fun i => mul_pos hl (hy i (Set.mem_univ i)).1)
  dsimp only
  rw [pure_flow a u w hd hu e _ hp,upperDensity,Complex.real_smul,Complex.ofReal_pow]

theorem probe_limit (hg : G.Connected) (had : E ⊆ G.edgeSet D) (ht : 0 < h+t) (hc : 0 < r+s) :
    Tendsto (probeFlux D G E u a) (𝓝[>] 0) (𝓝 (localValue D G E u a)) := by
  suffices ∃ c, Tendsto (probeFlux D G E u a) (𝓝[>] 0) (𝓝 c) by
    obtain ⟨_,h⟩ := this
    rwa [localValue,h.limUnder_eq]
  by_cases he : E = ∅
  · subst E
    exact ⟨_,(Defect.probe_limit D G u a hg hc).congr' (eventually_nhdsWithin_of_forall
      fun _ hL => (probe_empty u a hL).symm)⟩
  have hd : D.Nonempty := by
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    exact ⟨_,((G.mem_edgeSet _ _).mp (had hi)).1⟩
  by_cases hx : D = Finset.univ
  case neg =>
    exact ⟨_,(local_marked D G E u hg hd (Finset.nonempty_iff_ne_empty.mpr (by simpa using hx)) had hc).2 a⟩
  by_cases hy : E = Finset.univ
  case neg =>
    refine ⟨0,tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (probe_zero u a had (fun z hz => .inr ?_) hL).symm)⟩
    rw [pure D G (on_ambient D z) hz hc _ hx,ite_eq_right hy]
  subst E
  rcases split_word (t := t) (s := s) D G u with hz|⟨b,c,w,v,hv⟩
  · exact ⟨0,tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (probe_zero u a had (fun z _ => .inl (hz z)) hL).symm)⟩
  have hi : G.edgeSet D = Finset.univ := Finset.eq_univ_of_forall fun i => had (Finset.mem_univ i)
  have h0 : c = 0 := by
    by_contra! hc
    have j := (v ⟨0,Nat.pos_of_ne_zero hc⟩).1.isLt
    simp [hi] at j
  subst c
  cases n with
  | zero => exact (hd.elim fun i _ => Fin.elim0 i)
  | succ n =>
    cases m with
    | zero => exact ⟨0,tendsto_const_nhds⟩
    | succ m =>
      refine ⟨_,pure_limit u w a hg ht hx (fun z => ?_)⟩
      rw [hv]
      simp [zFactor]

end HTProof.Graph.Defect.Intrinsic
end
