module

public import HTProof.Universal.DefectRadial

/-!
# Exact reduction of a proper collision to a smaller graph

Section 7, U8(d). Integrate out all spectator positions at fixed exterior
times. The marked vertex set, graph, derivative word and clocks in the
remaining integral are precisely the induced ones. This is an equality
at positive cutoff and so requires no interchange of singular limits.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {h t r s : ℕ}

theorem rimFlux_mul {k : ℕ} (F : Fin k → Times k → ℂ) (c : ℂ) (a : ℝ) :
    rimFlux (fun i u => c * F i u) a = c * rimFlux F a := by
  cases k with
  | zero => simp [rimFlux]
  | succ k =>
    rw [rimFlux,rimFlux,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_timeCube fun u _ => mul_left_comm _ _ _

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

theorem scalar_upper (b : Grassmann (PosDir d.n (h+r) (t+s)))
    (f : JointSpace d.n d.Dᶜ.card h t r s → ℂ)
    (hf : ∀ z, d.a (merge d.D h t r s z) = f z • b) {a : ℝ} (ha : 0 < a) :
    ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
      rimFlux (scalarFlow d.D d.G d.q b f) a = ∑ e, d.upper e a := by
  rw [← d.radial_upper ha,← rimFlux_mul,rimFlux,rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  apply setIntegral_congr_fun measurableSet_timeCube
  intro u hu
  have hv : Fin.insertNth (α := fun _ => ℝ) e a (a • u) ∈ posTimes (d.m+1) :=
    insertNth_pos e ha fun i => mul_pos ha (hu i (Set.mem_univ _)).1
  dsimp only
  congr 1
  rw [vector,flow,scalarFlow,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace (D := d.D) d.q d.a (z,Fin.insertNth (α := fun _ => ℝ) e a (a • u)) hv]
  simp only [ambient,hf,map_smul,smul_eq_mul]
  ring

theorem scalar_collision (hc : 0 < r+s) (b : Grassmann (PosDir d.n (h+r) (t+s)))
    (f : JointSpace d.n d.Dᶜ.card h t r s → ℂ)
    (hf : ∀ z, d.a (merge d.D h t r s z) = f z • b) :
    Tendsto (fun a => ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
      rimFlux (scalarFlow d.D d.G d.q b f) a) (𝓝[>] 0) (𝓝 d.collision) := by
  refine (d.radial_limit hc).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  exact (d.radial_upper ha).trans (d.scalar_upper b f hf ha).symm

def subgraphFlux (b : Grassmann (PosDir C.card (h+r) (t+s)))
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (a : ℝ) :=
  ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
    rimFlux (scalarFlow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b
      (smear d.D d.G C d.q d.a y τ)) a

theorem fixed_subgraph (ht : tau d.D d.G C h t r s = 0) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s)),
    ∀ (τ : ↥(d.G.edgeSet C)ᶜ → ℝ), (∀ i, 0 < τ i) → ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.subgraphFlux C b y τ a := by
  obtain ⟨b,y,hy⟩ := smear_flow d.D d.G C d.q d.a d.connected d.test ht
  refine ⟨b,y,fun τ hτ a ha => ?_⟩
  let σ := (d.G.innerEdge C).toEquiv
  rw [subgraphFlux,← radial_rename σ _ τ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (BoxTrace.measurableSet_region _ _)
  intro u hu
  have hp := times_positive e ha hτ hu
  have he (i : ↥(d.G.edgeSet C)ᶜ) : collisionTimes e a τ u i = τ i := by
    rw [collisionTimes,dite_eq_right (Finset.mem_compl.mp i.prop)]
  have h := hy τ _ hp he (σ.symm e)
  have hh : d.G.innerEdge C (σ.symm e) = e := σ.apply_symm_apply _
  rw [hh] at h
  dsimp only
  rw [vector,h,← mul_assoc ((-1 : ℂ)^d.positionDegree),mul_left_comm]
  rfl

theorem subgraph_limit (hc : 0 < r+s) (ha : d.Cluster C) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s)),
    ∀ {L c : ℝ}, 0 < c → c < L →
      Tendsto (fun a => ∫ τ in BoxTrace.window (d.G.edgeSet C) c L, d.subgraphFlux C b y τ a)
        (𝓝[>] 0) (𝓝 (d.traceAt (d.G.edgeSet C) L c)) := by
  obtain ⟨b,y,h⟩ := d.fixed_subgraph C ha.tight
  refine ⟨b,y,?_⟩
  intro L c hp hl
  refine (d.separated_trace hc hp hl (d.G.edgeSet_proper d.connected ha.proper)).1.congr'
    (eventually_nhdsWithin_of_forall fun a h₀ => ?_)
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ =>
    h τ (fun i => hp.trans (hτ i (Set.mem_univ _)).1) _ h₀

end Diagram
end HTProof.Graph.Defect
end
