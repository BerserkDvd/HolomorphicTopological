module

public import HTProof.Universal.DefectOrbitFlow

/-!
# Local insertion on a marked cluster at fixed exterior clocks

Section 7, U8(d). For a tight cluster the entire small radial family
equals the radial family of its induced graph on one genuine probe.
For a connected inner graph touching the defect, its limit is therefore
the same local collision operator as at the total diagonal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r))

def probeFlux (a : Probe n h t r s) :=
  rimFlux (fun i ν => (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * flow D G u a.a i ν)

def localValue (a : Probe n h t r s) :=
  limUnder (𝓝[>] (0 : ℝ)) (probeFlux D G u a)

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

theorem localValue_eq (hc : 0 < r+s) (a : Probe d.n h t r s) :
    localValue d.D d.G d.q a = (d.retest a).collision :=
  ((d.retest a).radial_limit hc).limUnder_eq

def relativeFactor :=
  ((-1 : ℂ)^d.positionDegree * (normalization d.D h r / normalization (innerMarks d.D C) h r)) *
    (-1 : ℂ)^((h+t)*C.card + (r+s)*(innerMarks d.D C)ᶜ.card)

theorem fixed_of_flow (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    (b : Probe C.card h t r s)
    (hb : ∀ ν : Times (d.m+1), (∀ e, 0 < ν e) →
      (∀ j : ↥(d.G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (d.G.edgeSet C).card,
      flow d.D d.G d.q d.a (d.G.innerEdge C i) ν =
        normalization d.D h r / normalization (innerMarks d.D C) h r *
        flow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b.a i
          (fun l => ν (d.G.innerEdge C l))) :
    ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  intro a ha
  let σ := (d.G.innerEdge C).toEquiv
  rw [probeFlux,rimFlux_mul,← mul_assoc,relativeFactor,
    mul_assoc _ ((-1 : ℂ)^_) ((-1 : ℂ)^_)]
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one,← radial_rename σ _ τ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (BoxTrace.measurableSet_region _ _)
  intro u hu
  have hp := times_positive e ha hτ hu
  have he (i : ↥(d.G.edgeSet C)ᶜ) : collisionTimes e a τ u i = τ i := by
    rw [collisionTimes,dite_eq_right (Finset.mem_compl.mp i.prop)]
  have h := hb _ hp he (σ.symm e)
  have hh : d.G.innerEdge C (σ.symm e) = e := σ.apply_symm_apply _
  rw [hh] at h
  dsimp only
  rw [vector,h,← mul_assoc ((-1 : ℂ)^d.positionDegree),mul_left_comm]
  rfl

theorem fixed_probe (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ b : Probe C.card h t r s, ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  obtain ⟨b,hb⟩ := compact_flow d.D d.G d.q C d.a d.connected d.test ht hn τ hτ
  exact ⟨b,d.fixed_of_flow C τ hτ b hb⟩

end Diagram

theorem local_marked (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) :
    localValue D G u (h := h) (t := t) (r := r) (s := s) ∈ jetSpan D h t r s ∧
      ∀ b : Probe n h t r s, Tendsto (probeFlux D G u b) (𝓝[>] 0) (𝓝 (localValue D G u b)) := by
  cases m with
  | zero =>
    have he : localValue D G u (h := h) (t := t) (r := r) (s := s) = 0 := by
      funext a
      exact (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq
    rw [he]
    exact ⟨Submodule.zero_mem _,fun _ => tendsto_const_nhds⟩
  | succ m =>
    let i := hd.choose
    have hz := scalar_test (H := h+r) (T := t+s) _ (Enveloped.zero (g := 1)) i isCompact_empty
      (fun _ _ => rfl) 0
    let d : Diagram h t r s := ⟨n,m,k,D,hd,G,hg,_,hz,u⟩
    have he : localValue D G u (h := h) (t := t) (r := r) (s := s) =
        fun a => (d.retest a).collision := funext (d.localValue_eq hc)
    rw [he]
    exact ⟨d.collision_local hc,fun b => (d.retest b).radial_limit hc⟩

namespace Diagram
variable (d : Diagram h t r s) {C : Finset (Fin d.n)}

theorem marked_insertion (hc : 0 < r+s) (ha : d.Cluster C) (hm : (C ∩ d.D).Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    let M := innerMarks d.D C
    let F := localValue M (d.G.induced C) (d.G.innerWord C d.q).get
      (h := h) (t := t) (r := r) (s := s)
    F ∈ jetSpan M h t r s ∧ ∃ b : Probe C.card h t r s,
      Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.relativeFactor C * F b)) := by
  obtain ⟨b,hb⟩ := d.fixed_probe C ha.tight (hm.mono Finset.inter_subset_left) τ hτ
  obtain ⟨hl,ht⟩ := local_marked _ _ (d.G.innerWord C d.q).get (h := h) (t := t)
    (r := r) (s := s) (d.cluster_inner ha).1 (innerMarks_nonempty.mpr hm) hc
  exact ⟨hl,b,((ht b).const_mul _).congr' (eventually_nhdsWithin_of_forall
    fun a ha => (hb a ha).symm)⟩

end Diagram
end HTProof.Graph.Defect
end
