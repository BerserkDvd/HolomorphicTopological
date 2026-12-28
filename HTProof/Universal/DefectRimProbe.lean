module

public import HTProof.Universal.DefectRimOrbit
public import HTProof.Universal.DefectCornerCancel

/-!
# Radial limit on a face with a second marking

Section 7, U7. First fix every exterior time. The inner radial integral
converges to the same local differential operator as in the one-mark calculation.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (ω : Fin (d.m+1))
  (C : Finset (Fin d.n))

def vector (e : Fin (d.m+1)) (u : Times (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Second.flow ω d.D d.G d.q d.a e u

def fixed (S : Finset (Fin (d.m+1))) (τ : ↥(Sᶜ) → ℝ) (a : ℝ) : ℂ :=
  ∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
    (a : ℂ) ^ (S.card-1) * vector d ω e.val (collisionTimes e a τ u)

theorem fixed_of_flow (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    (b : Probe C.card h t r s)
    (hb : ∀ ν : Times (d.m+1), (∀ e, 0 < ν e) →
      (∀ j : ↥(d.G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (d.G.edgeSet C).card,
      Second.flow ω d.D d.G d.q d.a (d.G.innerEdge C i) ν =
        normalization d.D h r / normalization (innerMarks d.D C) h r *
        flow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b.a i
          (fun l => ν (d.G.innerEdge C l))) :
    ∀ a : ℝ, 0 < a →
      fixed d ω (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  intro a ha
  let σ := (d.G.innerEdge C).toEquiv
  rw [probeFlux,rimFlux_mul,← mul_assoc,Diagram.relativeFactor,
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
      fixed d ω (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  obtain ⟨b,hb⟩ := compact_flow ω d.D d.G d.q C d.a d.connected d.test ht hn τ hτ
  exact ⟨b,fixed_of_flow d ω C τ hτ b hb⟩

def insertion (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) := fun τ =>
  if H : tau d.D d.G C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i then
    d.relativeFactor C * localValue (innerMarks d.D C) (d.G.induced C)
      (d.G.innerWord C d.q).get (fixed_probe d ω C H.1 H.2.1 τ H.2.2).choose
  else 0

variable (hc : 0 < r+s)
include hc

theorem insertion_limit (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    Tendsto (fixed d ω (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (insertion d ω C τ)) := by
  have hh := fixed_probe d ω C ht hn τ hτ
  rw [insertion,dite_eq_left ⟨ht,hn,hτ⟩]
  exact ((probe_limit _ _ _ hh.choose hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh.choose_spec a ha).symm)


end HTProof.Graph.Defect.Rim
end
