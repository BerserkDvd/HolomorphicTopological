module

public import HTProof.Universal.GraphTestFaceLimit
public import HTProof.Universal.HeatDecay

/-!
# Bounds for the integrands on the upper faces

Layer U, for statement U8(c) of `SPEC.md`, section 3. Let the test form decay along auxiliary edges
(`Graph.Decay`). For a connected graph all test data have this property (`Graph.Connected.decay`).
On the face `t_e = L` of the box of times the integrand is integrable over the other times in
`(0, L]` (`Graph.Decay.rectFace_upper_integrable`). It is bounded by a multiple of the function
`Graph.heatMajorant` of these times (`Graph.Decay.upper_bound`), which does not depend on the lower
cutoff.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann GraphDir MeasureTheory
open scoped Classical

namespace Graph

variable {n m H T : ℕ} (G : Graph n m)

/-- For a connected graph test data decay along auxiliary edges, because the position of one vertex
is in a compact set. -/
theorem Connected.decay {G : Graph n m} (hg : G.Connected) {a : TestForm n H T}
    (ha : IsTestData a) : G.Decay a := by
  obtain ⟨v, hv⟩ := ha.exists_enveloped
  exact ⟨_, pin v, fun _ => 1, hg.lift_append_pin v, fun _ => one_pos, hv⟩

end Graph

end HTProof

namespace HTProof

open MeasureTheory Filter Topology Set Grassmann
open scoped Classical

set_option maxHeartbeats 1000000

namespace Graph

open BoxTrace

variable {n m H T k : ℕ} (a : TestForm n H T)
variable {a} (D : Graph n (m+1)) (p : Fin k → Fin (m+1) × Fin H)

/-- The coefficient on the face `t_e = L` is integrable over the other times in `(0, L]`. -/
theorem Decay.rectFace_upper_integrable (ha : D.Decay a) (hd : 0 < H+T)
    (e : Fin (m+1)) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : Fin m → ℝ => coeff Finset.univ
      (θ e * D.wD a p (Fin.insertNth (α := fun _ => ℝ) e L t))) (cube _ L) := by
  cases m with
  | zero => exact Integrable.of_finite
  | succ m =>
    by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ D.tau H T S
    · obtain ⟨r,A,τ,hA,hτ,ha⟩ := ha
      have h := (D.lift.integrableOn_face_wA A hA hτ ha (D.tau_lift_nonneg hd hs) p hL e).const_mul
        ((-1 : ℂ)^e.val)
      have he (t : Fin (m+1) → ℝ) :
          coeff Finset.univ (θ e * D.wD a p (Fin.insertNth (α := fun _ => ℝ) e L t)) =
            (-1 : ℂ)^e.val * coeff (Finset.univ.erase e)
              (D.lift.wA a p (Fin.insertNth (α := fun _ => ℝ) e L t)) := by
        rw [coeff_univ_θ_mul_eq,D.wD_eq_wA]
      simpa only [he,cube,region,Pi.zero_apply,IntegrableOn] using h
    · push Not at hs
      obtain ⟨S,hS,hn⟩ := hs
      refine (integrableOn_zero : IntegrableOn (fun _ : Fin (m+1) → ℝ => (0 : ℂ)) (cube _ L)).congr_fun
        (fun t ht => ?_) (measurableSet_region _ _)
      rw [D.wD_eq_zero hd S hS hn a p (insertNth_pos e hL fun j => (ht j trivial).1),mul_zero,map_zero]

end Graph

end HTProof

namespace HTProof.Graph

open MeasureTheory Filter Topology Grassmann BoxTrace SmoothFamily
open scoped Classical

set_option maxHeartbeats 1000000

variable {n m H T k : ℕ} (G : Graph n (m+1)) {A : TestForm n H T} (p : Fin k → Fin (m+1) × Fin H)
  (e : Fin (m+1)) {L : ℝ}

/-- The coefficient of the integrand on the face `t_e = L`, as a function of the other times `t`. It
is the coefficient of all differentials of times, after multiplication by that of `t_e` from the
left. -/
def upperCoefficient (A : TestForm n H T) (t : Fin m → ℝ) :=
  coeff Finset.univ (θ e * G.wD A p (Fin.insertNth (α := fun _ => ℝ) e L t))

variable (ha : G.Decay A) (hd : 0 < H+T) (hL : 0 < L)
include ha hd hL

/-- **The coefficient on the face `t_e = L` is bounded** by a multiple of the function
`Graph.heatMajorant` of the other times. -/
theorem Decay.upper_bound :
    ∃ C : ℝ, ∀ t ∈ cube _ L, ‖G.upperCoefficient p e (L := L) A t‖ ≤ C * heatMajorant t := by
  cases m with
  | zero =>
    refine ⟨‖G.upperCoefficient p e (L := L) A 0‖,fun t _ => ?_⟩
    rw [Subsingleton.elim t 0]
    simp [heatMajorant]
  | succ m =>
    by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
    · obtain ⟨r,D,τ,hD,hτ,hA⟩ := ha
      obtain ⟨C,_,hC⟩ := G.lift.norm_face_wA_le D hD hτ hA (G.tau_lift_nonneg hd hs) p hL
      refine ⟨C,fun t ht => ?_⟩
      rw [upperCoefficient,coeff_univ_θ_mul_eq,G.wD_eq_wA,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      simpa only [heatMajorant,Nat.cast_add,Nat.cast_one] using hC e t ht
    · push Not at hs
      obtain ⟨S,hS,hn⟩ := hs
      refine ⟨0,fun t ht => ?_⟩
      rw [upperCoefficient,G.wD_eq_zero hd S hS hn A p
        (insertNth_pos e hL fun i => (ht i trivial).1),mul_zero,map_zero,norm_zero,zero_mul]

end HTProof.Graph

end
