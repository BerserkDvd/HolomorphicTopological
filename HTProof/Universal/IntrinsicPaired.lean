module

public import HTProof.Universal.IntrinsicBerezin

/-!
# A tangent graph and an anchored normal graph on its bulk edges

Section 7, U8. The positions of the normal graph are indexed by
the unconfined vertices. Only its Schwinger times are shared.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open GraphDir Grassmann
variable {b k l : ℕ} (j : Fin b ↪ Fin m)

def includeTimes : GraphDir n b r s → GraphDir n m r s :=
  fun i => toLex (Sum.map id j (ofLex i))

theorem include_injective : Function.Injective (includeTimes (n := n) (r := r) (s := s) j) :=
  toLex.injective.comp ((Function.injective_id.sumMap j.injective).comp ofLex.injective)

def normalDir (h t r s : ℕ) : GraphDir Dᶜ.card b r s → Dir D m h t r s :=
  rightDir D m h t r s ∘ includeTimes j

theorem normal_injective : Function.Injective (normalDir D j h t r s) :=
  (right_inj D).comp (include_injective j)

variable (B : Graph (Dᶜ.card+1) b) (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
  (f : JointSpace n Dᶜ.card h t r s → ℂ) (K : Finset (Fin m))

def paired (z : Points D h t r s m) : ℂ :=
  f z.1 * G.lift.zFactor q (z.1.1,z.2) * B.zFactor w (z.1.2,z.2 ∘ j) *
    coeff (output D h t r s K)
      (Grassmann.ext (leftDir D m h t r s)
        (posEmbed (monomial I) * G.lift.anchoredForm 0 0 (z.1.1,z.2)) *
      Grassmann.ext (normalDir D j h t r s)
        (posEmbed (monomial J) * B.anchoredForm 0 0 (z.1.2,z.2 ∘ j)))

theorem paired_eq (z : Points D h t r s m) :
    paired D G j B I J q w f K z =
      ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s) (normalDir D j h t r s) M N *
        jointIntegrand G.lift B j I J (Defect.clocks M) (Defect.clocks N) q w f z := by
  rw [paired,expand (j := j) (left_inj D) (normal_injective D j) (output_left D K)
    (fun v i => output_right D K v i) (fun v i k => left_pos D v i (includeTimes j k))
    (right_pos D) (fun _ => rfl)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  simp only [jointIntegrand,scalar,testFunctional,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  ring

variable {m : ℕ} {G : Graph n (m+1)} {j : Fin b ↪ Fin (m+1)}
  {B : Graph (Dᶜ.card+1) b} {f : JointSpace n Dᶜ.card h t r s → ℂ}

theorem paired_converges (hg : G.Connected) (hb : B.Connected) (hp : 0 < b)
    (hr : Rank G.lift B j (h+t) (r+s)) (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
    (q : Fin k → Fin (m+1) × Fin h) (K : Finset (Fin (m+1))) :
    Converges (paired D G j B I J q w f K) := by
  cases b with
  | zero => omega
  | succ b =>
    simp_rw [show paired D G j B I J q w f K = _ from funext (paired_eq D G j B I J q w f K)]
    apply Converges.sum
    intro M
    apply Converges.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D j h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Converges.zero
    have he := (admissible (j := j) (left_inj D) (normal_injective D j) M N (output_left D K)
      (fun v i => output_right D K v i) (fun v i k => left_pos D v i (includeTimes j k))
      (right_pos D) (fun _ => rfl) hz).2.2
    exact (converges j I J _ _ q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos)
      hf hr he).mul _

end HTProof.Graph.Defect.Intrinsic
end
