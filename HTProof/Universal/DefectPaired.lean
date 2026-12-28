module

public import HTProof.Universal.DefectSharp
public import HTProof.Universal.DefectInclusion

/-!
# The common top coefficient on a joint test

Section 7, U8(a,b). The two propagator products and test monomials
are multiplied in one exterior algebra before integrating any position.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical

variable {n p m h t r s k l a : ℕ}
  (D : Finset (Fin n)) (G : Graph n (m+1)) (ho : Off D G)
  (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)
  (f : JointSpace n Dᶜ.card h t r s → ℂ)

abbrev Points (h t r s m : ℕ) := JointSpace n Dᶜ.card h t r s × Times m

def output (h t r s : ℕ) (K : Finset (Fin m)) : Finset (Dir D m h t r s) :=
  Finset.univ.filter fun j => ∀ e, j.val = GraphDir.time e → e ∈ K

theorem output_top : output D h t r s (Finset.univ : Finset (Fin m)) = Finset.univ := by
  ext
  simp [output]

theorem output_left (K : Finset (Fin m)) (v i) :
    leftDir D m h t r s (GraphDir.pos v i) ∈ output D h t r s K :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e he => (GraphDir.pos_ne_time _ _ e he).elim⟩

theorem output_right (K : Finset (Fin m)) (v i) :
    rightDir D m h t r s (GraphDir.pos v i) ∈ output D h t r s K :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e he => (GraphDir.pos_ne_time _ _ e he).elim⟩

variable (K : Finset (Fin (m+1)))

def paired (z : Points D h t r s (m+1)) : ℂ :=
  f z.1 * G.lift.zFactor q (z.1.1,z.2) * (pinned D G ho).zFactor w (z.1.2,z.2) *
    coeff (output D h t r s K)
      (Grassmann.ext (leftDir D (m+1) h t r s)
        (posEmbed (monomial I) * G.lift.anchoredForm 0 0 (z.1.1,z.2)) *
      Grassmann.ext (rightDir D (m+1) h t r s)
        (posEmbed (monomial J) * (pinned D G ho).anchoredForm 0 0 (z.1.2,z.2)))

theorem paired_eq (z : Points D h t r s (m+1)) :
    paired D G ho I J q w f K z =
      ∑ M, ∑ N, factor (output D h t r s K) (leftDir D (m+1) h t r s) (rightDir D (m+1) h t r s) M N *
        jointIntegrand G.lift (pinned D G ho) I J (clocks M) (clocks N) q w f z := by
  rw [paired,expand (left_inj D) (right_inj D) (output_left D K) (output_right D K)
    (left_pos D) (right_pos D) (fun _ => rfl)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  simp only [jointIntegrand,scalar,testFunctional,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  ring

theorem time_subset (M : Finset (GraphDir n (m+1) h t))
    (N : Finset (GraphDir Dᶜ.card (m+1) r s))
    (hn : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
      (rightDir D (m+1) h t r s) M N ≠ 0) : clocks M ∪ clocks N ⊆ K := by
  intro e he
  let j := leftDir D (m+1) h t r s (GraphDir.time e)
  have hm := multiplicity (left_inj D) (right_inj D) M N hn j
  have hj : j ∈ output D h t r s K := by
    by_contra hno
    simp only [hno,↓reduceIte] at hm
    let _ : DecidableEq (Dir D (m+1) h t r s) := LinearOrder.toDecidableEq
    rcases Finset.mem_union.mp he with hx|hx
    · have hi : j ∈ M.image (leftDir D (m+1) h t r s) :=
        Finset.mem_image_of_mem _ ((clock_mem M e).mp hx)
      simp only [hi,↓reduceIte] at hm
      split at hm <;> norm_num at hm
    · have hi : j ∈ N.image (rightDir D (m+1) h t r s) :=
        Finset.mem_image_of_mem _ ((clock_mem N e).mp hx)
      simp only [hi,↓reduceIte] at hm
      split at hm <;> norm_num at hm
  exact (Finset.mem_filter.mp hj).2 e rfl

variable {f} (hg : G.Connected) (hd : D.Nonempty)
  (hr : Rank G.lift (pinned D G ho) (h+t) (r+s))
  (v : Fin n) (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hr hf in
theorem paired_sharp : Sharp (rate D G h t r s K) (paired D G ho I J q w f K) := by
  simp only [show paired D G ho I J q w f K = _ from funext (paired_eq D G ho I J q w f K)]
  apply Sharp.sum
  intro M
  apply Sharp.sum
  intro N
  by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s) (rightDir D (m+1) h t r s) M N = 0
  · simp only [factor,hz,zero_mul]
    exact Sharp.zero
  have he := (admissible (left_inj D) (right_inj D) M N (output_left D K) (output_right D K)
    (left_pos D) (right_pos D)
    (fun _ => rfl) hz).2.2
  have hx := hg.lift_append_pin v
  have hy := connected D G ho hg hd
  have hcard := Finset.card_le_card (time_subset D K M N hz)
  rw [Finset.card_union_of_disjoint he] at hcard
  exact (joint_sharp I J q w (pin v) hx hy (fun _ => one_pos) hf hr he
    (extra_of_card ho hg hd hr v hcard)).mul _

include hg hd hr hf in
theorem paired_converges : Converges (paired D G ho I J q w f K) :=
  (paired_sharp D G ho I J q w K hg hd hr v hf).toConverges

end HTProof.Graph.Defect
end
