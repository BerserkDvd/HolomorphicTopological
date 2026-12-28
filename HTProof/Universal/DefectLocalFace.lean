module

public import HTProof.Universal.DefectFormula

/-!
# Locality of the original restricted graph on a mixed Laman face

Section 7, U8(d). Reassemble the slot formula in the actual restricted
exterior algebra, with one set of Schwinger variables for both kernels.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical
variable {n m h t r s k l : ℕ} {D : Finset (Fin n)} {G : Graph n (m+1)}
  {f : Coefficient D h t r s} (hg : G.Connected) (hd : D.Nonempty)
  (hl : Laman D G h t r s) {K : Finset (Fin (m+1))} (hk : K.card = m)
  (hf : Derived D f) (hen : ∀ b, ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (f b))

include hg hd hl hk hf hen in
theorem paired_localizes (ho : Off D G) (I : Finset (PosDir n h t))
    (J : Finset (PosDir Dᶜ.card r s)) (q : Fin k → Fin (m+1) × Fin h)
    (w : Fin l → Fin (m+1) × Fin r) :
    Localizes D (fun b => paired D G ho I J q w (f b) K) := by
  cases n with
  | zero => exact Fin.elim0 hd.choose
  | succ n =>
    simp only [show (fun b => paired D G ho I J q w (f b) K) = _ from
      funext fun b => funext (paired_eq D G ho I J q w (f b) K)]
    apply Localizes.sum
    intro M
    apply Localizes.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (rightDir D (m+1) h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Localizes.zero
    have he := (admissible (left_inj D) (right_inj D) M N (output_left D K) (output_right D K)
      (left_pos D) (right_pos D) (fun _ => rfl) hz).2.2
    have hcard := Finset.card_le_card (time_subset D K M N hz)
    rw [Finset.card_union_of_disjoint he,hk] at hcard
    exact (joint_localizes I J _ _ q w hg (connected D G ho hg hd)
      (balanced hd hl) hcard hf hen).mul _

variable (u : Fin k → Fin (m+1) × Fin (h+r)) (hc : 0 < r+s)
include hg hd hl hk hc

include hf hen in
theorem mixed_localizes (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Localizes D (fun b => mixed D G u (f b) K
      (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hv : Survives D G h t r s
  · let ho := hv.off hc
    obtain ⟨b,c,q,w,he⟩ := split_word (t := t) (s := s) D G ho u
    have hp := paired_localizes hg hd hl hk hf hen ho I J q w
    refine (hp.mul (normalization D h r * shuffleSign (m+1) h t r s *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro a z τ hτ
    rw [mixed,he,restrict_zero D G ho _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest,rightTest]
    simp only [map_mul,mul_assoc]
    ring
  · refine Localizes.zero.congr ?_
    intro a z τ hτ
    have hz : product D G h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hv ⟨_,on_ambient D (z,τ),hτ,0,hn⟩
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

theorem pulled_localizes (M : Finset (PosDir n (h+r) (t+s))) :
    Localizes D (fun b => mixed D G u (restrictCoeff D h t r s M b) K
      (pullForm D (m+1) h t r s (monomial M))) := by
  have he' (b : Probe n h t r s) :
      ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (restrictCoeff D h t r s M b) := by
    obtain ⟨v,hv⟩ := b.test.exists_enveloped
    exact ⟨v,pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv M)⟩
  obtain ⟨x,y,he⟩ := decompose D (m+1) h t r s M
  rw [he]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Localizes.sum fun I => Localizes.sum fun J =>
    (mixed_localizes hg hd hl hk (.coeff M) he' u hc I J).mul (coeff I x * coeff J y)).congr ?_
  intro a z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

theorem component_localizes :
    Localizes D (fun b : Probe n h t r s => componentDensity D G h t r s u b.a K) := by
  refine (Localizes.sum fun M => pulled_localizes hg hd hl hk u hc M).congr ?_
  intro b z τ _
  have hex (x) : b.a x = ∑ I, Form.coeff I b.a x • monomial I :=
    (monomial.sum_repr (b.a x)).symm
  rw [componentDensity,hex]
  simp only [mixed,restrictCoeff,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
    smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end HTProof.Graph.Defect
end
