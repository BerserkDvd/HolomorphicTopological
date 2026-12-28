module

public import HTProof.Universal.IntrinsicFormula

/-!
# Localization of the ordered face coefficient

Section 7, U8(d). The time count required by saturation follows
from the top exterior coefficient. Split the derivative word and
pull the result back to arbitrary joint test forms.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {n m h t r s k l : ℕ} {D : Finset (Fin n)} {G : Graph n (m+1)}
  {f : Coefficient D h t r s} (hg : G.Connected) (hd : D.Nonempty)
  (hl : Laman D G (G.edgeSet D) h t r s) {K : Finset (Fin (m+1))} (hk : K.card = m)
  (hf : Derived D f) (hen : ∀ b, ∃ v, Enveloped (fun z => envelope (pin v) 1 z.1) (f b))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)

include hg hd hl hk hf hen in
theorem paired_localizes (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Localizes D (fun b => paired D G (clocks D G) (G.contract D) I J q w (f b) K) := by
  cases n with
  | zero => exact Fin.elim0 hd.choose
  | succ n =>
    simp only [show (fun b => paired D G (clocks D G) (G.contract D) I J q w (f b) K) = _ from
      funext fun b => funext (paired_eq D G (clocks D G) (G.contract D) I J q w (f b) K)]
    apply Localizes.sum
    intro M
    apply Localizes.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D (clocks D G) h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Localizes.zero
    have hcard := (time_card D (clocks D G) K M N hz).2
    rw [hk] at hcard
    exact (joint_localizes (clocks D G) I J _ _ q w hg (G.connected_contract D hg hd)
      (balanced hd hl) hcard hf hen).mul _

include hg hd hl hk

include hf hen in
theorem mixed_localizes (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Localizes D (fun b => mixed D G q w (f b) K
      (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  have hp := paired_localizes hg hd hl hk hf hen q w I J
  refine (hp.mul (normalization D h r * phase D G h t r s (List.finRange (m+1)) *
    (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
  intro a z τ hτ
  rw [mixed,restrict_zero D G _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
    ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
    mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest]
  simp only [map_mul,mul_assoc,normal_test]
  ring

theorem pulled_localizes (M : Finset (PosDir n (h+r) (t+s))) :
    Localizes D (fun b => mixed D G q w (restrictCoeff D h t r s M b) K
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
    (mixed_localizes hg hd hl hk (.coeff M) he' q w I J).mul (coeff I x * coeff J y)).congr ?_
  intro a z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

omit hl in
theorem component_localizes {E : Finset (Fin (m+1))} (ht : Laman D G E h t r s)
    (u : Fin k → Fin (m+1) × Fin (h+r)) :
    Localizes D (fun b : Probe n h t r s => density D G E h t r s u b.a K) := by
  have he := ht.2.1
  subst E
  rcases split_word (t := t) (s := s) D G u with hz|⟨_,_,p,y,hpy⟩
  · refine Localizes.zero.congr ?_
    intro b z τ _
    rw [density,hz,mul_zero,zero_mul]
  refine (Localizes.sum fun M => pulled_localizes hg hd ht hk p y M).congr ?_
  intro b z τ _
  have hex (x) : b.a x = ∑ I, Form.coeff I b.a x • monomial I :=
    (monomial.sum_repr (b.a x)).symm
  rw [density,hpy,hex]
  simp only [mixed,restrictCoeff,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
    smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end HTProof.Graph.Defect.Intrinsic
end
