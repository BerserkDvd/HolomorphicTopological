module

public import HTProof.Universal.IntrinsicExcess
public import HTProof.Universal.IntrinsicGain
public import HTProof.Universal.IntrinsicTest

/-!
# Bounds with a power of the largest time, for graphs with defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `G` be a connected graph
with vertices in the bulk and on the defect, and with defect edges `E`. The integral over the
positions of the coefficient of the times of the edges in `K` is a function of the times with an
integrable bound, from which a power of the square root of the largest time can be split off
(`Sharp`). The exponent is `rate`, that is `τ(Γ) + |Γ_1| - |K|`, or zero if this number is negative.

The estimate is proved step by step: for the product of a monomial in the tangential differentials
and one in the normal differentials (`paired_sharp`, `mixed_sharp`), for the restriction of a
monomial in the differentials of the positions in the bulk (`pulled_sharp`), and for every test form
(`test_sharp`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {n m b k l h t r s : ℕ} (D : Finset (Fin n))
  (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (w : Fin l → Fin b × Fin r)

variable {G : Graph n (m+1)} {j : Fin b ↪ Fin (m+1)}
  {B : Graph (Dᶜ.card+1) b} {f : JointSpace n Dᶜ.card h t r s → ℂ}

/-- The bound for the product of a connected graph `G` along the defect, with all edges, and a
connected graph `B` in the normal directions, with the `b` bulk edges, if their ranks satisfy the
inequality `Rank`. The exponent is that of `rate`, written with the numbers of the vertices and of
the edges. -/
theorem paired_sharp (hg : G.Connected) (hb : B.Connected) (hp : 0 < b)
    (hr : Rank G.lift B j (h+t) (r+s)) (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
    (q : Fin k → Fin (m+1) × Fin h) (K : Finset (Fin (m+1))) :
    Sharp ((((h : ℤ)+t) * (n-1 : ℤ) + ((r : ℤ)+s)*Dᶜ.card -
      ((h : ℤ)+t)*(m+1) - ((r : ℤ)+s)*b + m + (m+1) - K.card).toNat)
      (paired D G j B I J q w f K) := by
  cases b with
  | zero => omega
  | succ b =>
    simp_rw [show paired D G j B I J q w f K = _ from funext (paired_eq D G j B I J q w f K)]
    apply Sharp.sum
    intro M
    apply Sharp.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D j h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Sharp.zero
    obtain ⟨he,hc⟩ := time_card D j K M N hz
    exact (joint_sharp j I J _ _ q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos)
      hf hr he (extra_of_card (D := D) hg hb hr v hc)).mul _

variable {D} {G : Graph n (m+1)}
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
  {f : JointSpace n Dᶜ.card h t r s → ℂ}
  (hg : G.Connected) (hd : D.Nonempty) (hb : 0 < (G.edgeSet D)ᶜ.card) (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hb hf in
/-- The bound for a function `f` of the configuration times a monomial in the tangential and a
monomial in the normal differentials. -/
theorem mixed_sharp (K : Finset (Fin (m+1))) (I : Finset (PosDir n h t))
    (J : Finset (PosDir Dᶜ.card r s)) :
    Sharp (rate D G (G.edgeSet D) h t r s K) (mixed D G q w f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hr : Rank G.lift (G.contract D) (clocks D G) (h+t) (r+s)
  · have hp := paired_sharp D I J w hg (G.connected_contract D hg hd) hb hr v hf q K
    rw [rate,tau_full D G hd]
    refine (hp.mul (normalization D h r * phase D G h t r s (List.finRange (m+1)) *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro z τ hτ
    rw [mixed,restrict_zero D G _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest]
    simp only [map_mul,mul_assoc,normal_test]
    ring
  · refine Sharp.zero.congr ?_
    intro z τ hτ
    have hz : product D G (G.edgeSet D) h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hr (rank D (on_ambient D (z,τ)) hτ hn)
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

variable (hu : Dᶜ.Nonempty)

include hg hd hu in
/-- The bound for a function `f` of the configuration times the restriction of a monomial in the
differentials of the positions in the bulk. -/
theorem pulled_sharp (K : Finset (Fin (m+1))) (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Sharp (rate D G (G.edgeSet D) h t r s K) (mixed D G q w f K (pullForm D (m+1) h t r s (monomial M))) := by
  obtain ⟨x,y,he⟩ := decompose D (m+1) h t r s M
  rw [he]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Sharp.sum fun I => Sharp.sum fun J =>
    (mixed_sharp q w hg hd (bulk_edges D G hg hd hu) v hf K I J).mul
      (coeff I x * coeff J y)).congr ?_
  intro z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

variable {E : Finset (Fin (m+1))} (he : E ⊆ G.edgeSet D) (hc : 0 < r+s)
  (u : Fin k → Fin (m+1) × Fin (h+r))
  {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))} (ha : IsTestData a)

include hg hd hu he hc ha in
/-- **The bound for every test form**, every set `E` of defect edges and every set `K` of edges,
with the power `rate` of the square root of the largest time. -/
theorem test_sharp (K : Finset (Fin (m+1))) :
    Sharp (rate D G E h t r s K) (density D G E h t r s u a K) := by
  by_cases hi : E = G.edgeSet D
  · subst E
    rcases split_word (t := t) (s := s) D G u with hz|⟨b,c,p,y,hpy⟩
    · refine Sharp.zero.congr ?_
      intro z τ _
      rw [density,hz,mul_zero,zero_mul]
    obtain ⟨v,hv⟩ := ha.exists_enveloped
    refine (Sharp.sum fun I => pulled_sharp p y hg hd hu K I v
      (pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv I))).congr ?_
    intro z τ _
    have hex (x) : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
    rw [density,hpy,hex]
    simp only [mixed,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
      smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Sharp.zero.congr ?_
    intro z τ hτ
    have hz : product D G E h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hi (selection D G (on_ambient D (z,τ)) hτ hc 0 he hn)
    rw [density,hz,mul_zero,map_zero,mul_zero]

end HTProof.Graph.Defect.Intrinsic
end
