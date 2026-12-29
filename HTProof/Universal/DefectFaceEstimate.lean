module

public import HTProof.Universal.DefectMarked
public import HTProof.Universal.DefectTest

/-!
# Improved bounds on the faces for a graph with a test form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bounds of `DefectGap.lean`
are transferred to the integrand of a graph with vertices on the defect, for the coefficients
without the differential `dt_e` of one edge (`component_weighted`). `Weighted` is the bound for all
times in `(0, L]` which are in the order `σ`. The condition `FaceGap` says that the inequality for
the ranks of the edges in this order is strict where it is needed.

The proof goes from the product of the forms of the two graphs along and normal to the defect
(`paired_weighted`) to the product of the propagators restricted to the defect (`mixed_weighted`),
and then to a function of the positions times a monomial in the differentials of the positions in
the bulk (`pulled_weighted`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical

variable {n m h t r s k l : ℕ} {tail : Bool} {e j : Fin (m+1)} {σ : Equiv.Perm (Fin (m+1))}

/-- The condition `Gap` for the edge `e` and the two graphs along and normal to the defect, with the
edges in the order `σ`. The place `j` refers to this order. If an edge joins two vertices on the
defect, nothing is demanded, since then the integrand is zero. -/
def FaceGap (tail : Bool) (D : Finset (Fin n)) (G : Graph n (m+1)) (h t r s : ℕ)
    (e : Fin (m+1)) (σ : Equiv.Perm (Fin (m+1))) (j : Fin (m+1)) : Prop :=
  ∀ ho : Off D G, Gap tail (G.lift.permEdges σ) ((pinned D G ho).permEdges σ)
    (h+t) (r+s) (σ.symm e) j

section
variable
  (D : Finset (Fin n)) (G : Graph n (m+1)) (ho : Off D G)
  (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)
  {f : JointSpace n Dᶜ.card h t r s → ℂ}

variable (K : Finset (Fin (m+1))) (he : e ∉ K) (hx : FaceGap tail D G h t r s e σ j)
variable (hg : G.Connected) (hd : D.Nonempty)
  (hr : Rank G.lift (pinned D G ho) (h+t) (r+s))
  (v : Fin n) (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hr hf he hx in
/-- The bound for the coefficients without `dt_e` of the product of the forms of the two graphs. -/
theorem paired_weighted : Weighted tail e σ j (paired D G ho I J q w f K) := by
  simp only [show paired D G ho I J q w f K = _ from funext (paired_eq D G ho I J q w f K)]
  apply Weighted.sum
  intro M
  apply Weighted.sum
  intro N
  by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s) (rightDir D (m+1) h t r s) M N = 0
  · simp only [factor,hz,zero_mul]
    exact Weighted.zero
  have he' := (admissible (left_inj D) (right_inj D) M N (output_left D K) (output_right D K)
    (left_pos D) (right_pos D)
    (fun _ => rfl) hz).2.2
  have hx' := hg.lift_append_pin v
  have hy := connected D G ho hg hd
  have hm := time_subset D K M N hz
  exact (joint_weighted I J q w (pin v) hx' hy (fun _ => one_pos) hf hr he'
    (fun h => he (hm h)) (hx ho)).mul _

end
variable {D : Finset (Fin n)} {G : Graph n (m+1)}
  (u : Fin k → Fin (m+1) × Fin (h+r))
  (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
  {K : Finset (Fin (m+1))} (he : e ∉ K) (hx : FaceGap tail D G h t r s e σ j)
include hg hd hc he hx

section
variable {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hf in
/-- The bound for the restricted product of the propagators, with derivatives in the shifts and with
a monomial in the differentials of the positions along and normal to the defect. -/
theorem mixed_weighted (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Weighted tail e σ j (mixed D G u f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hv : Survives D G h t r s
  · let ho := hv.off hc
    obtain ⟨b,c,q,w,heq⟩ := split_word (t := t) (s := s) D G ho u
    have hp := paired_weighted D G ho I J q w K he hx hg hd (hv.box_rank ho) v hf
    refine (hp.mul (normalization D h r * shuffleSign (m+1) h t r s *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro z τ hτ
    rw [mixed,heq,restrict_zero D G ho _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest,rightTest]
    simp only [map_mul,mul_assoc]
    ring
  · refine Weighted.zero.congr ?_
    intro z τ hτ
    have hz : product D G h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hv ⟨_,on_ambient D (z,τ),hτ,0,hn⟩
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

end
/-- The bound for a function of the positions times a monomial in the differentials of the positions
in the bulk. -/
theorem pulled_weighted (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Weighted tail e σ j (mixed D G u f K (pullForm D (m+1) h t r s (monomial M))) := by
  obtain ⟨x,y,heq⟩ := decompose D (m+1) h t r s M
  rw [heq]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Weighted.sum fun I => Weighted.sum fun J =>
    (mixed_weighted u hg hd hc he hx v hf I J).mul (coeff I x * coeff J y)).congr ?_
  intro z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

/-- **The bound for a graph with a test form**, for the coefficients without `dt_e` of its
integrand. -/
theorem component_weighted {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))}
    (ha : IsTestData a) : Weighted tail e σ j (componentDensity D G h t r s u a K) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  refine (Weighted.sum fun I => pulled_weighted u hg hd hc he hx I v
    (pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv I))).congr ?_
  intro z τ _
  have hex (x) : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
  rw [componentDensity,hex]
  simp only [mixed,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
    smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end HTProof.Graph.Defect
end
