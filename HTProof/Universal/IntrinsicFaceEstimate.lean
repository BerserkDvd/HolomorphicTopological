module

public import HTProof.Universal.IntrinsicBound
public import HTProof.Universal.IntrinsicMarked

/-!
# Bounds for a face with an additional square root of a time

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). On a face `t_e = const` the
differential `dt_e` is missing. Let the times be at most `L`, and let the permutation `σ` of the
edges put them in increasing order. Suppose that the inequality `Rank` is strict for the sets of the
first edges in this order which contain `e` but not the edge number `i` or, if `tail` is true, for
those which contain both (`FaceGap`). Then the integral `f` over the positions has the following
bound (`Weighted` in `DefectMarked.lean`). The product `|f| ∏_(l ≠ e) t_l` is at most a constant
times `√t_(σ i)` if `tail` is true. Otherwise it is at most a constant times `√(t_k / t_(σ i))` for
every edge `k`.

For a graph along the defect and a graph in the normal directions this is proved in
`IntrinsicMarked.lean`. Here it is transferred to a graph with defect edges: for the product of a
monomial in the tangential and one in the normal differentials (`paired_weighted`,
`mixed_weighted`), for the restriction of a monomial in the differentials of the positions in the
bulk (`pulled_weighted`), and for every test form (`test_weighted`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {n m b k l h t r s : ℕ} {tail : Bool} {e i : Fin (m+1)}
  {σ : Equiv.Perm (Fin (m+1))}

/-- The inequality `Rank` is strict for all sets of the first edges, in the order `σ`, which contain
`e` and do not contain the edge number `i`. If `tail` is true, this is required for the sets which
contain both edges. -/
def FaceGap (tail : Bool) (D : Finset (Fin n)) (G : Graph n (m+1)) (h t r s : ℕ)
    (e : Fin (m+1)) (σ : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) : Prop :=
  Gap tail (G.lift.permEdges σ) ((G.contract D).permEdges (order (clocks D G) σ))
    (sub (clocks D G) σ) (h+t) (r+s) (σ.symm e) i

variable (D : Finset (Fin n))
  (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (w : Fin l → Fin b × Fin r)

variable {G : Graph n (m+1)} {j : Fin b ↪ Fin (m+1)}
  {B : Graph (Dᶜ.card+1) b} {f : JointSpace n Dᶜ.card h t r s → ℂ}

/-- The bound for the product of a connected graph along the defect, with all edges, and a connected
graph `B` in the normal directions, with the bulk edges. The differential `dt_e` does not occur, and
the ranks satisfy the inequality `Rank` and the strict inequalities `Gap`. -/
theorem paired_weighted (hg : G.Connected) (hb : B.Connected) (hp : 0 < b)
    (hr : Rank G.lift B j (h+t) (r+s)) (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
    (q : Fin k → Fin (m+1) × Fin h) (K : Finset (Fin (m+1)))
    (he : e ∉ K)
    (hx : Gap tail (G.lift.permEdges σ) (B.permEdges (order j σ)) (sub j σ)
      (h+t) (r+s) (σ.symm e) i) :
    Weighted tail e σ i (paired D G j B I J q w f K) := by
  cases b with
  | zero => omega
  | succ b =>
    simp_rw [show paired D G j B I J q w f K = _ from funext (paired_eq D G j B I J q w f K)]
    apply Weighted.sum
    intro M
    apply Weighted.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D j h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Weighted.zero
    have hd := (time_card D j K M N hz).1
    exact (joint_weighted j I J _ _ q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos)
      hf hr hd (fun h => he (time_subset D j K M N hz h)) hx).mul _

variable {D} {G : Graph n (m+1)}
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
  {K : Finset (Fin (m+1))} (ho : e ∉ K) (hx : FaceGap tail D G h t r s e σ i)
  {f : JointSpace n Dᶜ.card h t r s → ℂ}
  (hg : G.Connected) (hd : D.Nonempty) (hb : 0 < (G.edgeSet D)ᶜ.card) (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include ho hx hg hd hb hf in
/-- The bound for a function `f` of the configuration times a monomial in the tangential and a
monomial in the normal differentials. -/
theorem mixed_weighted (I : Finset (PosDir n h t))
    (J : Finset (PosDir Dᶜ.card r s)) :
    Weighted tail e σ i (mixed D G q w f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hr : Rank G.lift (G.contract D) (clocks D G) (h+t) (r+s)
  · have hp := paired_weighted D I J w hg (G.connected_contract D hg hd) hb hr v hf q K ho hx
    refine (hp.mul (normalization D h r * phase D G h t r s (List.finRange (m+1)) *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro z τ hτ
    rw [mixed,restrict_zero D G _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest]
    simp only [map_mul,mul_assoc,normal_test]
    ring
  · refine Weighted.zero.congr ?_
    intro z τ hτ
    have hz : product D G (G.edgeSet D) h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hr (rank D (on_ambient D (z,τ)) hτ hn)
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

variable (hu : Dᶜ.Nonempty)

include ho hx hg hd hu in
/-- The bound for a function `f` of the configuration times the restriction of a monomial in the
differentials of the positions in the bulk. -/
theorem pulled_weighted (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Weighted tail e σ i (mixed D G q w f K (pullForm D (m+1) h t r s (monomial M))) := by
  obtain ⟨x,y,he⟩ := decompose D (m+1) h t r s M
  rw [he]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Weighted.sum fun I => Weighted.sum fun J =>
    (mixed_weighted q w ho hx hg hd (bulk_edges D G hg hd hu) v hf I J).mul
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

include ho hx hg hd hu he hc ha in
/-- **The bound for every test form** and every set `E` of defect edges, for a coefficient without
the differential `dt_e`. -/
theorem test_weighted :
    Weighted tail e σ i (density D G E h t r s u a K) := by
  by_cases hi : E = G.edgeSet D
  · subst E
    rcases split_word (t := t) (s := s) D G u with hz|⟨b,c,p,y,hpy⟩
    · refine Weighted.zero.congr ?_
      intro z τ _
      rw [density,hz,mul_zero,zero_mul]
    obtain ⟨v,hv⟩ := ha.exists_enveloped
    refine (Weighted.sum fun I => pulled_weighted p y ho hx hg hd hu I v
      (pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv I))).congr ?_
    intro z τ _
    have hex (x) : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
    rw [density,hpy,hex]
    simp only [mixed,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
      smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Weighted.zero.congr ?_
    intro z τ hτ
    have hz : product D G E h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hi (selection D G (on_ambient D (z,τ)) hτ hc 0 he hn)
    rw [density,hz,mul_zero,map_zero,mul_zero]

end HTProof.Graph.Defect.Intrinsic
end
