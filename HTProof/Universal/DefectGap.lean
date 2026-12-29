module

public import HTProof.Universal.DefectBlocks

/-!
# Improved bounds on a face

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). On a face `{t_e = L}` the
differential `dt_e` is missing in the integrand. Let `f` and `g` be coefficients, without `dt_e`, of
the forms of the two graphs along and normal to the defect. Where the times are ordered as the
edges, `0 < t_0 ≤ … ≤ t_m ≤ 1`, their product has a better bound than the coefficient of a top form,
if for certain `N` the inequality `(d+c) N + 1 ≤ d rk G N + c rk B N + N` for the ranks of the first
`N` edges is strict (`Gap`). The bounds in `gap_sector` are

* `|f g| (∏_i t_i) √t_j ≤ C √t_0 t_e`, if it is strict whenever the first `N` edges contain `e` but
  not `j`. So `|f g|` times the product of the `t_i` with `i ≠ e` is small if a time is small
  compared with `t_j`.
* `|f g| (∏_i t_i) ≤ C √t_j t_e`, if it is strict whenever the first `N` edges contain `e` and `j`.
  So `|f g|` times the product of the `t_i` with `i ≠ e` is small if `t_j` is small.

The argument `tail` is `false` for the first and `true` for the second bound.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
variable {n p m d c : ℕ} {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}
  {K U : Finset (Fin (m+1))} {f g : Times (m+1) → ℂ}
  {e j : Fin (m+1)} {L : ℝ} {σ : Equiv.Perm (Fin (m+1))}

/-- The factor `√x` in the first bound of `gap_sector`, and `1` in the second one. -/
def weightFactor (tail : Bool) (x : ℝ) := if tail then 1 else Real.sqrt x

/-- The strict inequality for the ranks of the first `N` edges, for all `N` such that these edges
contain `e` but not `j`, or both `e` and `j` if `tail` is `true`. The graphs `G` and `B` are those
along and normal to the defect, in `d` and `c` dimensions. -/
def Gap (tail : Bool) (G : Graph (n+1) (m+1)) (B : Graph (p+1) (m+1)) (d c : ℕ)
    (e j : Fin (m+1)) : Prop :=
  ∀ N, e.val < N → (if tail then j.val < N ∧ N ≤ m+1 else N ≤ j.val) → (d+c)*N + 2 ≤ d * rk G N + c * rk B N + N

/-- **The bound for the product of two coefficients without `dt_e`**, where the times are ordered as
the edges. The two coefficients have no differential of a time in common, and the inequality for the
ranks holds for all `N` and is strict as in `Gap`. -/
theorem gap_sector {tail : Bool} (hf : Estimate G K d f) (hg : Estimate B U c g) (hj : Disjoint K U)
    (hr : ∀ N, 1 ≤ N → N ≤ m+1 → (d+c)*N + 1 ≤ d * rk G N + c * rk B N + N)
    (he : e ∉ K ∪ U) (hx : Gap tail G B d c e j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Times (m+1), (∀ i, 0 < t i) → Monotone t →
      t (Fin.last m) ≤ 1 → ‖f t * g t‖ * (∏ i, t i) * weightFactor tail (t j) ≤
        C * (Real.sqrt (t (if tail then j else 0)) * t e) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨R,hl,hg⟩ := hg
  refine ⟨A*R,mul_nonneg ha hl,fun t ht hm ht1 => ?_⟩
  have hpos : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  let w := fun i : Fin (m+1) => if i = (if tail then j else 0) then (1 : ℤ) else 0
  let z := fun i : Fin (m+1) => if i = e then (2 : ℤ) else 0
  let y := fun i : Fin (m+1) => if i = j then (if tail then 0 else (1 : ℤ)) else 0
  have hpow : mon t (power G d K + power B c U - fun _ => 2) ≤ mon t (w+z-y) := by
    refine compare ht hm ht1 _ _ ?_
    intro N hN hn
    let H := headSet (m+1) N
    have hs : H.card = N := by simp [H,headSet,Fin.card_filter_val_lt,min_eq_right hn]
    have h0 : (0 : Fin (m+1)) ∈ H := by simp [H,headSet]; omega
    have hcard : (H ∩ K).card + (H ∩ U).card ≤ (H.erase e).card := by
      rw [← Finset.card_union_of_disjoint
        (hj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      apply Finset.card_le_card
      rw [← Finset.inter_union_distrib_left]
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => he (h ▸ (Finset.mem_inter.mp hi).2),
        (Finset.mem_inter.mp hi).1⟩
    have hr' := hr N hN hn
    change ∑ i ∈ H, _ ≤ ∑ i ∈ H, _
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,w,z,y,Finset.sum_ite_eq',hs]
    rw [sum_power G d K N hn,sum_power B c U N hn]
    by_cases hE : e ∈ H
    · rw [Finset.card_erase_of_mem hE,hs] at hcard
      have h' : (H ∩ K).card + (H ∩ U).card + 1 ≤ N := by omega
      simp only [hE,↓reduceIte]
      by_cases hJ : j ∈ H
      · cases tail
        · simp only [Bool.false_eq_true,↓reduceIte,h0,hJ]
          zify at h' hr'
          linarith!
        · simp only [↓reduceIte,hJ]
          have hr'' := hx N (Finset.mem_filter.mp hE).2 ⟨(Finset.mem_filter.mp hJ).2,hn⟩
          zify at h' hr''
          linarith!
      · cases tail
        · simp only [Bool.false_eq_true,↓reduceIte,h0,hJ]
          simp only [H,headSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hE hJ
          have hr'' := hx N hE hJ
          zify at h' hr''
          linarith!
        · simp only [↓reduceIte,hJ]
          zify at h' hr'
          linarith!
    · rw [Finset.erase_eq_of_notMem hE,hs] at hcard
      zify at hr' hcard
      by_cases hJ : j ∈ H <;> cases tail <;>
        simp only [hE,hJ,h0,Bool.false_eq_true,↓reduceIte] <;> linarith!
  have hw : mon t w = Real.sqrt (t (if tail then j else 0)) := by simp [mon,w,Finset.prod_ite_eq']
  have hz : mon t z = t e := by simp [mon,z,Finset.prod_ite_eq',Real.sq_sqrt (ht e).le]
  have hy : mon t y = weightFactor tail (t j) := by cases tail <;> simp [weightFactor,mon,y,Finset.prod_ite_eq']
  rw [mon_sub ht,mon_add ht,mon_two _ ht,mon_sub ht,mon_add ht,hw,hz,hy,div_le_iff₀ hpos] at hpow
  have h := mul_le_mul (hf t ht hm ht1) (hg t ht hm ht1)
    (mul_nonneg (norm_nonneg _) hpos.le) (mul_nonneg ha (mon_pos ht _).le)
  have hypos : 0 < weightFactor tail (t j) := hy ▸ mon_pos ht y
  rw [norm_mul,← le_div_iff₀ hypos,mul_div_assoc]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_mul_mul_comm _ (∏ i, t i) _ (∏ i, t i),mul_mul_mul_comm A _ R] at h
  rw [mul_assoc _ _ (∏ i, t i),mul_assoc _ _ (∏ i, t i)]
  exact h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg ha hl))

end HTProof.Graph.Defect
end
