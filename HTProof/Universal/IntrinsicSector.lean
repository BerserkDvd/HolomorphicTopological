module

public import HTProof.Universal.DefectBlocks

/-!
# The bound in one order of the times

Layer U, for statements U6 and U8 of `SPEC.md` with a defect (section 7).

In the region `0 < t_0 ≤ … ≤ t_m ≤ 1` let `f` be a function of all Schwinger times with the bound
`Estimate` for a graph `A`, and `g` a function of the times of the bulk edges with this bound for a
graph `B`. The bulk edges are given by an increasing embedding `j`. If the two sets of time
differentials are disjoint and the rank inequality holds for this order, then
`‖f(t) g(t ∘ j)‖ ∏ t_i ≤ C √t_0` (`sector`).

In the proof the exponents of the times of the bulk edges are extended by zero to the other edges
(`pad`). The bulk edges among the first `N` edges are the first `M` bulk edges for some `M`
(`restrict_prefix`), and together at most `N` time differentials belong to them (`count`). So the
sum of the exponents of `√t_0, …, √t_(N-1)` is at least one for every `N ≥ 1`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {m b n p d c : ℕ} (j : Fin b ↪ Fin m)

/-- The extension of exponents `a` from the edges of the subset `j` to all edges, by zero. -/
def pad (a : Fin b → ℤ) (e : Fin m) : ℤ :=
  ∑ i, if j i = e then a i else 0

/-- The sum of the extended exponents over the first `N` edges is the sum of the exponents over the
first `K` edges of the subset, if these are the edges of the subset among the first `N`. -/
theorem pad_sum (a : Fin b → ℤ) {N K : ℕ}
    (he : ∀ i, (j i).val < N ↔ i.val < K) :
    ∑ e ∈ headSet m N, pad j a e = ∑ i ∈ headSet b K, a i := by
  unfold pad
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq,headSet,he,Finset.sum_filter]

/-- The monomial in the square roots of all times with the extended exponents is the monomial in the
times of the edges of the subset. -/
theorem pad_mon (u : Times m) (hu : ∀ i, 0 < u i) (a : Fin b → ℤ) :
    mon u (pad j a) = mon (u ∘ j) a := by
  unfold mon pad
  simp_rw [← prod_zpow_eq_zpow_sum _ (Real.sqrt_pos.mpr (hu _)).ne' _]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (j i)]
  · simp
  · intro e _ he; simp [Ne.symm he]
  · simp

/-- If the embedding `j` is increasing, the edges of the subset among the first `N` edges are the
first `K` edges of the subset, for some `K`. -/
theorem restrict_prefix (hj : Monotone j) (N : ℕ) :
    ∃ K, K ≤ b ∧ ∀ i, (j i).val < N ↔ i.val < K := by
  let S := Finset.univ.filter fun i => (j i).val < N
  refine ⟨S.card,by simpa using Finset.card_le_univ S,fun i => ?_⟩
  constructor
  · intro hi
    have h : headSet b (i.val+1) ⊆ S := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt
        (hj (show k ≤ i from Nat.le_of_lt_succ (Finset.mem_filter.mp hk).2)) hi⟩
    have hc := Finset.card_le_card h
    rw [headSet,Fin.card_filter_val_lt,min_eq_right i.isLt] at hc
    exact hc
  · intro hi
    by_contra! h
    have hs : S ⊆ headSet b i.val := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! hk'
      exact ((Finset.mem_filter.mp hk).2).not_ge (h.trans (hj (show i ≤ k from hk')))
    have hc := Finset.card_le_card hs
    rw [headSet,Fin.card_filter_val_lt,min_eq_right i.isLt.le] at hc
    exact hi.not_ge hc

/-- Among the first `N` edges there are at most `N` time differentials, if the sets `K` and `U` of
the time differentials of the two factors are disjoint. -/
theorem count {K : Finset (Fin m)} {U : Finset (Fin b)} (hd : Disjoint K (U.map j))
    {N M : ℕ} (he : ∀ i, (j i).val < N ↔ i.val < M) (hn : N ≤ m) :
    (headSet m N ∩ K).card + (headSet b M ∩ U).card ≤ N := by
  let V := (headSet b M ∩ U).map j
  have hv : V ⊆ headSet m N := by
    intro e h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (he i).mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2⟩
  have hh : Disjoint (headSet m N ∩ K) V :=
    hd.mono Finset.inter_subset_right (Finset.map_subset_map.mpr Finset.inter_subset_right)
  rw [← Finset.card_map (f := j) (s := headSet b M ∩ U),← Finset.card_union_of_disjoint hh]
  exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hv)).trans_eq
    (by simp [headSet,Fin.card_filter_val_lt,min_eq_right hn])

variable {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {K : Finset (Fin (m+1))} {U : Finset (Fin (b+1))}
  {f : Times (m+1) → ℂ} {g : Times (b+1) → ℂ}

/-- **The bound in the region `0 < t_0 ≤ … ≤ t_m ≤ 1`.** The product of a function with the bound of
`A` and a function with the bound of `B`, times the product of all times, is at most a constant
times `√t_0`, if the sets of the time differentials are disjoint and the rank inequality holds in
this order. -/
theorem sector (j : Fin (b+1) ↪ Fin (m+1)) (hj : Monotone j)
    (hf : Estimate A K d f) (hg : Estimate B U c g) (hd : Disjoint K (U.map j))
    (hr : ∀ N M, 1 ≤ N → N ≤ m+1 → M ≤ b+1 → (∀ i, (j i).val < N ↔ i.val < M) →
      d*N + c*M + 1 ≤ d*rk A N + c*rk B M + N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (m+1), (∀ i, 0 < u i) → Monotone u →
      u (Fin.last m) ≤ 1 → ‖f u * g (u ∘ j)‖ * ∏ i, u i ≤ C * Real.sqrt (u 0) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨F*L,mul_nonneg hF hL,fun u hu hm hl => ?_⟩
  have hpos : 0 < ∏ i, (u ∘ j) i := Finset.prod_pos fun i _ => hu _
  have hpow : mon u (power A d K + pad j (power B c U - fun _ => 2)) ≤ Real.sqrt (u 0) := by
    refine prod_zpow_le_of_partial_sums_le _ (fun i => Real.sqrt_pos.mpr (hu i))
      (fun _ _ h => Real.sqrt_le_sqrt (hm h)) (by simpa using Real.sqrt_le_sqrt hl) _ ?_
    intro N hN hn
    obtain ⟨M,hM,he⟩ := restrict_prefix j hj N
    have hb := count j hd he hn
    have hx := hr N M hN hn hM he
    change 1 ≤ ∑ i ∈ headSet (m+1) N, _
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib,pad_sum j _ he,sum_power _ _ _ _ hn]
    have hv : (headSet (b+1) M).card = M := by simp [headSet,Fin.card_filter_val_lt,min_eq_right hM]
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,sum_power _ _ _ _ hM,Finset.sum_const,
      nsmul_eq_mul,hv]
    zify at hx hb
    linarith
  rw [mon_add hu,pad_mon j u hu,mon_sub (show ∀ i, 0 < (u ∘ j) i from fun i => hu _),
    mon_two (t := u ∘ j) (show ∀ i, 0 < (u ∘ j) i from fun i => hu _),← mul_div_assoc,
    div_le_iff₀ hpos] at hpow
  have he := mul_le_mul (hf u hu hm hl)
    (hg (u ∘ j) (fun i => hu _) (hm.comp hj) ((hm (Fin.le_last _)).trans hl))
    (mul_nonneg (norm_nonneg _) hpos.le) (mul_nonneg hF (mon_pos hu _).le)
  rw [norm_mul]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_mul_mul_comm _ (∏ i, u i) _ (∏ i, (u ∘ j) i),mul_mul_mul_comm F _ L] at he
  rw [mul_assoc _ _ (∏ i, (u ∘ j) i),mul_assoc _ _ (∏ i, (u ∘ j) i)]
  exact he.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hF hL))

end HTProof.Graph.Defect.Intrinsic
end
