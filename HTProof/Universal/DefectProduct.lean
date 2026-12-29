module

public import HTProof.Universal.DefectBlocks
public import HTProof.Universal.GraphConverge

/-!
# Products of two forms on the space of times

Layer U, for statements U6 and U8 of `SPEC.md` with a defect (section 7). Let `F` and `U` be forms
on the space of the Schwinger times of `m + 1` edges, which come from two graphs with these edges:
`G` in `d` directions and `B` in `c` directions. In every order of the times each of them has a
bound for small times which contains the ranks of the first `N` edges (`Controlled`). The condition
`Rank` says that for every order of the edges and `1 ≤ N ≤ m + 1`

  `(d+c) N + 1 ≤ d rk(G, N) + c rk(B, N) + N`.

By `wedge` every coefficient `f` of the product `F U` then has the bound `Majorized`:
`|f(t)| ∏ t_e ≤ C √t_i` on the unit cube `(0, 1]^(m+1)` for every `i`. This bound makes it
integrable over the times (`DefectLimits.lean`). In a term of the product which is not zero the two
forms have no differential `dt_e` in common.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann

variable {n p m d c : ℕ} {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}
  {K J : Finset (Fin (m+1))} {f g : Times (m+1) → ℂ}

/-- The condition for the convergence of the integrals over small times. In every order `σ` of the
edges and for every `N ≥ 1` the ranks of the first `N` edges satisfy
`(d+c) N + 1 ≤ d rk(G, N) + c rk(B, N) + N`. Here `d` is the number of the directions of `G`, along
the defect, and `c` that of `B`, normal to it. For a graph with bulk edges only this is the
inequality `τ(F) ≥ 0` for every nonempty set `F` of edges. -/
def Rank (G : Graph (n+1) (m+1)) (B : Graph (p+1) (m+1)) (d c : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (m+1))) N, 1 ≤ N → N ≤ m+1 →
    (d+c)*N + 1 ≤ d * rk (G.permEdges σ) N + c * rk (B.permEdges σ) N + N

/-- The function is continuous at positive times, and on the unit cube `(0, 1]^(m+1)` it satisfies
`|f(t)| ∏ t_e ≤ C √t_i` for every `i`. -/
def Majorized (f : Times (m+1) → ℂ) : Prop :=
  (∀ t, (∀ i, 0 < t i) → ContinuousAt f t) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m+1), ∀ i,
      ‖f t‖ * ∏ e, t e ≤ C * Real.sqrt (t i)

/-- The bound for the product of two coefficients at times in increasing order, if the sets `K` and
`J` of their time differentials are disjoint. -/
theorem sector_mul (hf : Estimate G K d f) (hg : Estimate B J c g) (hj : Disjoint K J)
    (hr : ∀ N, 1 ≤ N → N ≤ m+1 → (d+c)*N + 1 ≤ d * rk G N + c * rk B N + N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Times (m+1), (∀ i, 0 < t i) → Monotone t →
      t (Fin.last m) ≤ 1 → ‖f t * g t‖ * ∏ i, t i ≤ C * Real.sqrt (t 0) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨L,hl,hg⟩ := hg
  refine ⟨A*L,mul_nonneg ha hl,fun t ht hm ht1 => ?_⟩
  have hpos : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hpow : mon t (power G d K + power B c J - fun _ => 2) ≤ Real.sqrt (t 0) := by
    refine prod_zpow_le_of_partial_sums_le _ (fun i => Real.sqrt_pos.mpr (ht i))
      (fun _ _ h => Real.sqrt_le_sqrt (hm h)) (by simpa using Real.sqrt_le_sqrt ht1) _ ?_
    intro N hN hn
    let S := headSet (m+1) N
    have hs : S.card = N := by simp [S,headSet,Fin.card_filter_val_lt,min_eq_right hn]
    have hb : (S ∩ K).card + (S ∩ J).card ≤ N := by
      rw [← Finset.card_union_of_disjoint
        (hj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)).trans hs.le
    change 1 ≤ ∑ i ∈ headSet (m+1) N, _
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      sum_power _ _ _ N hn,Finset.sum_const,nsmul_eq_mul]
    have hx := hr N hN hn
    zify at hx hb
    dsimp only [S] at hb
    linarith
  rw [mon_sub ht,mon_add ht,mon_two _ ht,div_le_iff₀ hpos] at hpow
  have he := mul_le_mul (hf t ht hm ht1) (hg t ht hm ht1)
    (mul_nonneg (norm_nonneg _) hpos.le) (mul_nonneg ha (mon_pos ht _).le)
  rw [norm_mul]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_mul_mul_comm _ (∏ i, t i) _ (∏ i, t i),mul_mul_mul_comm A _ L] at he
  rw [mul_assoc _ _ (∏ i, t i),mul_assoc _ _ (∏ i, t i)]
  exact he.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg ha hl))

variable {F U : TimeForm (m+1)}

/-- The bound for the product of two coefficients whose sets of time differentials are disjoint. -/
theorem pair (hf : Controlled G d F) (hu : Controlled B c U)
    (hr : Rank G B d c) (hj : Disjoint K J) :
    Majorized (fun t => coeff K (F t) * coeff J (U t)) := by
  refine ⟨fun t ht => (hf.1 K t ht).mul (hu.1 J t ht),?_⟩
  let R (σ : Equiv.Perm (Fin (m+1))) (I : Finset (Fin (m+1))) := I.map σ.symm.toEmbedding
  have hd (σ) : Disjoint (R σ K) (R σ J) := by simpa [R] using hj
  choose C h0 h using fun σ => sector_mul (hf.2 σ (R σ K)) (hu.2 σ (R σ J)) (hd σ) (hr σ)
  refine ⟨∑ σ, C σ,Finset.sum_nonneg fun σ _ => h0 σ,fun t ht i => ?_⟩
  let σ := Tuple.sort t
  have hm : Monotone (t ∘ σ) := Tuple.monotone_sort t
  have hs := h σ (t ∘ σ) (fun e => (ht _ (Set.mem_univ _)).1) hm (ht _ (Set.mem_univ _)).2
  have he (I) : (R σ I).map σ.toEmbedding = I := by ext; simp [R]
  have hx : t ∘ σ ∘ σ.symm = t := by funext e; simp
  rw [he,he,Function.comp_assoc,hx,show (∏ i, (t ∘ σ) i) = ∏ i, t i from Equiv.prod_comp σ t] at hs
  have hi : (t ∘ σ) 0 ≤ t i := by
    simpa using hm (show (0 : Fin (m+1)) ≤ σ.symm i from Fin.zero_le _)
  exact hs.trans (mul_le_mul (Finset.single_le_sum (f := C) (fun j _ => h0 j) (Finset.mem_univ σ))
    (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => h0 j))

/-- A constant multiple of a function with the bound has the bound. -/
theorem Majorized.const_mul (hf : Majorized f) (b : ℂ) :
    Majorized (fun t => b * f t) := by
  obtain ⟨hc,C,h0,h⟩ := hf
  refine ⟨fun t ht => continuousAt_const.mul (hc t ht),‖b‖ * C,
    mul_nonneg (norm_nonneg _) h0,fun t ht i => ?_⟩
  rw [norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht i) (norm_nonneg _)

/-- A finite sum of functions with the bound has the bound. -/
theorem Majorized.sum {α : Type} [Fintype α] {u : α → Times (m+1) → ℂ}
    (hu : ∀ a, Majorized (u a)) : Majorized (fun t => ∑ a, u a t) := by
  refine ⟨fun t ht => tendsto_finsetSum _ (fun a _ => ((hu a).1 t ht).tendsto),?_⟩
  choose C h0 h using fun a => (hu a).2
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => h0 a,fun t ht i => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (Finset.prod_nonneg fun e _ => (ht e (Set.mem_univ _)).1.le)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => h a t ht i

private theorem overlap (A : Finset (Fin (m+1))) (hj : ¬ Disjoint K J) :
    coeff A (monomial K * monomial J) = 0 := by
  obtain ⟨i,hk,hi⟩ := Finset.not_disjoint_iff.mp hj
  let w := fun j => if j = i then (2 : ℂ) else 1
  have h := coeff_scale w A (monomial K * monomial J)
  rw [map_mul,scale_monomial,scale_monomial,smul_mul_smul_comm,map_smul,smul_eq_mul] at h
  simp only [w,Finset.prod_ite_eq',hk,hi,↓reduceIte] at h
  split at h
  · linear_combination h / 2
  · linear_combination h / 3

/-- **The bound for the product of two forms.** Under the condition `Rank` every coefficient of the
product has the bound `Majorized`. -/
theorem wedge (hf : Controlled G d F) (hu : Controlled B c U)
    (hr : Rank G B d c) (A : Finset (Fin (m+1))) :
    Majorized (fun t => coeff A (F t * U t)) := by
  have hex (x : Grassmann (Fin (m+1))) : x = ∑ I, coeff I x • monomial I :=
    (monomial.sum_repr x).symm
  have he : (fun t => coeff A (F t * U t)) =
      fun t => ∑ K, ∑ J, coeff A (monomial K * monomial J) * (coeff K (F t) * coeff J (U t)) := by
    funext t
    conv_lhs => rw [hex (F t),hex (U t)]
    simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_smul_comm,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  apply Majorized.sum
  intro K
  apply Majorized.sum
  intro J
  by_cases hj : Disjoint K J
  · exact (pair hf hu hr hj).const_mul _
  · simp only [overlap A hj,zero_mul]
    exact ⟨fun _ _ => continuousAt_const,0,le_rfl,fun _ _ _ => by simp⟩

end HTProof.Graph.Defect
end
