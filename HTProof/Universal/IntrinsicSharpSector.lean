module

public import HTProof.Universal.IntrinsicSector

/-!
# A sharper bound in one order of the times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The bound `sector` in the region `0 < t_0 ≤ … ≤ t_m ≤ 1` uses the rank inequality for the first `N`
edges, for every `N`. For `N = m + 1`, that is, for the whole graph, the inequality can be stronger
by a number `a` (`Extra`). This happens if `τ(Γ) > 0`, or if time differentials are missing, as on a
face. Then the bound has the additional factor `(√t_m)^a` with the largest Schwinger time `t_m`
(`sharp_sector`). For `a ≥ 1` it follows that the integral over an upper face at the scale `L ≤ 1`
is at most a constant times `(√L)^(a-1)` (`DefectScale.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {m b n p d c a : ℕ}
  {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {K : Finset (Fin (m+1))} {U : Finset (Fin (b+1))}
  {f : Times (m+1) → ℂ} {g : Times (b+1) → ℂ}

/-- The rank inequality for the whole graph with the additional number `a`. The sets `K` and `U` are
those of the time differentials in the two factors. If they have `m + 1` elements together, this is
the inequality of `Rank` for all edges, with `1 + a` in place of `1`. -/
def Extra (A : Graph (n+1) (m+1)) (B : Graph (p+1) (b+1)) (d c a : ℕ)
    (K : Finset (Fin (m+1))) (U : Finset (Fin (b+1))) : Prop :=
  d*(m+1) + c*(b+1) + 1 + a + K.card + U.card ≤
    d * rk A (m+1) + c * rk B (b+1) + 2 * (m+1)

/-- **The bound with the largest time.** Under the conditions of `sector` and `Extra`, the product
of the two functions times the product of all times is at most a constant times `√t_0 (√t_m)^a`. -/
theorem sharp_sector (j : Fin (b+1) ↪ Fin (m+1)) (hj : Monotone j)
    (hf : Estimate A K d f) (hg : Estimate B U c g) (hd : Disjoint K (U.map j))
    (hr : ∀ N M, 1 ≤ N → N ≤ m+1 → M ≤ b+1 → (∀ i, (j i).val < N ↔ i.val < M) →
      d*N + c*M + 1 ≤ d*rk A N + c*rk B M + N)
    (ha : Extra A B d c a K U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (m+1), (∀ i, 0 < u i) → Monotone u →
      u (Fin.last m) ≤ 1 → ‖f u * g (u ∘ j)‖ * ∏ i, u i ≤
        C * (Real.sqrt (u 0) * Real.sqrt (u (Fin.last m)) ^ a) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨F*L,mul_nonneg hF hL,fun u hu hm hl => ?_⟩
  have hpos : 0 < ∏ i, (u ∘ j) i := Finset.prod_pos fun i _ => hu _
  let w := fun i : Fin (m+1) => if i = 0 then (1 : ℤ) else 0
  let z := fun i : Fin (m+1) => if i = Fin.last m then (a : ℤ) else 0
  have hpow : mon u (power A d K + pad j (power B c U - fun _ => 2)) ≤ mon u (w+z) := by
    refine compare hu hm hl _ _ ?_
    intro N hN hn
    have h0 : (0 : Fin (m+1)) ∈ headSet (m+1) N := by simp [headSet]; omega
    by_cases hfull : N = m+1
    · subst N
      have he (i) : (j i).val < m+1 ↔ i.val < b+1 := iff_of_true (j i).isLt i.isLt
      have hx (l : ℕ) : headSet l l = Finset.univ := by ext i; simp [headSet]
      simp only [Pi.add_apply,Finset.sum_add_distrib,pad_sum j _ he,sum_power _ _ _ _ le_rfl,
        Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,w,z,Finset.sum_ite_eq']
      simp only [hx,Finset.univ_inter,Finset.card_univ,Fintype.card_fin,Finset.mem_univ,↓reduceIte]
      unfold Extra at ha
      zify at ha
      push_cast
      linarith
    · obtain ⟨M,hM,he⟩ := restrict_prefix j hj N
      have hb := count j hd he hn
      have hx := hr N M hN hn hM he
      have hv : (headSet (b+1) M).card = M := by simp [headSet,Fin.card_filter_val_lt,min_eq_right hM]
      have hh : Fin.last m ∉ headSet (m+1) N := by simp [headSet]; omega
      simp only [Pi.add_apply,Finset.sum_add_distrib,pad_sum j _ he,sum_power _ _ _ _ hn,
        Pi.sub_apply,Finset.sum_sub_distrib,sum_power _ _ _ _ hM,Finset.sum_const,nsmul_eq_mul,
        hv,w,z,Finset.sum_ite_eq',h0,hh,↓reduceIte]
      zify at hx hb
      linarith
  have hw : mon u w = Real.sqrt (u 0) := by simp [mon,w,Finset.prod_ite_eq']
  have hz : mon u z = Real.sqrt (u (Fin.last m)) ^ a := by simp [mon,z,Finset.prod_ite_eq']
  rw [mon_add hu,pad_mon j u hu,mon_sub (show ∀ i, 0 < (u ∘ j) i from fun i => hu _),
    mon_two (t := u ∘ j) (show ∀ i, 0 < (u ∘ j) i from fun i => hu _),← mul_div_assoc,
    mon_add hu,hw,hz,div_le_iff₀ hpos] at hpow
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
