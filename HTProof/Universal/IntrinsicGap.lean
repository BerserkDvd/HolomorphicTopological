module

public import HTProof.Universal.IntrinsicConvergence
public import HTProof.Universal.DefectGap

/-!
# Marked estimate with reduced normal clock set

Section 7, U8(d). In the ordered tangent variables the normal power
is extended by zero after subtracting its own time Jacobian. A missing
clock and strict rank on the intervening prefixes give the same gain
for a bulk mark and an intrinsic mark.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {m b n p d c : ℕ}
  {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {K : Finset (Fin (m+1))} {U : Finset (Fin (b+1))}
  {f : Times (m+1) → ℂ} {g : Times (b+1) → ℂ}

  {e j : Fin (m+1)}

def Gap (tail : Bool) (A : Graph (n+1) (m+1)) (B : Graph (p+1) b)
    (ι : Fin b ↪ Fin (m+1)) (d c : ℕ) (e j : Fin (m+1)) : Prop :=
  ∀ N M, M ≤ b → (∀ i, (ι i).val < N ↔ i.val < M) → e.val < N →
    (if tail then j.val < N ∧ N ≤ m+1 else N ≤ j.val) →
      d*N + c*M + 2 ≤ d * rk A N + c * rk B M + N

theorem gap_sector {tail : Bool} (ι : Fin (b+1) ↪ Fin (m+1)) (hj : Monotone ι)
    (hf : Estimate A K d f) (hg : Estimate B U c g) (hd : Disjoint K (U.map ι))
    (hr : ∀ N M, 1 ≤ N → N ≤ m+1 → M ≤ b+1 → (∀ i, (ι i).val < N ↔ i.val < M) →
      d*N + c*M + 1 ≤ d*rk A N + c*rk B M + N)
    (he : e ∉ K ∪ U.map ι) (hx : Gap tail A B ι d c e j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Times (m+1), (∀ i, 0 < t i) → Monotone t →
      t (Fin.last m) ≤ 1 → ‖f t * g (t ∘ ι)‖ * (∏ i, t i) * weightFactor tail (t j) ≤
        C * (Real.sqrt (t (if tail then j else 0)) * t e) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨F*L,mul_nonneg hF hL,fun u hu hm hl => ?_⟩
  have hpos : 0 < ∏ i, (u ∘ ι) i := Finset.prod_pos fun i _ => hu _
  let w := fun i : Fin (m+1) => if i = (if tail then j else 0) then (1 : ℤ) else 0
  let z := fun i : Fin (m+1) => if i = e then (2 : ℤ) else 0
  let y := fun i : Fin (m+1) => if i = j then (if tail then 0 else (1 : ℤ)) else 0
  have hpow : mon u (power A d K + pad ι (power B c U - fun _ => 2)) ≤ mon u (w+z-y) := by
    refine compare hu hm hl _ _ ?_
    intro N hN hn
    obtain ⟨M,hM,hι⟩ := restrict_prefix ι hj N
    have h0 : (0 : Fin (m+1)) ∈ headSet (m+1) N := by simp [headSet]; omega
    have hr' := hr N M hN hn hM hι
    have hv : (headSet (b+1) M).card = M := by simp [headSet,Fin.card_filter_val_lt,min_eq_right hM]
    simp only [Pi.add_apply,Finset.sum_add_distrib,pad_sum ι _ hι,sum_power _ _ _ _ hn,
      Pi.sub_apply,Finset.sum_sub_distrib,sum_power _ _ _ _ hM,Finset.sum_const,nsmul_eq_mul,
      hv,w,z,y,Finset.sum_ite_eq']
    by_cases hE : e ∈ headSet (m+1) N
    · obtain ⟨hk,hb⟩ := Finset.notMem_union.mp he
      have hd' : Disjoint (insert e K) (U.map ι) := Finset.disjoint_insert_left.mpr ⟨hb,hd⟩
      have h' := count ι hd' hι hn
      rw [Finset.inter_insert_of_mem hE,Finset.card_insert_of_notMem
        (fun h => hk (Finset.mem_inter.mp h).2)] at h'
      simp only [hE,↓reduceIte]
      by_cases hJ : j ∈ headSet (m+1) N
      · cases tail
        · simp only [Bool.false_eq_true,↓reduceIte,h0,hJ]
          zify at h' hr'
          linarith!
        · simp only [↓reduceIte,hJ]
          have hr'' := hx N M hM hι (Finset.mem_filter.mp hE).2 ⟨(Finset.mem_filter.mp hJ).2,hn⟩
          zify at h' hr''
          linarith!
      · cases tail
        · simp only [Bool.false_eq_true,↓reduceIte,h0,hJ]
          simp only [headSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hE hJ
          have hr'' := hx N M hM hι hE hJ
          zify at h' hr''
          linarith!
        · simp only [↓reduceIte,hJ]
          zify at h' hr'
          linarith!
    · have hcard := count ι hd hι hn
      zify at hr' hcard
      by_cases hJ : j ∈ headSet (m+1) N <;> cases tail <;>
        simp only [hE,hJ,h0,Bool.false_eq_true,↓reduceIte] <;> linarith!
  have hw : mon u w = Real.sqrt (u (if tail then j else 0)) := by simp [mon,w,Finset.prod_ite_eq']
  have hz : mon u z = u e := by simp [mon,z,Finset.prod_ite_eq',Real.sq_sqrt (hu e).le]
  have hy : mon u y = weightFactor tail (u j) := by cases tail <;> simp [weightFactor,mon,y,Finset.prod_ite_eq']
  rw [mon_add hu,pad_mon ι u hu,mon_sub (show ∀ i, 0 < (u ∘ ι) i from fun i => hu _),
    mon_two (t := u ∘ ι) (show ∀ i, 0 < (u ∘ ι) i from fun i => hu _),← mul_div_assoc,
    mon_sub hu,mon_add hu,hw,hz,hy,div_le_iff₀ hpos] at hpow
  have hbd := mul_le_mul (hf u hu hm hl)
    (hg (u ∘ ι) (fun i => hu _) (hm.comp hj) ((hm (Fin.le_last _)).trans hl))
    (mul_nonneg (norm_nonneg _) hpos.le) (mul_nonneg hF (mon_pos hu _).le)
  have hypos : 0 < weightFactor tail (u j) := hy ▸ mon_pos hu y
  rw [norm_mul,← le_div_iff₀ hypos,mul_div_assoc]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_mul_mul_comm _ (∏ i, u i) _ (∏ i, (u ∘ ι) i),mul_mul_mul_comm F _ L] at hbd
  rw [mul_assoc _ _ (∏ i, (u ∘ ι) i),mul_assoc _ _ (∏ i, (u ∘ ι) i)]
  exact hbd.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hF hL))

end HTProof.Graph.Defect.Intrinsic
end
