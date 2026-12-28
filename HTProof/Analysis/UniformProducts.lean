module

public import HTProof.Analysis.UniformTests
public import HTProof.Analysis.EnvelopedProduct

/-! Uniform Gaussian envelopes are stable under multiplication and finite sums. -/

@[expose] public section
noncomputable section
namespace HTProof.UniformTests
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g h : E → ℝ} {f u : ι → E → ℂ}

theorem constant_family {a : E → ℂ} (hg : ∀ x, 0 ≤ g x) (ha : Enveloped g a) :
    UniformTests g (fun _ : ι => a) := by
  obtain ⟨hs,hb⟩ := of_one hg ha
  exact ⟨fun _ => hs (), fun k => by
    obtain ⟨C,hC,h⟩ := hb k
    exact ⟨C,hC,fun _ => h ()⟩⟩

theorem mul (hf : UniformTests g f) (hu : UniformTests h u) :
    UniformTests (fun x => g x * h x) (fun i x => f i x * u i x) := by
  refine ⟨fun i => (hf.1 i).mul (hu.1 i),fun n => ?_⟩
  choose C hC hCC using hf.2
  choose D hD hDD using hu.2
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * D (n-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hD (n-i))),fun j x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf.1 j) (hu.1 j) x (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := mul_le_mul_of_nonneg_left (hCC i j x) (Nat.cast_nonneg (α := ℝ) (n.choose i))
  refine (mul_le_mul hc (hDD (n-i) j x) (norm_nonneg _) (le_trans (by positivity) hc)).trans ?_
  exact le_of_eq (by ring)

theorem sum {κ : Type} (s : Finset κ) (F : κ → ι → E → ℂ)
    (hF : ∀ k ∈ s, UniformTests g (F k)) :
    UniformTests g (fun i x => ∑ k ∈ s, F k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => contDiff_const,fun k => ⟨0,le_rfl,fun i x => by
      obtain ⟨_,h0⟩ := (Enveloped.zero (g := fun _ : E => 0)).2 k
      simpa using h0 x⟩⟩
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self k s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem comp_linear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hf : UniformTests g f) (A : X →L[ℝ] E) :
    UniformTests (g ∘ A) (fun i => f i ∘ A) := by
  refine ⟨fun i => (hf.1 i).comp A.contDiff,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2 k
  refine ⟨C * ∏ _ : Fin k, ‖A‖, mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _),fun i x => ?_⟩
  rw [A.iteratedFDeriv_comp_right (hf.1 i) x (by exact_mod_cast le_top), Function.comp_apply,
    mul_right_comm]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hb i _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem weaken (hf : UniformTests g f) (hh : ∀ x, g x ≤ h x) : UniformTests h f := by
  refine ⟨hf.1,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2 k
  exact ⟨C,hC,fun i x => (hb i x).trans (mul_le_mul_of_nonneg_left (hh x) hC)⟩

section Forms
open scoped Classical
variable {J : Type} [LinearOrder J] [Fintype J]

theorem form_mul {a b : ι → Form E J}
    (ha : ∀ I, UniformTests g (fun j => Form.coeff I (a j)))
    (hb : ∀ I, UniformTests h (fun j => Form.coeff I (b j))) (K : Finset J) :
    UniformTests (fun x => g x * h x) (fun j => Form.coeff K (fun x => a j x * b j x)) := by
  let c (I L : Finset J) := Grassmann.coeff K (Grassmann.monomial I * Grassmann.monomial L)
  have he : (fun j => Form.coeff K (fun x => a j x * b j x)) = fun j x =>
      ∑ I, ∑ L, c I L * (Form.coeff I (a j) x * Form.coeff L (b j) x) := by
    funext j x
    change Grassmann.coeff K (a j x * b j x) = _
    conv_lhs => rw [← Grassmann.monomial.sum_repr (a j x), ← Grassmann.monomial.sum_repr (b j x)]
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => ?_
    change Grassmann.coeff L (b j x) * (Grassmann.coeff I (a j x) * c I L) =
      c I L * (Form.coeff I (a j) x * Form.coeff L (b j) x)
    simp only [Form.coeff]
    ring
  rw [he]
  exact sum _ _ fun I _ => sum _ _ fun L _ => ((ha I).mul (hb L)).const_mul (c I L)

theorem form_product {r : ℕ} {a : ι → Form E J}
    (ha : ∀ I, UniformTests g (fun j => Form.coeff I (a j)))
    (u : Fin r → E → ℝ) (b : Fin r → ι → Form E J)
    (hb : ∀ i I, UniformTests (u i) (fun j => Form.coeff I (b i j))) (K : Finset J) :
    UniformTests (fun x => g x * ∏ i, u i x)
      (fun j => Form.coeff K (fun x => a j x * (List.ofFn fun i => b i j x).prod)) := by
  induction r generalizing g a with
  | zero => simpa using ha K
  | succ r ih =>
    simp only [Fin.prod_univ_succ,List.ofFn_succ,List.prod_cons,← mul_assoc]
    exact ih (form_mul ha (hb 0)) (fun i => u i.succ) (fun i => b i.succ)
      (fun i => hb i.succ)

end Forms
end HTProof.UniformTests
end
