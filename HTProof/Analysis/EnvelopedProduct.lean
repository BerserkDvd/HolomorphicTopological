module

public import HTProof.Analysis.Enveloped
public import HTProof.Analysis.FormCalculus

/-!
# Products of functions and forms with an envelope

Layer A, for statement U8 of `SPEC.md`, section 3. If the derivatives of `u` are bounded by
multiples of `g`, and those of `v` by multiples of `h`, then the derivatives of `u v` are bounded by
multiples of `g h` (`mul`). The same holds for the coefficients of a product of two forms
(`form_mul`) and of an ordered product of any number of forms (`form_product`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Enveloped

open scoped Classical

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LinearOrder J] [Fintype J] {g h : E → ℝ}

/-- The product of two functions with the envelopes `g` and `h` has the envelope `g h`. -/
theorem mul {u v : E → ℂ} (hu : Enveloped g u) (hv : Enveloped h v) :
    Enveloped (fun x => g x * h x) (fun x => u x * v x) := by
  refine ⟨hu.1.mul hv.1,fun n => ?_⟩
  choose C hC using hu.2
  choose D hD using hv.2
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * D (n-i),fun x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hu.1 hv.1 x (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := mul_le_mul_of_nonneg_left (hC i x) (Nat.cast_nonneg (α := ℝ) (n.choose i))
  refine (mul_le_mul hc (hD (n-i) x) (norm_nonneg _) (le_trans (by positivity) hc)).trans ?_
  exact le_of_eq (by ring)

/-- If the coefficients of two forms have the envelopes `g` and `h`, those of their product have the
envelope `g h`. -/
theorem form_mul {a b : Form E J} (ha : ∀ I, Enveloped g (Form.coeff I a))
    (hb : ∀ I, Enveloped h (Form.coeff I b)) (K : Finset J) :
    Enveloped (fun x => g x * h x) (Form.coeff K (fun x => a x * b x)) := by
  let c (I L : Finset J) := Grassmann.coeff K (Grassmann.monomial I * Grassmann.monomial L)
  have he : Form.coeff K (fun x => a x * b x) = fun x =>
      ∑ I, ∑ L, c I L * (Form.coeff I a x * Form.coeff L b x) := by
    funext x
    change Grassmann.coeff K (a x * b x) = _
    conv_lhs => rw [← Grassmann.monomial.sum_repr (a x), ← Grassmann.monomial.sum_repr (b x)]
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => ?_
    change Grassmann.coeff L (b x) * (Grassmann.coeff I (a x) * c I L) =
      c I L * (Grassmann.coeff I (a x) * Grassmann.coeff L (b x))
    ring
  rw [he]
  exact sum _ _ fun I _ => sum _ _ fun L _ => ((ha I).mul (hb L)).const_mul (c I L)

/-- The same for a form `a` times an ordered product of forms `b i`, with the product of all
envelopes. -/
theorem form_product {r : ℕ} {a : Form E J} (ha : ∀ I, Enveloped g (Form.coeff I a))
    (u : Fin r → E → ℝ) (b : Fin r → Form E J)
    (hb : ∀ i I, Enveloped (u i) (Form.coeff I (b i))) (K : Finset J) :
    Enveloped (fun x => g x * ∏ i, u i x)
      (Form.coeff K (fun x => a x * (List.ofFn fun i => b i x).prod)) := by
  induction r generalizing g a with
  | zero => simpa using ha K
  | succ r ih =>
    simp only [Fin.prod_univ_succ,List.ofFn_succ,List.prod_cons,← mul_assoc]
    exact ih (form_mul ha (hb 0)) (fun i => u i.succ) (fun i => b i.succ)
      (fun i => hb i.succ)

end HTProof.Enveloped
end
