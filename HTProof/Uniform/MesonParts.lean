module

public import HTProof.Uniform.MesonExpansion
public import HTProof.Uniform.SingletParts

/-!
# The sum over the powers of `ħ`, the words, the mesons and the powers of the `ν_a`

Layer F, for statements M3 and M9 of `SPEC.md`, section 8. For a function `y` of the number `m` of words and the number
`n` of mesons among them, whose values have coefficients in the polynomials in the variable `ħ` and the `ν_a`, the part
`singletPart k b n h y` of `SingletParts.lean` is the coefficient of `ħ^k ∏ ν_a^(h_a)` for `m = b + n` words. So `b` is
the number of the words without the type `f`. Let `y` have the properties of `sortedMesons`, as the sums over the graphs
have: the mesons are among the words, there is at least one word, and `ν_f` does not occur. Then by
`mesonTotal_eq_finsum` the sum over the numbers of words and mesons of the values is the sum over `k`, `b`, `n` and `h`
of `ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(h_a)` times the parts. The parts with `b = n = 0` are zero, so no exponent is
negative.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator TensorProduct
open scoped Classical

variable {A R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] {f : A}

/-- **Sums over the numbers of words.** Let `y x` be zero for `x = (m, n)` unless `n ≤ m`, and let `W x` be linear
functions of the coefficients. For all monomials which occur in `y x` let the value of `W x` be given by a factor `Φ`.
Then the sum over `x` of the values of `W x` is the sum over the parts with these factors. -/
theorem lsum_eq_finsum (W : ℕ × ℕ → Coeff A R →ₗ[ℂ] R) (Φ : ℕ → ℕ → ℕ → (A →₀ ℕ) → R) (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R)
    (hle : ∀ x, y x ≠ 0 → x.2 ≤ x.1) (hW : ∀ x d, monomialExpansion (y x) d ≠ 0 → ∀ r,
      W x (MvPolynomial.monomial d 1 ⊗ₜ[ℂ] r) = Φ (d none) (x.1 - x.2) x.2 d.some * r) :
    (Finsupp.lsum ℂ fun x => (W x).lTensor V) y = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (Φ x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor V (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y) := by
  let F (x : ℕ × ℕ × ℕ × (A →₀ ℕ)) : V ⊗[ℂ] R := (LinearMap.mulLeft ℂ
    (Φ x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor V (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y)
  let E (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) : V ⊗[ℂ] R := ((W z.1).comp
    (TensorProduct.mk ℂ (MvPolynomial (Option A) ℂ) R (MvPolynomial.monomial z.2 1))).lTensor V
      (monomialExpansion (y z.1) z.2)
  let i (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) : ℕ × ℕ × ℕ × (A →₀ ℕ) := (z.2 none, z.1.1 - z.1.2, z.1.2, z.2.some)
  have h1 (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : monomialExpansion (y z.1) z.2 ≠ 0) : z.1.2 ≤ z.1.1 :=
    hle _ fun h3 => h (by rw [h3, map_zero, Finsupp.zero_apply])
  have hi (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : z.1.2 ≤ z.1.1) :
      singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y = monomialExpansion (y z.1) z.2 := by
    change singletPart (z.2 none) (z.1.1 - z.1.2) z.1.2 z.2.some y = _
    rw [singletPart_apply, Finsupp.optionElim_some, Nat.sub_add_cancel h, monomialExpansion_apply]
  have h2 (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : monomialExpansion (y z.1) z.2 ≠ 0) : E z = F (i z) := by
    change _ = LinearMap.lTensor V _ (singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y)
    rw [hi z (h1 z h)]
    exact congrArg (fun u : R →ₗ[ℂ] R => u.lTensor V (monomialExpansion (y z.1) z.2))
      (LinearMap.ext fun r => hW z.1 z.2 h r)
  have h3 : (Finsupp.lsum ℂ fun x => (W x).lTensor V) y =
      ∑ z ∈ y.support.sigma fun x => (monomialExpansion (y x)).support, E z := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun x _ => lTensor_eq_sum _ (y x)
  rw [h3, finsum_eq_sum_of_support_subset (s := (finite_singletPart y).toFinset) F fun x hx =>
    Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr fun h => hx (by
      change LinearMap.lTensor V _ _ = 0
      rw [h, map_zero]))]
  have h4 {z : Σ _ : ℕ × ℕ, Option A →₀ ℕ} (hz : z ∈ y.support.sigma fun x => (monomialExpansion (y x)).support) :
      monomialExpansion (y z.1) z.2 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hz).2
  refine Finset.sum_bij (fun z _ => i z) (fun z hz => ?_) (fun z hz z' hz' h => ?_) (fun x hx => ?_)
    fun z hz => h2 z (h4 hz)
  · refine (Set.Finite.mem_toFinset _).mpr ?_
    change singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y ≠ 0
    rw [hi z (h1 z (h4 hz))]
    exact h4 hz
  · have h5 := h1 z (h4 hz)
    have h5' := h1 z' (h4 hz')
    obtain ⟨h6, h7⟩ := Prod.mk_inj.mp h
    obtain ⟨h8, h9⟩ := Prod.mk_inj.mp h7
    obtain ⟨h10, h11⟩ := Prod.mk_inj.mp h9
    have h12 : z.2 = z'.2 := by rw [← Finsupp.optionElim_some z.2, h6, h11, Finsupp.optionElim_some]
    exact Sigma.ext (Prod.ext (by omega) h10) (heq_of_eq h12)
  · have h5 : singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y ≠ 0 := (Set.Finite.mem_toFinset _).mp hx
    rw [singletPart_apply, ← monomialExpansion_apply] at h5
    refine ⟨⟨(x.2.1 + x.2.2.1, x.2.2.1), x.2.2.2.optionElim x.1⟩, Finset.mem_sigma.mpr
      ⟨Finsupp.mem_support_iff.mpr fun h6 => h5 (by rw [h6, map_zero, Finsupp.zero_apply]),
        Finsupp.mem_support_iff.mpr h5⟩, ?_⟩
    exact Prod.ext (Finsupp.optionElim_apply_none _ _) (Prod.ext (Nat.add_sub_cancel _ _)
      (Prod.ext rfl (Finsupp.some_optionElim _ _)))

/-- **The factor of a part** with `ħ^k ∏ ν_a^(h_a)`, `b` words without the type `f` and `n` mesons:
`ħ^(k + (b - 1 + [n > 0]) + ∑ h_a) ∏ N_a^(h_a)`. -/
def mesonFactor (ħ : R) (N : A → ℕ) (k b n : ℕ) (h : A →₀ ℕ) : R :=
  ħ ^ (k + (b + (if 0 < n then 1 else 0) - 1) + h.sum fun _ j => j) * (h.prod fun a j => N a ^ j : ℕ)

/-- If the variable `ν_f` does not occur, it does not occur in the monomials. -/
theorem monomialExpansion_atOne {z : V ⊗[ℂ] Coeff A R} (hz : (Coeff.atOne f).toLinearMap.lTensor V z = z)
    {d : Option A →₀ ℕ} (hd : monomialExpansion z d ≠ 0) : d.some f = 0 := by
  by_contra h
  refine hd ?_
  rw [monomialExpansion_apply, ← hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h1 : (Coeff.monomialPart d).comp (Coeff.atOne (R := R) f).toLinearMap = 0 :=
    LinearMap.ext fun c => Coeff.monomials_atOne f c h
  rw [h1, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **The sum over `k`, `b`, `n` and `h`.** Let `y` have the properties of `sortedMesons`. The sum over the numbers of
words and mesons of the values is the finite sum over the powers `k` of `ħ` and `h_a` of the `ν_a`, the number `b` of
the words without the type `f` and the number `n` of the mesons of the factor `ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(h_a)`
times the parts. -/
theorem mesonTotal_eq_finsum (P : Parameters R) (N : A → ℕ) {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R}
    (hy : y ∈ sortedMesons f R V) : mesonTotal f P N y = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (mesonFactor P.hbar N x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor V (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y) := by
  refine lsum_eq_finsum (fun x => mesonWeight f P N x.1 x.2) (mesonFactor P.hbar N) y
    (fun x hx => (sortedMesons_le hy x hx).1) fun x d hd r => ?_
  have h1 : (MvPolynomial.monomial d 1 : MvPolynomial (Option A) ℂ) = MvPolynomial.X none ^ d none *
      d.some.prod fun a k => MvPolynomial.X (some a) ^ k := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact Finsupp.prod_option_index d _ (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  have h2 : mesonExponent x.1 x.2 + (d none + d.some.sum fun _ j => j) =
      d none + (x.1 - x.2 + (if 0 < x.2 then 1 else 0) - 1) + d.some.sum fun _ j => j := by
    rw [mesonExponent]
    split_ifs with h3 <;> omega
  rw [mesonWeight_apply, h1, Coeff.loopValue_monomial P _ _ (monomialExpansion_atOne (hy.2 x) hd), ← mul_assoc,
    ← pow_add, h2, mesonFactor, mul_assoc]

/-- A function of the numbers of words and mesons with the properties of `sortedMesons` is zero if all its parts are
zero. -/
theorem sortedMesons_eq_zero {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R} (hy : y ∈ sortedMesons f R V)
    (h : ∀ k b n h, singletPart k b n h y = 0) : y = 0 := by
  refine Finsupp.ext fun x => ?_
  by_contra hx
  refine hx (monomialExpansion.map_eq_zero_iff.mp (Finsupp.ext fun d => ?_))
  have h2 := h (d none) (x.1 - x.2) x.2 d.some
  rwa [singletPart_apply, Finsupp.optionElim_some, Nat.sub_add_cancel (sortedMesons_le hy x hx).1,
    ← monomialExpansion_apply] at h2

end HTProof.Uniform
end
