module

public import HTProof.Bulk
public import HTProof.Examples.ChernSimons
public import HTProof.Uniform.Eta

/-!
# Chern–Simons theory of `𝔤𝔩_N` for all `N` at once

Layer D, an example for M2 of `SPEC.md`, section 8. Let `H + T` be odd and `T ≥ 2`. There is one odd field `c`, a
matrix, and the uniform coupling is `⅓ tr c³ ⊗ x` with an even parameter `x` in the ideal, that is, one cyclic word
with three letters. Its value for `N` indices is the coupling of the Chern–Simons theory of `𝔤𝔩_N`. By
`chernSimons_uniform` the coupling is a zero of the vector field `η_∞`.

By M2 this can be proved for each `N`. For `T ≥ 2` it is enough that the classical bracket of the density with itself
is zero (`selfBracket_cube`). It is the class of `tr c⁴`, and a cyclic permutation of four odd letters has the sign
`-1`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.ChernSimons

open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Examples.ChernSimons (ghost)
open scoped Classical

variable {H T : ℕ}

/-- The free theory with one odd field `c`, which is paired with itself. -/
def free (ho : Odd (H + T)) : PairingData Unit H T where
  odd _ := true
  pair _ _ := 1
  parity _ _ _ := by
    obtain ⟨m, hm⟩ := ho
    rw [show H + T - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    exact neg_one_sq

theorem free_compatible (ho : Odd (H + T)) : (free ho).fields.Compatible := fun _ _ => by
  change (1 : ℂ) = (-1 : ℂ) ^ (H + T) * -1 * 1
  rw [ho.neg_one_pow]
  norm_num

/-- There is one type of indices. -/
def types : Types Unit Unit := ⟨id, id⟩

theorem free_opposite (ho : Odd (H + T)) : Opposite types (free ho) := fun _ _ _ => ⟨rfl, rfl⟩

section Matrices

variable {I : Type} [Fintype I] {τ : I → Unit} (ho : Odd (H + T))

instance : Fintype (Entry types τ) :=
  Fintype.ofInjective (fun e => (e.1.2 : I × I)) fun _ _ h => Subtype.ext (Prod.ext rfl h)

/-- The entries of the matrix `c`. -/
def entry (p p' : I) : Entry types τ := ⟨((), p, p'), rfl, rfl⟩

/-- A sum over the entries is a sum over the rows and the columns. -/
theorem sum_entry {M : Type*} [AddCommMonoid M] (f : Entry types τ → M) : ∑ e, f e = ∑ p, ∑ p', f (entry p p') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ⟨fun x : I × I => entry x.1 x.2, fun e => e.1.2, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ =>
    rfl).symm

variable (H τ) in
/-- The matrix `c` of the letters without derivatives. -/
def matrix : Matrix I I (Alg (fun _ : Entry types τ => true) H) := .of fun p p' => ghost H (entry p p')

omit [Fintype I] in
theorem entry_eq (p p' r r' : I) : entry (τ := τ) p p' = entry r r' ↔ p = r ∧ p' = r' := by
  constructor
  · intro h
    have h1 := congrArg (fun e : Entry types τ => e.1.2) h
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype I] in
theorem matrix_anti (p p' r r' : I) : matrix H τ p p' * matrix H τ r r' = -(matrix H τ r r' * matrix H τ p p') :=
  Pairing.Examples.ChernSimons.ghost_anti _ _

/-- The variational derivative of `tr c³` in the entry `c_(p p')` is `3 (c²)_(p' p)`. -/
theorem euler_cube (p p' : I) : Operator.euler (fun _ : Entry types τ => true) (entry p p')
    (matrix H τ * matrix H τ * matrix H τ).trace = (3 : ℂ) • (matrix H τ * matrix H τ) p' p := by
  have h (m : Fin H → ℕ) : Operator.partialJet (fun _ : Entry types τ => true) (entry p p') m
      (matrix H τ * matrix H τ * matrix H τ).trace =
        if m = 0 then (3 : ℂ) • (matrix H τ * matrix H τ) p' p else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, map_sum]
    have h1 (q r s : I) := Pairing.Examples.ChernSimons.partialJet_ghosts (H := H) (entry (τ := τ) p p') (entry q r)
      (entry r s) (entry s q) m
    refine (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => h1 q r
      s).trans ?_
    split_ifs with hm
    · let c := matrix H τ
      have h2 : ∑ q, ∑ s, ∑ r, (if q = p ∧ r = p' then c r s * c s q else 0) = ∑ s, c p' s * c s p := by
        simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h3 : ∑ q, ∑ s, ∑ r, (if r = p ∧ s = p' then c q r * c s q else 0) = -∑ s, c p' s * c s p := by
        rw [Finset.sum_comm]
        simp only [and_comm (b := _ = p'), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ => matrix_anti _ _ _ _
      have h4 : ∑ q, ∑ s, ∑ r, (if s = p ∧ q = p' then c q r * c r s else 0) = ∑ s, c p' s * c s p := by
        simp only [and_comm (b := _ = p'), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      simp only [entry_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) h2 h3) h4).trans ?_
      module
    · simp
  rw [euler_partial _ _ _ fun m hm => by rw [h, ite_eq_right hm], h, ite_eq_left rfl]

/-- The trace of `c⁴` is zero, because a cyclic permutation of four odd letters has the sign `-1`. -/
theorem trace_fourth : (matrix H τ * matrix H τ * (matrix H τ * matrix H τ)).trace = 0 := by
  let c := matrix H τ
  have h1 (p q r s : I) : c p q * (c * c * c) r s = -((c * c * c) r s * c p q) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h (x y : I) : c p q * c x y = -(c x y * c p q) := matrix_anti _ _ _ _
    rw [← mul_assoc, ← mul_assoc, h, neg_mul, neg_mul, mul_assoc (c r j), h, mul_neg, neg_mul, neg_neg, mul_assoc,
      mul_assoc, h, mul_neg, mul_neg, mul_assoc, mul_assoc]
  have h2 : (c * (c * c * c)).trace = -((c * c * c) * c).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := c) (N := c * c * c),
      Matrix.mul_apply (M := c * c * c) (N := c), h1, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have h3 : c * (c * c * c) = c * c * (c * c) := by simp only [mul_assoc]
  have h4 : c * c * c * c = c * c * (c * c) := by simp only [mul_assoc]
  rw [h3, h4] at h2
  have h5 : (2 : ℂ) • (c * c * (c * c)).trace = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h2
  exact (smul_eq_zero.mp h5).resolve_left two_ne_zero

/-- **The classical bracket** of `⅓ tr c³` with itself is the class of `tr c⁴`, which is zero. -/
theorem selfBracket_cube : ((free ho).matrices types τ).selfBracket
    ((3 : ℂ)⁻¹ • (matrix H τ * matrix H τ * matrix H τ).trace) = 0 := by
  let c := matrix H τ
  let F := (free ho).matrices types τ
  have h1 (e : Entry types τ) : Operator.euler (fun _ : Entry types τ => true) e ((3 : ℂ)⁻¹ • (c * c * c).trace) =
      (c * c) e.1.2.2 e.1.2.1 := by
    rw [map_smul]
    refine (congrArg ((3 : ℂ)⁻¹ • ·) (euler_cube e.1.2.1 e.1.2.2)).trans ?_
    rw [smul_smul, inv_mul_cancel₀ three_ne_zero, one_smul]
  have h2 : F.selfBracket ((3 : ℂ)⁻¹ • (c * c * c).trace) = F.localClass (c * c * (c * c)).trace := by
    change ∑ e : Entry types τ, ∑ f : Entry types τ, F.pair e f • F.localClass
      (Operator.euler (fun _ : Entry types τ => true) e _ * Operator.euler (fun _ : Entry types τ => true) f _) = _
    simp only [h1, ← map_smul, ← map_sum]
    refine congrArg _ ?_
    have h3 (p p' r r' : I) : F.pair (entry p p') (entry r r') = if r = p' ∧ r' = p then 1 else 0 := by
      change (if p = r' ∧ p' = r then (1 : ℂ) else 0) = _
      exact if_congr ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩ rfl rfl
    rw [sum_entry, Finset.sum_comm]
    simp only [sum_entry, h3, ite_and, ite_smul, one_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [h2]
  exact (congrArg F.localClass trace_fourth).trans (map_zero _)

end Matrices

/-! ## The uniform coupling -/

section Coupling

variable {R : Type} [Ring R] [Algebra ℂ R] (ho : Odd (H + T)) (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
  (he : P.parity x = x)

/-- The letter `c` without derivatives. -/
abbrev letter (H : ℕ) : Jet Unit H := ((), 0)

/-- **The uniform coupling** `⅓ tr c³ ⊗ x`: one cyclic word with three letters. -/
def cube : Space types (free ho) P (H + T) :=
  ⟨wordClass _ H (wordProduct _ [[letter H, letter H, letter H]]) ⊗ₜ[ℂ] ((3 : ℂ)⁻¹ • (1 ⊗ₜ[ℂ] x)),
    Submodule.subset_span ⟨[[letter H, letter H, letter H]], 0, _, by simp, by simp [Types.IsClosed, Types.IsPath],
      .inl (Submodule.smul_mem _ _ (Coeff.tmul_mem_ideal _ _ hx)), by
        rw [map_smul, Coeff.parity_tmul, he, pow_zero, one_smul], by
        rw [ho.neg_one_pow]
        exact Odd.neg_one_pow ⟨1, rfl⟩, rfl⟩⟩

/-- **Chern–Simons theory of `𝔤𝔩_N` for all `N` at once.** For `T ≥ 2` the uniform coupling `⅓ tr c³ ⊗ x` is a zero of
the vector field. -/
theorem chernSimons_uniform (hT : 2 ≤ T) :
    eta (by omega) (free_compatible ho) (free_opposite ho) (cube ho P hx he) = 0 := by
  refine (solution_iff_complex _ _ _ _).mpr fun I _ τ ħ _ => ?_
  let F := (free ho).matrices types τ
  let D : Alg F.odd H := (3 : ℂ)⁻¹ • (matrix H τ * matrix H τ * matrix H τ).trace
  have h1 : Homogeneous F.odd (H + T) D := by
    refine Homogeneous.smul _ (Homogeneous.sum _ fun p _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Homogeneous.sum _ fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Homogeneous.sum _ fun r _ => ?_
    refine (((homogeneous_jet _ _ 0).mul (homogeneous_jet _ _ 0)).mul (homogeneous_jet _ _ 0)).congr ?_
    rw [ho.neg_one_pow]
    exact Odd.neg_one_pow ⟨1, rfl⟩
  have h2 : F.Consistent D := F.consistent_of_classical hT (matrices_compatible types τ (free_compatible ho)) h1
    (selfBracket_cube ho)
  have h3 : (cube ho P hx he).evNumber τ ħ = F.coupling (P.atNumber ħ) h1 hx he := by
    refine Subtype.ext ?_
    refine (value_words F (Names.self (free ho)) (P.atNumber ħ) [[letter H, letter H, letter H]] _).trans ?_
    have h4 : block (Names.self (τ := τ) (free ho)) (letter H) = matrix H τ :=
      funext fun p => funext fun p' => block_typed (p := p) (p' := p') _ (j := letter H)
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have h5 : Coeff.value (P.atNumber ħ) (Strings.Lines.sizes τ)
        ((3 : ℂ)⁻¹ • ((1 : MvPolynomial (Option Unit) ℂ) ⊗ₜ[ℂ] x)) = (3 : ℂ)⁻¹ • x := by
      rw [map_smul, Coeff.value_tmul, map_one]
      simp
    have h6 : matrix H τ * (matrix H τ * (matrix H τ * 1)) = matrix H τ * matrix H τ * matrix H τ := by
      rw [mul_one, ← mul_assoc]
    rw [h5]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, product_cons, product_nil, h4,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, pow_zero, one_mul]
    rw [tmul_smul, smul_tmul', ← map_smul]
    exact congrArg (fun M : Matrix I I (Alg F.odd H) => F.localClass ((3 : ℂ)⁻¹ • M.trace) ⊗ₜ[ℂ] x) h6
  rw [h3]
  exact Bulk.fromDensity h2 (P.atNumber ħ) hx he

end Coupling

end HTProof.Uniform.ChernSimons
end
