module

public import HTProof.Uniform.Surfaces

/-!
# Block matrices and the number of traces

Layers A and F, for statement M3 of `SPEC.md`, section 8. Let `I` be a finite set of indices, `n` a number and `K`
another finite set of indices. The indices `I × {1, …, n}` and those of `K` are together a set of indices of the types
`blockTypes τ κ n`. A function of the entries of the matrices for `I` is extended to the block matrices with `n` equal
blocks and with zero for all other entries. Then a sum over the indices along `b` cycles gets the factor `n^b`
(`traceSum_block`), that is, `tr (φ ⊗ 1_n) = n tr φ` for every trace.

So the terms with different numbers of traces can be separated. By `eq_zero_of_blocks` polynomials `Δ b` in `ħ²` and the
`ν_a` are zero, if the sums over `b` of `ħ^(b-1) n^b` times their values are zero for all these sets of indices and all
complex `ħ ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I K : Type} {q : Types ι A} {τ : I → A} {κ : K → A} {n : ℕ}

/-- The types of the indices of the block matrices with `n` blocks for the indices `I`, and further indices `K`. -/
def blockTypes (τ : I → A) (κ : K → A) (n : ℕ) : (I × Fin n) ⊕ K → A := Sum.elim (fun x => τ x.1) κ

theorem sizes_blockTypes [Fintype I] [Fintype K] (a : A) :
    sizes (blockTypes τ κ n) a = n * sizes τ a + sizes κ a := by
  have e : {x // blockTypes τ κ n x = a} ≃ ({i // τ i = a} × Fin n) ⊕ {k // κ k = a} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr
      ⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), fun x => ⟨(x.1.1, x.2), x.1.2⟩, fun _ => rfl, fun _ => rfl⟩ (Equiv.refl _))
  rw [sizes, Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    mul_comm]
  rfl

/-- The entry of the matrix for `I` whose copy in one of the diagonal blocks is the given entry of the block matrix. -/
def unblock (x : Entry q (blockTypes τ κ n)) : Option (Entry q τ) :=
  match x with
  | ⟨(i, .inl p, .inl p'), h⟩ => if p.2 = p'.2 then some ⟨(i, p.1, p'.1), h⟩ else none
  | _ => none

theorem unblock_field {x : Entry q (blockTypes τ κ n)} {y : Entry q τ} (h : unblock x = some y) : x.1.1 = y.1.1 := by
  obtain ⟨⟨i, p, p'⟩, h1⟩ := x
  rcases p with p | p <;> rcases p' with p' | p' <;> simp only [unblock, reduceCtorEq] at h
  split_ifs at h
  exact (congrArg (fun z => z.1.1) (Option.some.inj h)).symm ▸ rfl

theorem sum_snd {D E : Type} [Fintype D] [Fintype E] {M : Type*} [AddCommMonoid M] (Ψ : E → M) :
    ∑ x : D × E, Ψ x.2 = Fintype.card D • ∑ p, Ψ p :=
  (Fintype.sum_prod_type _).trans (Finset.sum_const (∑ p, Ψ p))

variable [Fintype I] [Fintype K] {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The trace of block matrices.** Let `Φ'` be the extension of the function `Φ` of the entries by zero, that is, it
is zero if one of the entries is not in a diagonal block for `I`. Then its sum over the indices along the cycles of
`π` is `n^b` times that of `Φ`, for `b` cycles. -/
theorem traceSum_block (i : Fin k → ι) (π : Perm (Fin k)) (Φ : (Fin k → Entry q τ) → M)
    (Φ' : (Fin k → Entry q (blockTypes τ κ n)) → M) (h1 : ∀ y' y, (∀ s, unblock (y' s) = some (y s)) → Φ' y' = Φ y)
    (h0 : ∀ y' s, unblock (y' s) = none → Φ' y' = 0) :
    traceSum i π Φ' = (n : ℂ) ^ cycleCount π • traceSum i π Φ := by
  let D := {c : Fin k → Fin n // ∀ s, c (π s) = c s}
  let E := {p : Fin k → I // ∀ s, τ (p s) = q.src (i s) ∧ τ (p (π s)) = q.tgt (i s)}
  let E' := {p : Fin k → (I × Fin n) ⊕ K // ∀ s, blockTypes τ κ n (p s) = q.src (i s) ∧
    blockTypes τ κ n (p (π s)) = q.tgt (i s)}
  -- the indices in the diagonal blocks
  let u (x : D × E) : E' := ⟨fun s => .inl (x.2.1 s, x.1.1 s), fun s => x.2.2 s⟩
  have hu : Function.Injective u := fun x x' h => by
    have h2 (s : Fin k) := congrFun (congrArg Subtype.val h) s
    refine Prod.ext (Subtype.ext (funext fun s => ?_)) (Subtype.ext (funext fun s => ?_))
    · exact congrArg Prod.snd (Sum.inl_injective (h2 s))
    · exact congrArg Prod.fst (Sum.inl_injective (h2 s))
  let Ψ (p : E) : M := Φ fun s => ⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩
  have h2 : ∑ x : D × E, Ψ x.2 = traceSum i π Φ' := by
    refine Fintype.sum_of_injective u hu _ _ (fun p hp => ?_) fun x => ?_
    · -- one of the entries is not in a diagonal block
      by_contra h3
      have h4 (s : Fin k) : unblock (⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩ : Entry q (blockTypes τ κ n)) ≠ none :=
        fun h => h3 (h0 _ s h)
      have h5 (s : Fin k) : ∃ (a a' : I) (c : Fin n), p.1 s = .inl (a, c) ∧ p.1 (π s) = .inl (a', c) := by
        have h6 := h4 s
        rcases h7 : p.1 s with b | b <;> rcases h8 : p.1 (π s) with b' | b'
        · by_cases h9 : b.2 = b'.2
          · exact ⟨b.1, b'.1, b.2, rfl, by rw [h9]⟩
          · refine absurd ?_ h6
            simp only [h7, h8, unblock, h9, ite_false]
        all_goals
          refine absurd ?_ h6
          simp only [h7, h8, unblock]
      choose a a' c h6 h7 using h5
      have h8 (s : Fin k) : a (π s) = a' s ∧ c (π s) = c s := by
        have h9 := Sum.inl_injective ((h6 (π s)).symm.trans (h7 s))
        exact ⟨congrArg Prod.fst h9, congrArg Prod.snd h9⟩
      refine hp ⟨(⟨c, fun s => (h8 s).2⟩, ⟨a, fun s => ?_⟩), Subtype.ext (funext fun s => (h6 s).symm)⟩
      have h9 := p.2 s
      rw [h6, h7] at h9
      exact ⟨h9.1, (congrArg τ (h8 s).1).trans h9.2⟩
    · refine (h1 _ _ fun s => ?_).symm
      exact ite_eq_left (x.1.2 s).symm
  have h3 : Fintype.card D = n ^ cycleCount π := (Fintype.card_congr (Equiv.refl _)).trans (Lines.card_fixed n π)
  rw [← h2, sum_snd, h3, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow]
  rfl

/-! ## The sum over the numbers of words -/

section Boundary

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]

/-- The factor `ħ^(b-1)` for `b` words, and the value of a polynomial in `ħ²` and the `ν_a`. -/
def boundaryValue (P : Parameters R) (N : A → ℕ) (b : ℕ) : Coeff A R →ₗ[ℂ] R :=
  (LinearMap.mulLeft ℂ (P.hbar ^ (b - 1))).comp (Coeff.value P N).toLinearMap

theorem boundaryValue_apply (P : Parameters R) (N : A → ℕ) (b : ℕ) (c : Coeff A R) :
    boundaryValue P N b c = P.hbar ^ (b - 1) * Coeff.value P N c := rfl

/-- **The sum over the numbers `b` of words** of `ħ^(b-1)` times the values of polynomials in `ħ²` and the `ν_a`. -/
def boundaryTotal (P : Parameters R) (N : A → ℕ) : (ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] V ⊗[ℂ] R :=
  Finsupp.lsum ℂ fun b => (boundaryValue P N b).lTensor V

/-- Multiply the part with `b` words by `n^b`. -/
def scaleWords {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) : (ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V) :=
  Finsupp.lsum ℂ fun b => (n : ℂ) ^ b • Finsupp.lsingle b

theorem scaleWords_single {V : Type*} [AddCommGroup V] [Module ℂ V] (n b : ℕ) (x : V) :
    scaleWords n (Finsupp.single b x) = (n : ℂ) ^ b • Finsupp.single b x := by
  rw [scaleWords, Finsupp.lsum_single]
  rfl

end Boundary

/-! ## The separation of the numbers of traces -/

/-- A polynomial with coefficients in a vector space is zero if it is zero at more integers than its degree. -/
theorem eq_zero_of_powers {V : Type*} [AddCommGroup V] [Module ℂ V] {B : ℕ} (y : ℕ → V)
    (h : ∀ n, 1 ≤ n → n ≤ B → ∑ b ∈ Finset.range B, (n : ℂ) ^ b • y b = 0) {b : ℕ} (hb : b < B) : y b = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun w => ?_
  let f : Polynomial ℂ := ∑ b ∈ Finset.range B, Polynomial.monomial b (w (y b))
  have h1 : f = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := fun n : Fin B => ((n + 1 : ℕ) : ℂ))
      (fun n m h => Fin.ext (Nat.succ_injective (Nat.cast_injective h))) (fun n => ?_) ?_
    · have h2 := congrArg w (h (n + 1) (Nat.le_add_left 1 n) n.2)
      rw [map_sum, map_zero] at h2
      rw [Polynomial.eval_finsetSum, ← h2]
      exact Finset.sum_congr rfl fun b _ => by rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
    · rw [Fintype.card_fin]
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := B - 1) fun b hb => ?_).trans_lt (by omega)
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hb))
  have h2 := congrArg (Polynomial.lcoeff ℂ b) h1
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb) fun c _ hc => ?_] at h2
  · exact (Polynomial.coeff_monomial_same b _).symm.trans h2
  · exact Polynomial.coeff_monomial_of_ne _ hc.symm

/-- **The separation of the numbers of traces.** Let `N a` be the number of the indices of the type `a` for a finite
set. The polynomials `Δ b` in `ħ²` and the `ν_a` are zero, if the sum over `b` of `ħ^(b-1) n^b` times the value of
`Δ b` for `n N a + m a` indices of the type `a` is zero, for all `n ≥ 1`, all `m` and all complex `ħ ≠ 0`. -/
theorem eq_zero_of_blocks {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] (P : Parameters R)
  {N : A → ℕ}
    (hN : {a | N a ≠ 0}.Finite) (Δ : ℕ →₀ V ⊗[ℂ] Coeff A R)
    (h : ∀ (n : ℕ) (m : A → ℕ) (ħ : ℂ), 1 ≤ n → {a | m a ≠ 0}.Finite → ħ ≠ 0 →
      boundaryTotal (P.atNumber ħ) (fun a => n * N a + m a) (scaleWords n Δ) = 0) : Δ = 0 := by
  have h' (n : ℕ) (N' : A → ℕ) (ħ : ℂ) : boundaryTotal (P.atNumber ħ) N' (scaleWords n Δ) = Δ.sum fun b y =>
      (n : ℂ) ^ b • ħ ^ (b - 1) • (Coeff.value (P.atNumber ħ) N').toLinearMap.lTensor V y := by
    refine Eq.trans (LinearMap.congr_fun (f := (boundaryTotal (P.atNumber ħ) N').comp (scaleWords n))
      (g := Finsupp.lsum ℂ fun b => (n : ℂ) ^ b • ħ ^ (b - 1) • (Coeff.value (P.atNumber ħ) N').toLinearMap.lTensor V)
        (Finsupp.lhom_ext fun b y => ?_) Δ) rfl
    rw [LinearMap.comp_apply, scaleWords_single, map_smul, boundaryTotal, Finsupp.lsum_single, Finsupp.lsum_single]
    refine congrArg (_ • ·) ?_
    have h1 : boundaryValue (P.atNumber ħ) N' b = ħ ^ (b - 1) • (Coeff.value (P.atNumber ħ) N').toLinearMap :=
      LinearMap.ext fun c => by
        rw [boundaryValue_apply, LinearMap.smul_apply, Algebra.smul_def, map_pow]
        rfl
    rw [h1, LinearMap.lTensor_smul]
  let B := Δ.support.sup id + 1
  have hB {b : ℕ} (hb : b ∈ Δ.support) : b < B := Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)
  refine Finsupp.ext fun b => ?_
  by_cases hb : b ∈ Δ.support
  swap
  · exact Finsupp.notMem_support_iff.mp hb
  refine Coeff.eq_zero_of_values P (fun a => B * N a) _ fun ħ N' h0 h1 h2 => ?_
  have h3 : {a | N' a ≠ 0}.Finite := (h2.union hN).subset fun a ha => by
    by_contra h4
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h4
    exact ha (by rw [h4.1, h4.2, mul_zero])
  let y (b : ℕ) : V ⊗[ℂ] R := ħ ^ (b - 1) • (Coeff.value (P.atNumber ħ) N').toLinearMap.lTensor V (Δ b)
  have h4 := eq_zero_of_powers y (B := B) (fun n hn hn' => ?_) (hB hb)
  · exact (smul_eq_zero.mp h4).resolve_left (pow_ne_zero _ h0)
  · have h5 (a : A) : n * N a + (N' a - n * N a) = N' a :=
      Nat.add_sub_cancel' ((Nat.mul_le_mul_right _ hn').trans (h1 a))
    have h6 := h n (fun a => N' a - n * N a) ħ hn (h3.subset fun a ha h7 => ha (by
      simp only [h7, Nat.zero_sub])) h0
    simp only [h5, h'] at h6
    rw [← h6, Finsupp.sum]
    refine (Finset.sum_subset (fun b hb => Finset.mem_range.mpr (hB hb)) fun b _ hb => ?_).symm
    change _ • _ • _ = _
    rw [Finsupp.notMem_support_iff.mp hb, map_zero, smul_zero, smul_zero]

end HTProof.Uniform
end
