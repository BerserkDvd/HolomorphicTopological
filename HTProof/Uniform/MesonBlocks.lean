module

public import HTProof.Uniform.BlockFields
public import HTProof.Uniform.MesonValues
public import HTProof.Uniform.SingletExpansion

/-!
# Block matrices and mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. In the block
matrices of `Blocks.lean` with `n + 1` blocks all indices are repeated. Here only the indices of the types `a ≠ f` are
repeated, and there remains one index of the type `f` (`ColourIndex`). A function of the entries is extended as before,
by equal blocks and by zero for all other entries. Then a sum over the indices along closed words gets the factor
`(n + 1)^b` for the `b` words without the type `f`, and a word with letters with rows of the type `f` has the factor one
(`traceSum_colour`), because all its indices are in the first block.

If in addition the components of the test field for letters with rows of the type `f` are multiplied by `z`, there is
the factor `z^m` for `m` mesons. So the terms with different `b` and `m` can be separated (`eq_zero_of_colours`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I K : Type} {q : Types ι A} {f : A} {τ : I → A} {κ : K → A} {n : ℕ}

/-! ## The indices -/

variable (f τ κ n) in
/-- **The indices of block matrices in which the index of the type `f` is not repeated**: pairs of an index in `I` and
one of the `n + 1` blocks, and further indices `K`. An index of the type `f` is in the first block. -/
abbrev ColourIndex : Type :=
  {x : (I × Fin (n + 1)) ⊕ K // blockTypes τ κ (n + 1) x = f → ∃ i, x = .inl (i, 0)}

variable (f τ κ n) in
/-- The types of these indices. -/
def colourTypes (x : ColourIndex f τ κ n) : A := blockTypes τ κ (n + 1) x.1

/-- The numbers of the indices of the types `a ≠ f`. -/
theorem sizes_colour [Fintype I] [Fintype K] {a : A} (ha : a ≠ f) :
    sizes (colourTypes f τ κ n) a = (n + 1) * sizes τ a + sizes κ a := by
  rw [← sizes_blockTypes]
  exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, fun h => absurd (x.2.symm.trans h) ha⟩, x.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The number of the indices of the type `f` does not change. -/
theorem sizes_flavour [Fintype I] [Fintype K] : sizes (colourTypes f τ κ n) f = sizes τ f := by
  refine Nat.card_congr (Equiv.ofBijective (fun i : {i // τ i = f} => (⟨⟨.inl (i.1, 0), fun _ => ⟨_, rfl⟩⟩, i.2⟩ :
    {x // colourTypes f τ κ n x = f})) ⟨fun i j h => ?_, fun x => ?_⟩).symm
  · have h1 := congrArg (fun x => x.1.1) h
    exact Subtype.ext (congrArg Prod.fst (Sum.inl_injective h1))
  · obtain ⟨⟨x, hx⟩, h⟩ := x
    obtain ⟨i, rfl⟩ := hx h
    exact ⟨⟨i, h⟩, rfl⟩

/-- An entry of these block matrices as an entry of the block matrices with all indices repeated. -/
def toBlock (x : Entry q (colourTypes f τ κ n)) : Entry q (blockTypes τ κ (n + 1)) :=
  ⟨(x.1.1, x.1.2.1.1, x.1.2.2.1), x.2⟩

/-- The entry of the matrix for `I` whose copy in one of the diagonal blocks is the given entry. -/
def unblockColour (x : Entry q (colourTypes f τ κ n)) : Option (Entry q τ) := unblock (toBlock x)

theorem unblockColour_field {x : Entry q (colourTypes f τ κ n)} {y : Entry q τ} (h : unblockColour x = some y) :
    x.1.1 = y.1.1 := unblock_field h

variable [Fintype I] [Fintype K] {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The trace of these block matrices.** Let `Φ'` be the extension of the function `Φ` of the entries by zero. Then
its sum over the indices along the cycles of `π` is `(n + 1)^b` times that of `Φ`, for `b` cycles without letters with
rows of the type `f`. -/
theorem traceSum_colour (i : Fin k → ι) (π : Perm (Fin k)) (Φ : (Fin k → Entry q τ) → M)
    (Φ' : (Fin k → Entry q (colourTypes f τ κ n)) → M)
    (h1 : ∀ y' y, (∀ s, unblockColour (y' s) = some (y s)) → Φ' y' = Φ y)
    (h0 : ∀ y' s, unblockColour (y' s) = none → Φ' y' = 0) :
    traceSum i π Φ' = ((n + 1 : ℕ) : ℂ) ^ withoutStop (rowsOf q f i) π • traceSum i π Φ := by
  let D := {c : Fin k → Fin (n + 1) // (∀ s, c (π s) = c s) ∧ ∀ s, rowsOf q f i s → c s = 0}
  let E := {p : Fin k → I // ∀ s, τ (p s) = q.src (i s) ∧ τ (p (π s)) = q.tgt (i s)}
  let E' := {p : Fin k → ColourIndex f τ κ n // ∀ s, colourTypes f τ κ n (p s) = q.src (i s) ∧
    colourTypes f τ κ n (p (π s)) = q.tgt (i s)}
  -- the indices in the diagonal blocks
  let u (x : D × E) : E' := ⟨fun s => ⟨.inl (x.2.1 s, x.1.1 s), fun h => ⟨x.2.1 s, by
    rw [x.1.2.2 s ((x.2.2 s).1.symm.trans h)]⟩⟩, fun s => x.2.2 s⟩
  have hu : Function.Injective u := fun x x' h => by
    have h2 (s : Fin k) := congrArg Subtype.val (congrFun (congrArg Subtype.val h) s)
    refine Prod.ext (Subtype.ext (funext fun s => ?_)) (Subtype.ext (funext fun s => ?_))
    · exact congrArg Prod.snd (Sum.inl_injective (h2 s))
    · exact congrArg Prod.fst (Sum.inl_injective (h2 s))
  let Ψ (p : E) : M := Φ fun s => ⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩
  have h2 : ∑ x : D × E, Ψ x.2 = traceSum i π Φ' := by
    refine Fintype.sum_of_injective u hu _ _ (fun p hp => ?_) fun x => ?_
    · -- one of the entries is not in a diagonal block
      by_contra h3
      have h4 (s : Fin k) : unblockColour (⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩ : Entry q (colourTypes f τ κ n)) ≠ none :=
        fun h => h3 (h0 _ s h)
      have h5 (s : Fin k) : ∃ (a a' : I) (c : Fin (n + 1)), (p.1 s).1 = .inl (a, c) ∧ (p.1 (π s)).1 = .inl (a', c) := by
        have h6 := h4 s
        rcases h7 : (p.1 s).1 with b | b <;> rcases h8 : (p.1 (π s)).1 with b' | b'
        · by_cases h9 : b.2 = b'.2
          · exact ⟨b.1, b'.1, b.2, rfl, by rw [h9]⟩
          · refine absurd ?_ h6
            simp only [unblockColour, toBlock, h7, h8, unblock, h9, ite_false]
        all_goals
          refine absurd ?_ h6
          simp only [unblockColour, toBlock, h7, h8, unblock]
      choose a a' c h6 h7 using h5
      have h8 (s : Fin k) : a (π s) = a' s ∧ c (π s) = c s := by
        have h9 := Sum.inl_injective ((h6 (π s)).symm.trans (h7 s))
        exact ⟨congrArg Prod.fst h9, congrArg Prod.snd h9⟩
      have h9 (s : Fin k) := p.2 s
      refine hp ⟨(⟨c, fun s => (h8 s).2, fun s hs => ?_⟩, ⟨a, fun s => ?_⟩), Subtype.ext (funext fun s =>
        Subtype.ext (h6 s).symm)⟩
      · obtain ⟨j, hj⟩ := (p.1 s).2 ((h9 s).1.trans hs)
        exact congrArg Prod.snd (Sum.inl_injective ((h6 s).symm.trans hj))
      · have h10 := h9 s
        simp only [colourTypes, h6] at h10
        exact h10
    · refine (h1 _ _ fun s => ?_).symm
      exact ite_eq_left (x.1.2.1 s).symm
  have h3 : Fintype.card D = (n + 1) ^ withoutStop (rowsOf q f i) π :=
    (Fintype.card_congr (Equiv.refl _)).trans (card_constant (rowsOf q f i) π n)
  rw [← h2, sum_snd, h3, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow]
  rfl

/-! ## The separation of the numbers of words and mesons -/

section Separation

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]

variable (f) in
/-- **The sum over the numbers `m` of words and `n` of mesons among them** of the values of the coefficients. -/
def mesonTotal (P : Parameters R) (N : A → ℕ) : (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] V ⊗[ℂ] R :=
  Finsupp.lsum ℂ fun x => (mesonWeight f P N x.1 x.2).lTensor V

/-- Multiply the part with `m` words, among them `n` mesons, by `c^(m-n) z^n`. -/
def scaleMesons {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℕ) (z : ℂ) : (ℕ × ℕ →₀ V) →ₗ[ℂ] (ℕ × ℕ →₀ V) :=
  Finsupp.lsum ℂ fun x => ((c : ℂ) ^ (x.1 - x.2) * z ^ x.2) • Finsupp.lsingle x

theorem scaleMesons_single {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℕ) (z : ℂ) (x : ℕ × ℕ) (y : V) :
    scaleMesons c z (Finsupp.single x y) = ((c : ℂ) ^ (x.1 - x.2) * z ^ x.2) • Finsupp.single x y := by
  rw [scaleMesons, Finsupp.lsum_single]
  rfl

/-- **The separation of the numbers of words and mesons.** Let `Δ x` be polynomials in the variable `ħ` and the `ν_a`
without `ν_f`, which are zero unless `x.2 ≤ x.1`. They are all zero, if the sum over `x = (m, n)` of `c^(m-n) z^n` times
the values is zero for all `c ≥ 1`, all complex `z` and `ħ ≠ 0`, and for all index sets which arise from a given one by
repeating the indices of the types `a ≠ f` in `c` blocks and by adding more of them. -/
theorem eq_zero_of_colours (P : Parameters R) (τ : I → A) (hτ : sizes τ f = 1) (Δ : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R)
    (hΔ : ∀ x, (Coeff.atOne f).toLinearMap.lTensor V (Δ x) = Δ x) (hle : ∀ x, Δ x ≠ 0 → x.2 ≤ x.1)
    (h : ∀ (n : ℕ) (z : ℂ) (K : Type) [Fintype K] (κ : K → A) (ħ : ℂ), ħ ≠ 0 →
      mesonTotal f (P.atNumber ħ) (sizes (colourTypes f τ κ n)) (scaleMesons (n + 1) z Δ) = 0) : Δ = 0 := by
  let W (ħ : ℂ) (N : A → ℕ) (x : ℕ × ℕ) : V ⊗[ℂ] R :=
    ħ ^ mesonExponent x.1 x.2 • (Coeff.loopValue f (P.atNumber ħ) N).toLinearMap.lTensor V (Δ x)
  have h' (n : ℕ) (z : ℂ) (N : A → ℕ) (ħ : ℂ) : mesonTotal f (P.atNumber ħ) N (scaleMesons (n + 1) z Δ) =
      ∑ x ∈ Δ.support, (((n + 1 : ℕ) : ℂ) ^ (x.1 - x.2) * z ^ x.2) • W ħ N x := by
    refine Eq.trans (LinearMap.congr_fun (f := (mesonTotal f (P.atNumber ħ) N).comp (scaleMesons (n + 1) z))
      (g := Finsupp.lsum ℂ fun x => (((n + 1 : ℕ) : ℂ) ^ (x.1 - x.2) * z ^ x.2) • ħ ^ mesonExponent x.1 x.2 •
        (Coeff.loopValue f (P.atNumber ħ) N).toLinearMap.lTensor V) (Finsupp.lhom_ext fun x y => ?_) Δ) rfl
    rw [LinearMap.comp_apply, scaleMesons_single, map_smul, mesonTotal, Finsupp.lsum_single, Finsupp.lsum_single]
    refine congrArg (_ • ·) ?_
    have h1 : mesonWeight f (P.atNumber ħ) N x.1 x.2 =
        ħ ^ mesonExponent x.1 x.2 • (Coeff.loopValue f (P.atNumber ħ) N).toLinearMap := LinearMap.ext fun c => by
      rw [mesonWeight_apply, LinearMap.smul_apply, Algebra.smul_def, map_pow]
      rfl
    rw [h1, LinearMap.lTensor_smul]
  let B := Δ.support.sup (fun x => x.1) + 1
  have hB {x : ℕ × ℕ} (hx : x ∈ Δ.support) : x.1 < B := Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.1) hx)
  refine Finsupp.ext fun x => ?_
  by_cases hx : x ∈ Δ.support
  swap
  · exact Finsupp.notMem_support_iff.mp hx
  refine Coeff.eq_zero_of_loopValues P (f := f) (fun a => B * sizes τ a) _ (hΔ x) fun ħ N h0 h1 h2 h3 => ?_
  -- for given numbers of indices the sum over `x` is zero for all `n < B` and all `z`
  have h4 (n : ℕ) (hn : n < B) (z : ℂ) :
      ∑ x ∈ Δ.support, (((n + 1 : ℕ) : ℂ) ^ (x.1 - x.2) * z ^ x.2) • W ħ N x = 0 := by
    let N' (a : A) : ℕ := if a = f then 0 else N a - (n + 1) * sizes τ a
    have h5 : {a | N' a ≠ Nat.card {s : Fin 0 // (Fin.elim0 s : A) = a}}.Finite := by
      have h6 (a : A) : Nat.card {s : Fin 0 // (Fin.elim0 s : A) = a} = 0 :=
        Nat.card_eq_zero.mpr (.inl ⟨fun x => x.1.elim0⟩)
      have h7 : {a | sizes τ a ≠ 0}.Finite := (Set.finite_range τ).subset fun a ha => by
        by_contra h8
        exact ha (Nat.card_eq_zero.mpr (.inl ⟨fun x => h8 ⟨x.1, x.2⟩⟩))
      refine (h2.union h7).subset fun a ha => ?_
      by_contra h8
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h8
      rw [Set.mem_ofPred_eq, h6] at ha
      refine ha ?_
      change (if a = f then 0 else N a - (n + 1) * sizes τ a) = 0
      rw [h8.1, h8.2, mul_zero, mul_zero, Nat.sub_self, ite_self]
    obtain ⟨K, _, κ, -, -, -, h6⟩ := exists_indices (Fin.elim0 : Fin 0 → A) N' (fun a =>
      (Nat.card_eq_zero.mpr (.inl ⟨fun x => x.1.elim0⟩)).trans_le (Nat.zero_le _)) h5
    have h7 : sizes (colourTypes f τ κ n) = N := funext fun a => by
      by_cases ha : a = f
      · rw [ha, sizes_flavour, hτ, h3]
      · rw [sizes_colour ha, h6]
        change _ + (if a = f then 0 else N a - (n + 1) * sizes τ a) = _
        rw [ite_eq_right ha]
        exact Nat.add_sub_cancel' ((Nat.mul_le_mul_right _ hn).trans (h1 a ha))
    have h8 := h n z K κ ħ h0
    rwa [h7, h'] at h8
  -- the powers of `z`, and then those of `n + 1`
  let Y (n m : ℕ) : V ⊗[ℂ] R := ∑ x ∈ Δ.support, if x.2 = m then ((n + 1 : ℕ) : ℂ) ^ (x.1 - x.2) • W ħ N x else 0
  have h5 (n : ℕ) (hn : n < B) (m : ℕ) (hm : m < B) : Y n m = 0 := by
    refine eq_zero_of_powers (Y n) (B := B) (fun j _ _ => ?_) hm
    rw [← h4 n hn j]
    simp only [Y, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h6 : x.2 ∈ Finset.range B := Finset.mem_range.mpr
      ((hle x (Finsupp.mem_support_iff.mp hx)).trans_lt (hB hx))
    rw [Finset.sum_eq_single_of_mem x.2 h6 fun m' _ hm' => by rw [ite_eq_right hm'.symm, smul_zero], ite_eq_left rfl,
      smul_smul, mul_comm]
  let Z (b : ℕ) : V ⊗[ℂ] R := if (b + x.2, x.2) ∈ Δ.support then W ħ N (b + x.2, x.2) else 0
  have h6 : Z (x.1 - x.2) = 0 := by
    refine eq_zero_of_powers Z (B := B) (fun j hj hj' => ?_) ((Nat.sub_le _ _).trans_lt (hB hx))
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [← h5 n (by omega) x.2 ((hle x (Finsupp.mem_support_iff.mp hx)).trans_lt (hB hx))]
    simp only [Y, Z, smul_ite, smul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun b _ => (b + x.2, x.2)) (fun b hb => ?_) (fun b _ b' _ h => ?_) (fun y hy => ?_)
      fun b _ => ?_
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
    · exact Nat.add_right_cancel (congrArg Prod.fst h)
    · obtain ⟨h7, h8⟩ := Finset.mem_filter.mp hy
      have h9 := hle y (Finsupp.mem_support_iff.mp h7)
      have h10 : (y.1 - y.2 + x.2, x.2) = y := Prod.ext (by dsimp only; omega) h8.symm
      exact ⟨y.1 - y.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (hB h7)),
        by rw [h10]; exact h7⟩, h10⟩
    · rw [Nat.add_sub_cancel]
  have h7 : (x.1 - x.2 + x.2, x.2) = x :=
    Prod.ext (Nat.sub_add_cancel (hle x (Finsupp.mem_support_iff.mp hx))) rfl
  have h8 : W ħ N x = 0 := by
    have h9 : Z (x.1 - x.2) = W ħ N (x.1 - x.2 + x.2, x.2) := ite_eq_left (by rw [h7]; exact hx)
    rw [← h6, h9, h7]
  exact (smul_eq_zero.mp h8).resolve_left (pow_ne_zero _ h0)

end Separation

end HTProof.Uniform
end
