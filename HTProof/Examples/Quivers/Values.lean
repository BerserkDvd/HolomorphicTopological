module

public import HTProof.Examples.Quivers.Potentials
public import HTProof.Uniform.LetterCounts

/-!
# The coupling of a quiver gauge theory and its anomaly in words

Layer D, for the examples of section 8 of `SPEC.md`. The notation is that of `Traces.lean` and `Entries.lean`. With an
even parameter `x` in the ideal and a superpotential `W` the uniform coupling is

  `(∑_γ [b_γ c_γ c_γ] + ∑_i ([b_i c_(s i) X_i] - [b_i X_i c_(t i)]) + W) ⊗ x`   (`coupling`),

without the terms in which the ghosts belong to a flavour node. For given sizes the value of the first terms is the
density of the gauge theory of the matrices (`value_gaugeTerms`).

The anomaly at one loop in words is

  `1/(H+1)! ∑_k (-1)^k binom(H+1, k) (∑_γ Y_k(γ, γ) - ∑_i Y_k(s i, t i))`   (`anomaly`).

Here `Y_k(c, d)` is the sum over the permutations `π` of the directions, with the sign of `π`, of the product of the
word of the first `k` letters of `∂_(π 0) c, …, ∂_(π (H-1)) c, c` with the ghosts of the node `c`, and of the word of
the other letters with the ghosts of the node `d` (`pairWords`). The empty word of the node `c` is `ν_c`. A word which
is not empty is zero at a flavour node (`nodeWord`). The value of such a product is `ħ` times the product of the traces
(`value_nodeWords`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Examples.GaugeTheory (parity polynomial density)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

variable {Γ F μ : Type} (a : Types μ (Γ ⊕ F)) {H T : ℕ}

/-! ## The coupling -/

section Coupling

theorem par_ghost (γ : Γ) (u : Fin H → ℕ) : Point.par (letterOdd (free Γ μ H T).odd H) (ghostLetter γ u) = 1 := rfl

theorem par_field (i : μ) : Point.par (letterOdd (free Γ μ H T).odd H) (fieldLetter i) = 0 := rfl

theorem sign_ghostMomentum (hd : 0 < H + T) (γ : Γ) :
    (-1 : ℂ) ^ Point.par (letterOdd (free Γ μ H T).odd H) (ghostMomentumLetter γ) = (-1) ^ (H + T) := by
  change (-1 : ℂ) ^ (true ^^ decide (Odd (H + T - 1))).toNat = _
  obtain ⟨n, hn⟩ : ∃ n, H + T = n + 1 := ⟨H + T - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with h | h
  · simp [Nat.not_odd_iff_even.mpr h, h.neg_one_pow, pow_succ]
  · simp [h, h.neg_one_pow, pow_succ]

theorem sign_fieldMomentum (hd : 0 < H + T) (i : μ) :
    (-1 : ℂ) ^ (Point.par (letterOdd (free Γ μ H T).odd H) (fieldMomentumLetter i) + 1) = (-1) ^ (H + T) := by
  change (-1 : ℂ) ^ ((false ^^ decide (Odd (H + T - 1))).toNat + 1) = _
  obtain ⟨n, hn⟩ : ∃ n, H + T = n + 1 := ⟨H + T - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with h | h
  · simp [Nat.not_odd_iff_even.mpr h, h.neg_one_pow, pow_succ]
  · simp [h, h.neg_one_pow, pow_succ]

/-- A path of arrows gives a path of matter fields. -/
theorem path_fields {c d : Γ ⊕ F} {w : List μ} (h : a.IsPath c w d) :
    (letterTypes (types a) H).IsPath c (w.map fieldLetter) d := by
  induction w generalizing c with
  | nil => exact h
  | cons i w ih => exact ⟨h.1, ih h.2⟩

theorem deg_fields (w : List μ) : deg (letterOdd (free Γ μ H T).odd H) (w.map fieldLetter) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons, deg_cons, ih, par_field]

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- A product of closed words with at most `n` letters of the kind `K` and an even coefficient is a uniform interaction.
-/
theorem words_few {ι A : Type} {odd : ι → Bool} {q : Types ι A} {free K : ι → Prop} {n d : ℕ}
    {L : List (List (Jet ι H))} (h0 : L ≠ []) (h1 : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (hd : (-1 : ℂ) ^ (L.map (deg (letterOdd odd H))).sum = (-1) ^ d)
    (hn : (L.map fun w => w.countP fun j => K j.1).sum ≤ n) (f : MvPolynomial (Option A) ℂ) {x : R}
    (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] f) ∈ fewCouplings odd q H P free K n d := by
  rw [withParameter_tmul]
  exact Uniform.words_few h0 h1 hd hn (Coeff.tmul_mem_ideal P _ hx) (by rw [Coeff.parity_tmul, he])

/-- A product of closed words with an even coefficient is a uniform interaction. -/
theorem words_mem {ι A : Type} {odd : ι → Bool} {q : Types ι A} {free : ι → Prop} {d : ℕ} {L : List (List (Jet ι H))}
    (h0 : L ≠ []) (h1 : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (hd : (-1 : ℂ) ^ (L.map (deg (letterOdd odd H))).sum = (-1) ^ d) (f : MvPolynomial (Option A) ℂ) {x : R}
    (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] f) ∈ couplings odd q H P free d :=
  fewCouplings_le (words_few (K := fun _ => False) h0 h1 hd le_rfl f hx he)

/-- A field is a momentum. -/
abbrev IsMomentum {α : Type} (i : α ⊕ α) : Prop := i.isRight = true

/-- The superpotentials are uniform interactions without momenta. -/
theorem potential_few {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a H T) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x W ∈
      fewCouplings (free Γ μ H T).odd (types a) H P (fun _ => False) IsMomentum 0 (H + T) := by
  induction hW using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul z u _ hu => rw [map_smul]; exact Submodule.smul_mem _ z hu
  | mem u hu =>
    obtain ⟨hH, L, f, h0, h1, rfl⟩ := hu
    refine words_few (by simpa using h0) ?_ ?_ ?_ f hx he
    · simp only [List.mem_map]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h2, c, h3⟩ := h1 w hw
      exact ⟨by simpa using h2, c, path_fields a h3⟩
    · rw [List.sum_eq_zero, pow_zero, hH.neg_one_pow]
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact deg_fields w
    · refine (List.sum_eq_zero fun n hn => ?_).le
      simp only [List.mem_map] at hn
      obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hn
      rw [List.countP_eq_zero]
      simp [IsMomentum]

variable [Fintype Γ] [Fintype μ]

variable (T) in
/-- **The terms with ghosts**: `[b_γ c_γ c_γ]` for each gauge node, and `[b_i c X_i] - [b_i X_i c]` for each arrow, with
the ghosts of its two nodes. At a flavour node there is no ghost. -/
def gaugeTerms : Classes (free Γ μ H T).odd H :=
  ∑ γ : Γ, wordsClass Γ μ T [[ghostMomentumLetter γ, ghostLetter γ 0, ghostLetter γ 0]] +
    ∑ i, (Sum.elim (fun γ => wordsClass Γ μ T [[fieldMomentumLetter i, ghostLetter γ 0, fieldLetter i]])
        (fun _ => 0) (a.src i) -
      Sum.elim (fun γ => wordsClass Γ μ T [[fieldMomentumLetter i, fieldLetter i, ghostLetter γ 0]])
        (fun _ => 0) (a.tgt i))

/-- The terms with ghosts are combinations of single closed words of the parity `H + T` with at most one momentum. -/
theorem gaugeTerms_mem (hd : 0 < H + T) {S : Submodule ℂ (Classes (free Γ μ H T).odd H)}
    (h : ∀ w : List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H), (letterTypes (types a) H).IsClosed w →
      (-1 : ℂ) ^ deg (letterOdd (free Γ μ H T).odd H) w = (-1) ^ (H + T) →
        w.countP (fun j => IsMomentum j.1) ≤ 1 → wordsClass Γ μ T [w] ∈ S) : gaugeTerms a T ∈ S := by
  refine add_mem (Submodule.sum_mem _ fun γ _ => h _ ?_ ?_ (by simp [IsMomentum, List.countP_cons]))
    (Submodule.sum_mem _ fun i _ => sub_mem ?_ ?_)
  · exact ⟨List.cons_ne_nil _ _, .inl γ, rfl, rfl, rfl, rfl⟩
  · rw [deg_cons, pow_add, sign_ghostMomentum hd]
    norm_num [deg_cons, par_ghost]
  · rcases hs : a.src i with γ | f
    · exact h _ ⟨List.cons_ne_nil _ _, a.tgt i, rfl, hs.symm, hs, rfl⟩ (sign_fieldMomentum hd i)
        (by simp [IsMomentum, List.countP_cons])
    · exact zero_mem _
  · rcases hs : a.tgt i with γ | f
    · exact h _ ⟨List.cons_ne_nil _ _, a.tgt i, rfl, rfl, hs.symm, hs.symm⟩ (sign_fieldMomentum hd i)
        (by simp [IsMomentum, List.countP_cons])
    · exact zero_mem _

/-- The terms with ghosts are uniform interactions with one momentum. -/
theorem gaugeTerms_few (hd : 0 < H + T) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (gaugeTerms a T ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈
      fewCouplings (free Γ μ H T).odd (types a) H P (fun _ => False) IsMomentum 1 (H + T) := by
  let S := fewCouplings (free Γ μ H T).odd (types a) H P (fun _ => False) IsMomentum 1 (H + T)
  refine gaugeTerms_mem a hd (S := S.comap ((withParameter x).comp
    ((TensorProduct.mk ℂ _ (MvPolynomial (Option (Γ ⊕ F)) ℂ)).flip 1))) fun w h1 h2 h3 => ?_
  change withParameter x (wordsClass Γ μ T [w] ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ)) ∈ S
  exact words_few (List.cons_ne_nil _ _) (by simpa using h1) (by simpa using h2) (by simpa using h3) 1 hx he

/-- The coupling of a quiver gauge theory has at most one momentum in each term. -/
theorem coupling_few (hd : 0 < H + T) {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a H T) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (gaugeTerms a T ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) + W) ∈
      fewCouplings (free Γ μ H T).odd (types a) H P (fun _ => False) IsMomentum 1 (H + T) := by
  rw [map_add]
  exact add_mem (gaugeTerms_few a hd hx he) (fewCouplings_mono (Nat.zero_le 1) (potential_few a hW hx he))

/-- **The uniform coupling of a quiver gauge theory** on `ℂ^H × ℝ^T` with the superpotential `W`, times an even
parameter `x`. -/
def coupling (P : Parameters R) (hd : 0 < H + T) {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a H T) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    Space (types a) (free Γ μ H T) P (H + T) :=
  ⟨withParameter x (gaugeTerms a T ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) + W),
    fewCouplings_le (coupling_few a hd hW hx he)⟩

variable {I : Type} [Fintype I] {τ : I → Γ ⊕ F}

omit [Fintype Γ] [Fintype μ] in
/-- The value of one word with the coefficient one. -/
theorem value_one (P : Parameters R) (ħ : ℂ) (w : List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H)) (x : R) :
    value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ)
      (withParameter x (wordsClass Γ μ T [w] ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) =
        (Entries (Indices τ) a H T).localClass (Strings.product (block (names a H T τ)) w).trace ⊗ₜ[ℂ] x := by
  rw [withParameter_tmul, value_words, value_number, map_one, one_smul]
  simp

omit [Fintype Γ] [Fintype μ] [Fintype I] in
theorem ghostMatrix_flavour {c : Γ ⊕ F} {f : F} (h : c = .inr f) (u : Fin H → ℕ) :
    ghostMatrix (K := Indices τ) (T := T) a u c = 0 := by
  subst h
  rfl

omit [Fintype Γ] [Fintype μ] in
/-- The value of the term in which the ghosts act on the rows of a matter field. -/
theorem value_rows (P : Parameters R) (ħ : ℂ) (x : R) (i : μ) (c : Γ ⊕ F) (hc : a.src i = c) :
    value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ) (withParameter x
      ((Sum.elim (fun γ => wordsClass Γ μ T [[fieldMomentumLetter i, ghostLetter γ 0, fieldLetter i]]) (fun _ => 0) c)
        ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) = (Entries (Indices τ) a H T).localClass
          (fieldMomentum (K := Indices τ) i *
            (ghostMatrix (K := Indices τ) a 0 (a.src i) * fieldMatrix i)).trace ⊗ₜ[ℂ] x := by
  rcases c with γ | f
  · rw [Sum.elim_inl, value_one, trace_three (τ := τ) _ _ _ _ (a := a.tgt i) (b := a.src i) (c := a.src i) rfl rfl
      hc.symm, block_fieldMomentum, block_ghost hc, block_field]
  · rw [Sum.elim_inr, zero_tmul, map_zero, map_zero, ghostMatrix_flavour a hc, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, map_zero, zero_tmul]

omit [Fintype Γ] [Fintype μ] in
/-- The value of the term in which the ghosts act on the columns of a matter field. -/
theorem value_columns (P : Parameters R) (ħ : ℂ) (x : R) (i : μ) (c : Γ ⊕ F) (hc : a.tgt i = c) :
    value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ) (withParameter x
      ((Sum.elim (fun γ => wordsClass Γ μ T [[fieldMomentumLetter i, fieldLetter i, ghostLetter γ 0]]) (fun _ => 0) c)
        ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) = (Entries (Indices τ) a H T).localClass
          (fieldMomentum (K := Indices τ) i *
            (fieldMatrix i * ghostMatrix (K := Indices τ) a 0 (a.tgt i))).trace ⊗ₜ[ℂ] x := by
  rcases c with γ | f
  · rw [Sum.elim_inl, value_one, trace_three (τ := τ) _ _ _ _ (a := a.tgt i) (b := a.src i) (c := a.tgt i) rfl rfl rfl,
      block_fieldMomentum, block_ghost hc, block_field]
  · rw [Sum.elim_inr, zero_tmul, map_zero, map_zero, ghostMatrix_flavour a hc, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.trace_zero, map_zero, zero_tmul]

/-- **The value of the terms with ghosts** is the density of the gauge theory of the matrices. -/
theorem value_gaugeTerms (P : Parameters R) (ħ : ℂ) (x : R) :
    value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ)
      (withParameter x (gaugeTerms a T ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ))) =
        (Entries (Indices τ) a H T).localClass
          (density (H := H) (T := T) (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) 0) ⊗ₜ[ℂ] x := by
  rw [density_eq, add_zero, gaugeTerms, add_tmul, sum_tmul, sum_tmul]
  simp only [map_add, map_sum, map_sub, sub_tmul, add_tmul, sum_tmul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun γ _ => ?_) (Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· - ·) ?_ ?_)
  · rw [value_one, trace_three (τ := τ) _ _ _ _ (a := .inl γ) (b := .inl γ) (c := .inl γ) rfl rfl rfl,
      block_ghostMomentum, block_ghost rfl]
  · exact value_rows a P ħ x i _ rfl
  · exact value_columns a P ħ x i _ rfl

end Coupling

/-! ## The anomaly -/

section Anomaly

variable (Γ F μ) in
/-- **The word of the ghosts at a node** with the given derivatives. The empty word is the variable `ν_c`. At a flavour
node there are no ghosts, and every other word is zero. -/
def nodeWord (l : List (Fin H → ℕ)) (c : Γ ⊕ F) :
    Words (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  if l = [] then 1 ⊗ₜ[ℂ] MvPolynomial.X (some c)
  else Sum.elim (fun γ => word _ (l.map (ghostLetter γ)) ⊗ₜ[ℂ] 1) (fun _ => 0) c

variable (Γ F μ H) in
/-- **The product of two words of ghosts**: the sum over the permutations `π` of the directions, with the sign of `π`,
of the product of a word at the node `c` with `k` letters and a word at the node `d` with `H + 1 - k` letters. The
letters are `∂_(π 0) c, …, ∂_(π (H-1)) c, c` in this order. -/
def pairWords (k : ℕ) (c d : Γ ⊕ F) : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  (wordClass (free Γ μ H 0).odd H).rTensor _ (∑ π : Perm (Fin H), ((Perm.sign π : ℤ) : ℂ) •
    (nodeWord Γ F μ ((List.ofFn (gradientOrders π)).take k) c *
      nodeWord Γ F μ ((List.ofFn (gradientOrders π)).drop k) d))

/-- **The anomaly of a quiver gauge theory in words.** The ghosts of a gauge node count like an arrow from this node to
itself with the opposite sign. -/
def anomaly [Fintype Γ] [Fintype μ] : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  ((H + 1).factorial : ℂ)⁻¹ • ∑ k ∈ Finset.range (H + 2), ((-1) ^ k * (H + 1).choose k : ℂ) •
    (∑ γ : Γ, pairWords Γ F μ H k (.inl γ) (.inl γ) - ∑ i, pairWords Γ F μ H k (a.src i) (a.tgt i))

variable {I : Type} [Fintype I] {τ : I → Γ ⊕ F} {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- The value of one word times the variable `ν_c` is the trace times `ħ N_c`. -/
theorem value_empty (ħ : ℂ) (x : R) (w : List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H)) (c : Γ ⊕ F) :
    value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ)
      (withParameter x (wordsClass Γ μ 0 [w] ⊗ₜ[ℂ] (MvPolynomial.X (some c) : MvPolynomial (Option (Γ ⊕ F)) ℂ))) =
        (Fintype.card (Indices τ c) : ℂ) • (Entries (Indices τ) a H 0).localClass
          (Strings.product (block (names a H 0 τ)) w).trace ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x) := by
  have h1 : sizes τ c = Fintype.card (Indices τ c) := Nat.card_eq_fintype_card
  rw [withParameter_tmul, value_words, value_number, MvPolynomial.eval_X, ← tmul_smul, ← Algebra.smul_def, smul_smul]
  simp [h1]

/-- The value of the product of two words, if at least one is not empty. -/
theorem value_nodeWords (ħ : ℂ) (x : R) {l l' : List (Fin H → ℕ)} (h : l ≠ [] ∨ l' ≠ []) (c d : Γ ⊕ F) :
    value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ) (withParameter x
      ((wordClass (free Γ μ H 0).odd H).rTensor _ (nodeWord Γ F μ l c * nodeWord Γ F μ l' d))) =
        (Entries (Indices τ) a H 0).localClass ((l.map fun u => ghostMatrix (K := Indices τ) a u c).prod.trace *
          (l'.map fun u => ghostMatrix (K := Indices τ) a u d).prod.trace) ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x) := by
  have h1 (w : List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H)) :
      wordClass (free Γ μ H 0).odd H (word _ w) = wordsClass Γ μ 0 [w] := by
    rw [wordsClass, wordProduct_cons, wordProduct_nil, mul_one]
  have h2 {c : Γ ⊕ F} {f : F} (hc : c = .inr f) {l : List (Fin H → ℕ)} (hl : l ≠ []) :
      (l.map fun u => ghostMatrix (K := Indices τ) (T := 0) a u c).prod.trace = 0 := by
    obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [List.map_cons, List.prod_cons, ghostMatrix_flavour a hc, Matrix.zero_mul, Matrix.trace_zero]
  have h3 (n : ℕ) (y : Alg (Entries (Indices τ) a H 0).odd H) : (Entries (Indices τ) a H 0).localClass (n * y) =
      (n : ℂ) • (Entries (Indices τ) a H 0).localClass y := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, map_smul]
  have h4 (n : ℕ) (y : Alg (Entries (Indices τ) a H 0).odd H) : y * n = n * y := (Nat.cast_commute n y).symm.eq
  by_cases hl : l = []
  · have hl' : l' ≠ [] := h.resolve_left (not_not.mpr hl)
    subst hl
    rw [nodeWord, nodeWord, ite_eq_left rfl, ite_eq_right hl', List.map_nil, List.prod_nil, Matrix.trace_one]
    rcases d with γ | f
    · rw [Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, h1, value_empty,
        trace_ghosts γ hl', h3, smul_tmul']
    · rw [Sum.elim_inr, mul_zero, map_zero, map_zero, map_zero, h2 rfl hl', mul_zero, map_zero, zero_tmul]
  · by_cases hl' : l' = []
    · subst hl'
      rw [nodeWord, nodeWord, ite_eq_right hl, ite_eq_left rfl, List.map_nil, List.prod_nil, Matrix.trace_one, h4]
      rcases c with γ | f
      · rw [Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, h1,
          value_empty, trace_ghosts γ hl, h3, smul_tmul']
      · rw [Sum.elim_inr, zero_mul, map_zero, map_zero, map_zero, h2 rfl hl, mul_zero, map_zero, zero_tmul]
    · rw [nodeWord, nodeWord, ite_eq_right hl, ite_eq_right hl']
      rcases c with γ | f
      · rcases d with γ' | f
        · rw [Sum.elim_inl, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
            show wordClass (free Γ μ H 0).odd H (word _ (l.map (ghostLetter γ)) * word _ (l'.map (ghostLetter γ'))) =
              wordsClass Γ μ 0 [l.map (ghostLetter γ), l'.map (ghostLetter γ')] by
                rw [wordsClass, wordProduct_cons, wordProduct_cons, wordProduct_nil, mul_one],
            withParameter_tmul, value_words, value_number, map_one, one_smul]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons,
            List.length_nil, trace_ghosts γ hl, trace_ghosts γ' hl']
          rw [zero_add, Nat.add_sub_cancel, pow_one]
          rfl
        · rw [Sum.elim_inr, mul_zero, map_zero, map_zero, map_zero, h2 rfl hl', mul_zero, map_zero, zero_tmul]
      · rw [Sum.elim_inr, zero_mul, map_zero, map_zero, map_zero, h2 rfl hl, zero_mul, map_zero, zero_tmul]

end Anomaly

end HTProof.Uniform.Quiver
end
