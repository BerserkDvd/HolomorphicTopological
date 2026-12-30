module

public import HTProof.Analysis.SeriesCoefficients
public import HTProof.Strings.Faithful
public import HTProof.Strings.Parts

/-!
# Power series in cyclic words

For section 8 of `SPEC.md`. `Series odd` is the algebra `𝒪` of the power
series in the variables `Φ_w`, one for every cyclic word `w`. For a finite alphabet only finitely
many products of these variables have `e` factors and `r` letters in total. So a power series is a
family of polynomials, one for all `e` and `r`. They are the coefficients of `h ^ e * s ^ r` in a
series in two auxiliary variables, and `Φ_w` is `h * s ^ |w|` times the word `w` (`phi`).

The value of a power series for matrices of size `n` is a power series in `ħ = h` and in the entries
of the matrices (`Series.value`). A power series `f(a)` in the entries is written as `f(s a)`, a
power series in `s` whose coefficients are polynomials. The value of `Φ_w` is `ħ tr w(s a)`.

The operators `V = Series.splitting κ` and `Δ = Series.joining κ` are extended to power series. `V`
is a derivation (`Series.splitting_mul`), and `Δ` is of second order (`Series.bracket_mul`). On the
values `V + ħ² Δ` is the operator `(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})` (`Series.value_operator`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open DoubleSeries (term h s ofTerms const coeffwise coeffwiseHom ext_term term_ofTerms term_mul
  term_const mul_h mul_s mul_h_mul mul_s_mul shift_mul mul_shift h_cancel s_cancel)
open Point (par contract)
open scoped Classical

variable {I : Type} (odd : I → Bool)

/-! ## The algebra -/

/-- The coefficient of `h ^ e * s ^ r` is a combination of products of `e` cyclic words with `r`
letters in total. -/
def series : Subalgebra ℂ (DoubleSeries (Str odd)) where
  carrier := {x | ∀ e r, term e r x ∈ part odd e r}
  mul_mem' hx hy e r := by
    rw [term_mul]
    refine Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq => ?_
    rw [← Finset.mem_antidiagonal.mp hp, ← Finset.mem_antidiagonal.mp hq]
    exact mul_mem_part (hx _ _) (hy _ _)
  add_mem' hx hy e r := by
    rw [map_add]
    exact add_mem (hx e r) (hy e r)
  algebraMap_mem' z e r := by
    rw [DoubleSeries.algebraMap_const, term_const]
    split
    · rename_i H
      rw [H.1, H.2]
      exact scalar_mem_part z
    · exact zero_mem _

/-- **The algebra `𝒪` of `SPEC.md`**: the power series in one variable for every cyclic word. -/
abbrev Series := series odd

/-- The variable `Φ_w` of the cyclic word `w`. -/
def phi (w : List I) : Series odd :=
  ⟨ofTerms fun e r => if e = 1 ∧ r = w.length then word odd w else 0, fun e r => by
    rw [term_ofTerms]
    split
    · rename_i H
      rw [H.1, H.2]
      exact word_mem_part w
    · exact zero_mem _⟩

theorem term_phi (w : List I) (e r : ℕ) : term e r (phi odd w : DoubleSeries (Str odd)) =
    if e = 1 ∧ r = w.length then word odd w else 0 :=
  term_ofTerms (fun e r => if e = 1 ∧ r = w.length then word odd w else 0) e r

namespace Series

variable {odd}

theorem ext_terms {x y : Series odd} (H : ∀ e r, term e r x.1 = term e r y.1) : x = y :=
  Subtype.ext (ext_term H)

/-- Multiply every word by the sign of its parity, `k` times. -/
def twist (odd : I → Bool) (k : ℕ) : Series odd →ₐ[ℂ] Series odd :=
  ((coeffwiseHom (Strings.twist odd k)).comp (series odd).val).codRestrict (series odd)
    fun x e r => by
      rw [AlgHom.comp_apply, DoubleSeries.term_coeffwiseHom]
      exact twist_part k (x.2 e r)

theorem coe_twist (k : ℕ) (x : Series odd) : (twist odd k x : DoubleSeries (Str odd)) =
    coeffwise (Strings.twist odd k).toLinearMap x.1 := by
  refine ext_term fun e r => ?_
  rw [DoubleSeries.term_coeffwise]
  exact DoubleSeries.term_coeffwiseHom _ _ _ _

/-- The series of parity `k`. -/
def Hom (k : ℕ) (x : Series odd) : Prop := ∀ e r, Strings.Hom odd k (term e r x.1)

/-! ## The operators -/

variable (κ : Kernel odd)

/-- The coefficients of `V x`. -/
def splitTerms (x : DoubleSeries (Str odd)) : ℕ → ℕ → Str odd
  | 0, _ => 0
  | e + 1, r => Strings.splitting κ (term e (r + 2) x)

/-- **The operator `V`**, which splits a word in two. -/
def splitting : Series odd →ₗ[ℂ] Series odd where
  toFun x := ⟨ofTerms (splitTerms κ x.1), fun e r => by
      rw [term_ofTerms]
      match e with
      | 0 => exact zero_mem _
      | e + 1 => exact splitting_lowered κ (x.2 e (r + 2))⟩
  map_add' x y := ext_terms fun e r => by
    change _ = term e r (_ + _)
    rw [map_add, term_ofTerms, term_ofTerms, term_ofTerms]
    match e with
    | 0 => exact (add_zero 0).symm
    | e + 1 => exact (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
  map_smul' c x := ext_terms fun e r => by
    change _ = term e r (c • _)
    rw [DoubleSeries.term_smul, term_ofTerms, term_ofTerms]
    match e with
    | 0 => exact (smul_zero c).symm
    | e + 1 => exact (congrArg _ (DoubleSeries.term_smul _ _ _ _)).trans (map_smul _ _ _)

theorem term_splitting_zero (r : ℕ) (x : Series odd) : term 0 r (splitting κ x).1 = 0 :=
  term_ofTerms (splitTerms κ x.1) 0 r

theorem term_splitting (e r : ℕ) (x : Series odd) :
    term (e + 1) r (splitting κ x).1 = Strings.splitting κ (term e (r + 2) x.1) :=
  term_ofTerms (splitTerms κ x.1) (e + 1) r

/-- **The operator `Δ`**, which joins two words. -/
def joining : Series odd →ₗ[ℂ] Series odd where
  toFun x := ⟨ofTerms fun e r => Strings.joining κ (term (e + 1) (r + 2) x.1), fun e r => by
      rw [term_ofTerms]
      exact joining_lowered κ (x.2 (e + 1) (r + 2))⟩
  map_add' x y := ext_terms fun e r => by
    change _ = term e r (_ + _)
    rw [map_add, term_ofTerms, term_ofTerms, term_ofTerms]
    exact (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
  map_smul' c x := ext_terms fun e r => by
    change _ = term e r (c • _)
    rw [DoubleSeries.term_smul, term_ofTerms, term_ofTerms]
    exact (congrArg _ (DoubleSeries.term_smul _ _ _ _)).trans (map_smul _ _ _)

theorem term_joining (e r : ℕ) (x : Series odd) :
    term e r (joining κ x).1 = Strings.joining κ (term (e + 1) (r + 2) x.1) :=
  term_ofTerms (fun e r => Strings.joining κ (term (e + 1) (r + 2) x.1)) e r

/-- `V` in terms of its action on the coefficients. -/
theorem s_splitting (x : Series odd) :
    s * (s * (splitting κ x).1) = h * coeffwise (Strings.splitting κ) x.1 := by
  refine ext_term fun e r => ?_
  match e, r with
  | e, 0 =>
    rw [DoubleSeries.term_s_mul_zero]
    match e with
    | 0 => rw [DoubleSeries.term_h_mul_zero]
    | e + 1 =>
      rw [DoubleSeries.term_h_mul, DoubleSeries.term_coeffwise]
      exact (lowered_eq_zero (splitting_lowered κ (x.2 e 0)) (by omega)).symm
  | e, 1 =>
    rw [DoubleSeries.term_s_mul, DoubleSeries.term_s_mul_zero]
    match e with
    | 0 => rw [DoubleSeries.term_h_mul_zero]
    | e + 1 =>
      rw [DoubleSeries.term_h_mul, DoubleSeries.term_coeffwise]
      exact (lowered_eq_zero (splitting_lowered κ (x.2 e 1)) (by omega)).symm
  | 0, r + 2 =>
    rw [DoubleSeries.term_s_mul, DoubleSeries.term_s_mul, DoubleSeries.term_h_mul_zero,
      term_splitting_zero]
  | e + 1, r + 2 =>
    rw [DoubleSeries.term_s_mul, DoubleSeries.term_s_mul, DoubleSeries.term_h_mul,
      DoubleSeries.term_coeffwise, term_splitting]

/-- `Δ` in terms of its action on the coefficients. -/
theorem h_joining (x : Series odd) :
    h * (s * (s * (joining κ x).1)) = coeffwise (Strings.joining κ) x.1 := by
  refine ext_term fun e r => ?_
  rw [DoubleSeries.term_coeffwise]
  match e, r with
  | 0, r => rw [DoubleSeries.term_h_mul_zero, joining_zero κ (x.2 0 r)]
  | e + 1, 0 =>
    rw [DoubleSeries.term_h_mul, DoubleSeries.term_s_mul_zero]
    exact (lowered_eq_zero (joining_lowered κ (x.2 (e + 1) 0)) (by omega)).symm
  | e + 1, 1 =>
    rw [DoubleSeries.term_h_mul, DoubleSeries.term_s_mul, DoubleSeries.term_s_mul_zero]
    exact (lowered_eq_zero (joining_lowered κ (x.2 (e + 1) 1)) (by omega)).symm
  | e + 1, r + 2 =>
    rw [DoubleSeries.term_h_mul, DoubleSeries.term_s_mul, DoubleSeries.term_s_mul, term_joining]

/-- **`V` is a derivation.** -/
theorem splitting_mul (x y : Series odd) :
    splitting κ (x * y) = splitting κ x * y + twist odd 1 x * splitting κ y := by
  refine Subtype.ext (s_cancel (s_cancel ?_))
  change _ = s * (s * ((splitting κ x).1 * y.1 + (twist odd 1 x).1 * (splitting κ y).1))
  have hx := s_splitting κ x
  have hy := s_splitting κ y
  rw [s_splitting, mul_add, mul_add, ← mul_assoc s _ y.1, ← mul_assoc s _ y.1, hx,
    ← mul_s_mul (twist odd 1 x).1, ← mul_s_mul (twist odd 1 x).1, hy, mul_h_mul, mul_assoc,
    ← mul_add, coe_twist]
  refine congrArg (h * ·) (DoubleSeries.coeffwise_mul _ _ _ _ _ _ fun e r e' r' => ?_)
  exact Strings.splitting_mul κ _ _

/-- The failure of `Δ` to be a derivation: the bracket `{x, y}` of `SPEC.md`. -/
def bracket (x y : Series odd) : Series odd :=
  joining κ (x * y) - joining κ x * y - twist odd 1 x * joining κ y

theorem joining_mul (x y : Series odd) : joining κ (x * y) =
    joining κ x * y + twist odd 1 x * joining κ y + bracket κ x y := by
  rw [bracket]
  abel

/-- The bracket of the coefficients. -/
def coeffBracket (f g : DoubleSeries (Str odd)) : DoubleSeries (Str odd) :=
  coeffwise (Strings.joining κ) (f * g) - coeffwise (Strings.joining κ) f * g -
    coeffwise (Strings.twist odd 1).toLinearMap f * coeffwise (Strings.joining κ) g

theorem h_bracket (x y : Series odd) :
    h * (s * (s * (bracket κ x y).1)) = coeffBracket κ x.1 y.1 := by
  have hx := h_joining κ x
  have hy := h_joining κ y
  have hxy := h_joining κ (x * y)
  change h * (s * (s * ((joining κ (x * y)).1 - (joining κ x).1 * y.1 -
    (twist odd 1 x).1 * (joining κ y).1))) = coeffwise (Strings.joining κ) (x * y).1 - _ - _
  rw [← hx, ← hy, ← hxy, ← coe_twist]
  simp only [mul_sub]
  rw [shift_mul, ← mul_shift]

theorem coeffBracket_const (a : Str odd) (g : DoubleSeries (Str odd)) (e r : ℕ) :
    term e r (coeffBracket κ (const a) g) = Strings.bracket κ a (term e r g) := by
  rw [coeffBracket, map_sub, map_sub, DoubleSeries.coeffwise_const, DoubleSeries.coeffwise_const]
  simp only [DoubleSeries.term_coeffwise, DoubleSeries.term_const_mul]
  rfl

theorem coeffBracket_mul (f : DoubleSeries (Str odd)) {l : ℕ} {g : DoubleSeries (Str odd)}
    (hg : ∀ e r, Strings.Hom odd l (term e r g)) (g' : DoubleSeries (Str odd)) :
    coeffBracket κ f (g * g') = coeffBracket κ f g * g' + (-1 : ℂ) ^ l •
      (g * coeffBracket κ (coeffwise (Strings.twist odd l).toLinearMap f) g') := by
  refine sub_eq_zero.mp (DoubleSeries.doubleSeries_eq_zero (E := fun f =>
    coeffBracket κ f (g * g') - (coeffBracket κ f g * g' + (-1 : ℂ) ^ l •
      (g * coeffBracket κ (coeffwise (Strings.twist odd l).toLinearMap f) g')))
    (fun f f' => ?_) (fun f => ?_) (fun f => ?_) (fun a => ?_) f)
  · simp only [coeffBracket, map_add, add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub]
    abel
  · simp only [coeffBracket, DoubleSeries.coeffwise_h, mul_assoc, mul_sub, sub_mul, mul_add,
      mul_h_mul, mul_smul_comm, smul_sub]
  · simp only [coeffBracket, DoubleSeries.coeffwise_s, mul_assoc, mul_sub, sub_mul, mul_add,
      mul_s_mul, mul_smul_comm, smul_sub]
  · rw [sub_eq_zero, DoubleSeries.coeffwise_const]
    refine ext_term fun e r => ?_
    rw [coeffBracket_const, map_add, DoubleSeries.term_smul, term_mul, term_mul, term_mul]
    simp only [coeffBracket_const, bracket_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    exact Strings.bracket_mul κ a (hg _ _) _

/-- **`Δ` is an operator of second order**: the bracket is a derivation. The sign is the one for an
element `y` of parity `l` which passes `x` and the odd bracket. -/
theorem bracket_mul (x : Series odd) {l : ℕ} {y : Series odd} (hy : Hom l y) (z : Series odd) :
    bracket κ x (y * z) =
      bracket κ x y * z + (-1 : ℂ) ^ l • (y * bracket κ (twist odd l x) z) := by
  refine Subtype.ext (s_cancel (s_cancel (h_cancel ?_)))
  have h₃ := coeffBracket_mul κ x.1 hy z.1
  rw [← h_bracket κ x y, ← coe_twist, ← h_bracket κ (twist odd l x) z] at h₃
  have h₄ : h * (s * (s * (bracket κ x (y * z)).1)) = h * (s * (s * ((bracket κ x y).1 * z.1 +
      (-1 : ℂ) ^ l • (y.1 * (bracket κ (twist odd l x) z).1)))) := by
    refine (h_bracket κ x (y * z)).trans (h₃.trans ?_)
    simp only [mul_add, mul_smul_comm]
    rw [shift_mul, ← mul_shift]
  exact h₄

/-! ## The operators on the variables -/

theorem coe_phi (w : List I) : (phi odd w).1 = DoubleSeries.single ℂ 1 w.length (word odd w) :=
  ext_term fun e r => by rw [term_phi, DoubleSeries.term_single]

/-- The derivation `V` replaces `Φ_w` by the sum of the products `Φ_x Φ_y` for the ways to remove
two letters of `w`. -/
theorem splitting_phi (w : List I) : splitting κ (phi odd w) = split κ (phi odd) w := by
  refine Subtype.ext (s_cancel (s_cancel ?_))
  have h₀ : (split κ (phi odd) w).1 = split κ (fun w => (phi odd w).1) w :=
    split_map κ (series odd).val _ w
  have h₁ := around_map odd (LinearMap.mulLeft ℂ s ∘ₗ LinearMap.mulLeft ℂ s)
    (splitFirst κ fun w => (phi odd w).1) w
  have h₂ := around_map odd (DoubleSeries.single ℂ 2 w.length) (splitFirst κ (word odd)) w
  have h₃ : around odd ((LinearMap.mulLeft ℂ s ∘ₗ LinearMap.mulLeft ℂ s) ∘
      splitFirst κ fun w => (phi odd w).1) w =
        around odd (DoubleSeries.single ℂ 2 w.length ∘ splitFirst κ (word odd)) w := by
    refine around_congr_length odd fun a ha => ?_
    match a with
    | [] =>
      rw [Function.comp_apply, Function.comp_apply, splitFirst, splitFirst, map_zero, map_zero]
    | i :: u =>
      rw [Function.comp_apply, Function.comp_apply, splitFirst, splitFirst, cuts_map, cuts_map]
      refine cuts_congr fun x j y hu => ?_
      rw [map_smul, map_smul, coe_phi, coe_phi, DoubleSeries.single_mul]
      refine congrArg _ ?_
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        DoubleSeries.s_mul_single, DoubleSeries.s_mul_single, ← ha, hu]
      congr 2
      simp only [List.length_cons, List.length_append]
      omega
  rw [s_splitting, coe_phi, DoubleSeries.coeffwise_single, DoubleSeries.h_mul_single,
    Strings.splitting_word, h₀, split, split, map_smul, ← h₂, ← h₃, h₁]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_smul_comm]

/-- `Δ` is zero on a single variable. -/
theorem joining_phi (w : List I) : joining κ (phi odd w) = 0 := by
  refine Subtype.ext (s_cancel (s_cancel (h_cancel ?_)))
  rw [h_joining, coe_phi, DoubleSeries.coeffwise_single, Strings.joining_word, map_zero]
  simp

/-- `Δ` replaces `Φ_w Φ_w'` by the sum of the variables `Φ_u` for the ways to remove a letter from
each of the two words and to join what remains. -/
theorem joining_phi_phi (w w' : List I) :
    joining κ (phi odd w * phi odd w') = join κ (phi odd) w w' := by
  refine Subtype.ext (s_cancel (s_cancel (h_cancel ?_)))
  have h₀ : (join κ (phi odd) w w').1 = join κ (fun w => (phi odd w).1) w w' :=
    join_map κ (series odd).val.toLinearMap _ w w'
  let T : DoubleSeries (Str odd) →ₗ[ℂ] DoubleSeries (Str odd) :=
    LinearMap.mulLeft ℂ h ∘ₗ LinearMap.mulLeft ℂ s ∘ₗ LinearMap.mulLeft ℂ s
  have h₁ : T (join κ (fun w => (phi odd w).1) w w') =
      DoubleSeries.single ℂ 2 (w.length + w'.length) (join κ (word odd) w w') := by
    rw [join_map, join_map]
    refine around_congr_length odd fun a ha => around_congr_length odd fun b hb => ?_
    match a, b with
    | [], _ => rw [joinFirst, joinFirst]
    | _ :: _, [] => rw [joinFirst, joinFirst]
    | i :: u, j :: v =>
      rw [joinFirst, joinFirst, Function.comp_apply, Function.comp_apply, coe_phi]
      refine congrArg _ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, DoubleSeries.s_mul_single,
        DoubleSeries.s_mul_single, DoubleSeries.h_mul_single, ← ha, ← hb]
      congr 2
      simp only [List.length_cons, List.length_append]
      omega
  have h₂ : (phi odd w * phi odd w').1 =
      DoubleSeries.single ℂ 2 (w.length + w'.length) (word odd w * word odd w') := by
    change (phi odd w).1 * (phi odd w').1 = _
    rw [coe_phi, coe_phi, DoubleSeries.single_mul]
  rw [h_joining, h₂, DoubleSeries.coeffwise_single, Strings.joining_words, h₀]
  exact h₁.symm

/-! ## The values on matrices -/

variable (n : Type) [Fintype n]

/-- **The value of a power series in cyclic words for matrices of size `n`.** It is a power series
in `ħ = h` and in the entries of the matrices `s a^i`. -/
def value : Series odd →ₐ[ℂ] DoubleSeries (Entries odd n) :=
  (coeffwiseHom (Strings.value odd n 1)).comp (series odd).val

theorem term_value (e r : ℕ) (x : Series odd) :
    term e r (value n x) = Strings.value odd n 1 (term e r x.1) :=
  DoubleSeries.term_coeffwiseHom _ _ _ _

/-- The matrix `s a^i`. -/
def scaledLetters (odd : I → Bool) (i : I) : Matrix n n (DoubleSeries (Entries odd n)) :=
  (letters odd n i).map fun a => s * const a

theorem product_scaled (w : List I) (p q : n) : product (scaledLetters n odd) w p q =
    DoubleSeries.single ℂ 0 w.length (product (letters odd n) w p q) := by
  induction w generalizing p with
  | nil =>
    rw [product_nil, product_nil, List.length_nil, DoubleSeries.single_zero, Matrix.one_apply,
      Matrix.one_apply]
    split
    · exact (map_one const).symm
    · exact (map_zero const).symm
  | cons i w ih =>
    rw [product_cons, product_cons, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih, scaledLetters, Matrix.map_apply, mul_assoc, DoubleSeries.const_mul_single,
      DoubleSeries.s_mul_single, List.length_cons]

/-- **The value of `Φ_w` is `ħ tr w(s a)`.** -/
theorem value_phi (w : List I) :
    value n (phi odd w) = h * (product (scaledLetters n odd) w).trace := by
  have H : (product (scaledLetters n odd) w).trace =
      DoubleSeries.single ℂ 0 w.length (trace odd n w) := by
    rw [trace, Matrix.trace, Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun p _ => product_scaled n w p p
  rw [H, DoubleSeries.h_mul_single, value, AlgHom.comp_apply, Subalgebra.coe_val, coe_phi,
    DoubleSeries.coeffwiseHom_single, value_word, one_smul]

/-- The value of the variable of the empty word is `λ = ħ n`. -/
theorem value_phi_nil :
    value n (phi odd []) = h * (Fintype.card n : DoubleSeries (Entries odd n)) := by
  rw [value_phi, product_nil, Matrix.trace_one]

variable [Fintype I]

/-- The operator `(1/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})` on the power series in the entries. It lowers
the degree in the entries, which is the power of `s`, by two. -/
def contraction : DoubleSeries (Entries odd n) →ₗ[ℂ] DoubleSeries (Entries odd n) where
  toFun f := ofTerms fun e r => contract (entryOdd odd n) (entryKernel κ n) (term e (r + 2) f)
  map_add' f g := ext_term fun e r => by simp only [term_ofTerms, map_add]
  map_smul' c f := ext_term fun e r => by
    simp only [term_ofTerms, DoubleSeries.term_smul, map_smul, RingHom.id_apply]

theorem term_contraction (e r : ℕ) (f : DoubleSeries (Entries odd n)) : term e r
    (contraction κ n f) = contract (entryOdd odd n) (entryKernel κ n) (term e (r + 2) f) :=
  term_ofTerms (fun e r => contract (entryOdd odd n) (entryKernel κ n) (term e (r + 2) f)) e r

theorem contraction_h (f : DoubleSeries (Entries odd n)) :
    contraction κ n (h * f) = h * contraction κ n f := by
  refine ext_term fun e r => ?_
  rw [term_contraction]
  match e with
  | 0 => rw [DoubleSeries.term_h_mul_zero, DoubleSeries.term_h_mul_zero, map_zero]
  | e + 1 => rw [DoubleSeries.term_h_mul, DoubleSeries.term_h_mul, term_contraction]

theorem contraction_sq (f : DoubleSeries (Entries odd n)) :
    contraction κ n (contraction κ n f) = 0 := by
  refine ext_term fun e r => ?_
  rw [term_contraction, term_contraction, contract_sq (entryKernel_parity κ), map_zero]

/-- **For matrices of every size `V + ħ² Δ` is the operator
`(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})`.** -/
theorem value_operator (x : Series odd) :
    value n (splitting κ x) + h ^ 2 * value n (joining κ x) = h * contraction κ n (value n x) := by
  have key (y : Str odd) : Strings.value odd n 1 (Strings.splitting κ y) +
      Strings.value odd n 1 (Strings.joining κ y) =
        contract (entryOdd odd n) (entryKernel κ n) (Strings.value odd n 1 y) := by
    have H := Strings.value_operator (n := n) κ 1 y
    rwa [one_pow, one_smul, one_smul, map_add] at H
  refine ext_term fun e r => ?_
  rw [map_add, pow_two, mul_assoc]
  match e with
  | 0 =>
    rw [DoubleSeries.term_h_mul_zero, DoubleSeries.term_h_mul_zero, term_value,
      term_splitting_zero, map_zero, add_zero]
  | 1 =>
    rw [DoubleSeries.term_h_mul, DoubleSeries.term_h_mul, DoubleSeries.term_h_mul_zero, term_value,
      term_splitting, term_contraction, term_value, ← key, joining_zero κ (x.2 0 (r + 2)), map_zero]
  | e + 2 =>
    rw [DoubleSeries.term_h_mul, DoubleSeries.term_h_mul, DoubleSeries.term_h_mul, term_value,
      term_value, term_splitting, term_joining, term_contraction, term_value, ← key]

end Series

end HTProof.Strings
end
