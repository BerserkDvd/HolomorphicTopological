module

public import HTProof.Uniform.Eta
public import HTProof.Uniform.Singlets

/-!
# The values of interactions with fields without indices

Layer F, for statement M8 of `SPEC.md`, section 8. Let `o` be the type of the fields without indices, the singlets, and
let `κ` be an even parameter. An interaction in words with coefficients in the polynomials in `ħ²` and the `ν_a` has a
value for every finite set of indices with one index of the type `o` (`singletValue`). A product of `b` closed words
and `n` singlets gets the factor `κ^(2b+n-2)`, that is, `κ²` for every trace, `κ` for every singlet and `1/κ²` in front,
and `ħ²`, `ν_a` and `ν_o` have the values `κ⁴`, `κ² N_a` and `1` (`singletValue_product`).

The value separates the terms with different numbers of words and of singlets (`sortedWords`). For letters with a
permutation it is `singletValue_traceClass`. The value of the bracket of products of words is the sum over all indices
of the brackets of the words in the entries of the matrices, with the loop parameter `κ²` (`singletValue_bracket`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## The number of certain letters -/

section Count

variable {I : Type} (odd : I → Bool) (S : I → Prop)

/-- Multiply every letter in the set `S` by a variable. -/
def countLetters : Str odd →ₐ[ℂ] Polynomial (Str odd) :=
  Strings.lift odd (fun w => Polynomial.X ^ w.countP S * Polynomial.C (word odd w))
    (fun u v => by
      have h (a b : ℕ) (x y : Str odd) : (Polynomial.X ^ a * Polynomial.C x) * (Polynomial.X ^ b * Polynomial.C y) =
          Polynomial.X ^ (a + b) * Polynomial.C (x * y) := by
        rw [mul_assoc, ← mul_assoc (Polynomial.C x), ← Polynomial.X_pow_mul_C, mul_assoc, ← mul_assoc, ← pow_add,
          Polynomial.C_mul]
      rw [h, h, word_comm, ← Polynomial.smul_C, mul_smul_comm, add_comm])
    (isCyclic_iff.mpr fun i u => by
      rw [isCyclic_iff.mp (word_cyclic odd), ← Polynomial.smul_C, mul_smul_comm, List.countP_append, List.countP_cons,
        List.countP_cons, List.countP_nil, zero_add])

theorem countLetters_word (w : List I) :
    countLetters odd S (word odd w) = Polynomial.X ^ w.countP S * Polynomial.C (word odd w) := lift_word _ _ _ _ _

/-- A sum over given words does not change if one of them is appended to another one. -/
theorem sum_update {M : Type} [AddCommMonoid M] (F : List I → M) (hF : ∀ u v, F (u ++ v) = F u + F v) {r : ℕ}
    (w : Fin r → List I) (s : Fin r) (v : List I) :
    ∑ x, F (Function.update w s (w s ++ v) x) = (∑ x, F (w x)) + F v := by
  have h (x) : F (Function.update w s (w s ++ v) x) = F (w x) + if x = s then F v else 0 := by
    by_cases hx : x = s
    · subst hx
      rw [Function.update_self, hF, ite_eq_left rfl]
    · rw [Function.update_of_ne hx, ite_eq_right hx, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem countLetters_cycleProduct {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    countLetters odd S (cycleProduct odd π w) =
      Polynomial.X ^ (∑ s, (w s).countP S) * Polynomial.C (cycleProduct odd π w) := by
  induction r with
  | zero => rw [cycleProduct, map_one, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul, map_one]
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, map_mul, countLetters_word, ih, Polynomial.C_mul, Fin.sum_univ_succ, pow_add,
        mul_assoc, ← mul_assoc (Polynomial.C _), ← Polynomial.X_pow_mul_C, mul_assoc, mul_assoc]
      rfl
    · have h := sum_update (fun w : List I => w.countP S) (fun u v => List.countP_append) (Fin.tail w) (e.symm u) (w 0)
      have h1 : ∑ s, (w s).countP S = (∑ s, (Fin.tail w s).countP S) + (w 0).countP S :=
        (Fin.sum_univ_succ _).trans (add_comm _ _)
      rw [cycleProduct_succ, map_smul, ih, ← Polynomial.smul_C, mul_smul_comm, h, h1]

theorem countLetters_wordProduct (L : List (List I)) : countLetters odd S (wordProduct odd L) =
    Polynomial.X ^ (L.map fun w => w.countP S).sum * Polynomial.C (wordProduct odd L) := by
  induction L with
  | nil => rw [wordProduct_nil, map_one, List.map_nil, List.sum_nil, pow_zero, one_mul, map_one]
  | cons w L ih =>
    rw [wordProduct_cons, map_mul, countLetters_word, ih, List.map_cons, List.sum_cons, Polynomial.C_mul, pow_add,
      mul_assoc, ← mul_assoc (Polynomial.C _), ← Polynomial.X_pow_mul_C, mul_assoc, mul_assoc]

end Count

/-! ## The value -/

variable {ι A I ν : Type} {odd : ι → Bool} {q : Types ι A} {τ : I → A} {H T : ℕ} (o : A)

variable (q) in
/-- The number of singlets: every letter of the type `o` is multiplied by a variable. -/
def countSinglets (odd : ι → Bool) (H : ℕ) : Words odd H →ₐ[ℂ] Polynomial (Words odd H) :=
  countLetters (letterOdd odd H) fun j => q.src j.1 = o

variable {o}

theorem countSinglets_derivative (a : Fin H) (x : Words odd H) (n : ℕ) :
    (countSinglets q o odd H (derivative odd a x)).coeff n =
      derivative odd a ((countSinglets q o odd H x).coeff n) := by
  induction x using str_induction generalizing n with
  | scalar z =>
    rw [derivative_scalar, map_zero, Polynomial.coeff_zero, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.coeff_C]
    split_ifs
    · rw [derivative_scalar]
    · rw [map_zero]
  | add x y hx hy => rw [map_add, map_add, Polynomial.coeff_add, hx, hy, map_add, Polynomial.coeff_add, map_add]
  | cons w x ih =>
    let m := w.countP fun j => q.src j.1 = o
    have h : countSinglets q o odd H (derivedWord odd a w) = Polynomial.X ^ m * Polynomial.C (derivedWord odd a w) := by
      have h1 := cuts_map (countSinglets q o odd H).toLinearMap
        (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w
      have h2 := cuts_map ((LinearMap.mulLeft ℂ (Polynomial.X ^ m)).comp
        (Polynomial.CAlgHom (R := ℂ) (A := Words odd H)).toLinearMap)
          (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w
      refine h1.trans (Eq.trans ?_ h2.symm)
      refine cuts_congr fun x j y hw => (countLetters_word _ _ _).trans ?_
      have h3 : (x ++ stepLetter a j :: y).countP (fun j => q.src j.1 = o) = m := by
        simp only [m, hw, List.countP_append, List.countP_cons]
        rfl
      rw [h3]
      rfl
    have h' : countSinglets q o odd H (word _ w) = Polynomial.X ^ m * Polynomial.C (word _ w) :=
      countLetters_word _ _ _
    have h4 (z : Words odd H) (p : Polynomial (Words odd H)) : (Polynomial.X ^ m * Polynomial.C z * p).coeff n =
        if m ≤ n then z * p.coeff (n - m) else 0 := by
      rw [mul_assoc, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul]
    rw [derivative_mul, map_add, map_mul, map_mul, map_mul, derivative_word, h, h', Polynomial.coeff_add, h4, h4, h4]
    split_ifs
    · rw [ih, derivative_mul, derivative_word]
    · rw [add_zero, map_zero]

theorem countSinglets_traces {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (P : Jets (Fin k) H) :
    countSinglets q o odd H (traces odd H i π P) =
      Polynomial.X ^ singlets o (q.src ∘ i) * Polynomial.C (traces odd H i π P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.C_add, mul_add]
  | monomial n c =>
    have h : ∑ s, ([(i s, fun a => n (s, a))] : List (Jet ι H)).countP (fun j => q.src j.1 = o) =
        singlets o (q.src ∘ i) := by
      rw [singlets, Finset.card_filter]
      exact Finset.sum_congr rfl fun s _ => by simp [List.countP_cons]
    rw [traces_monomial, map_smul, traceMonomial, countSinglets, countLetters_cycleProduct, h, ← Polynomial.smul_C,
      mul_smul_comm]

section Sorted

variable (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I] {M : Type} [AddCommGroup M] [Module ℂ M]
  (Φ : ℕ → ℕ → In F.odd H →ₗ[ℂ] M)

variable (o) in
/-- **The terms of a combination of products of words, sorted by the numbers of words and singlets.** The products
with `m` words, among them `n` singlets, are evaluated in the matrices and mapped by `Φ m n`. -/
def sortedWords : Words odd H →ₗ[ℂ] M :=
  (Polynomial.lsum fun m => (Polynomial.lsum fun n => (Φ m n).comp
    (F.localClass.comp (evaluate e).toLinearMap)).comp (countSinglets q o odd H).toLinearMap).comp
      (countWords (letterOdd odd H)).toLinearMap

theorem sortedWords_of_count {x : Words odd H} {m n : ℕ}
    (h : countWords _ x = Polynomial.X ^ m * Polynomial.C x)
    (h' : countSinglets q o odd H x = Polynomial.X ^ n * Polynomial.C x) :
    sortedWords o F e Φ x = Φ m n (F.localClass (evaluate e x)) := by
  rw [sortedWords, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, Polynomial.X_pow_mul_C,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp),
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, h', Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

theorem sortedWords_derivative (a : Fin H) (x : Words odd H) : sortedWords o F e Φ (derivative odd a x) = 0 := by
  rw [sortedWords, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [countWords_derivative, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [countSinglets_derivative, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    evaluate_derivative, F.localClass_derivative, map_zero]

/-- A linear map of the values. -/
theorem map_sortedWords {M' : Type} [AddCommGroup M'] [Module ℂ M'] (u : M →ₗ[ℂ] M') (x : Words odd H) :
    u (sortedWords o F e Φ x) = sortedWords o F e (fun m n => u.comp (Φ m n)) x := by
  rw [sortedWords, sortedWords, LinearMap.comp_apply, LinearMap.comp_apply, Polynomial.lsum_apply,
    Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Polynomial.lsum_apply, Polynomial.lsum_apply, Polynomial.sum_def,
    Polynomial.sum_def, map_sum]
  rfl

end Sorted

section Value

variable (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I] {R : Type} [Ring R] [Algebra ℂ R]
  (κ : Subalgebra.center ℂ R) (N : A → ℕ)

variable (o) in
/-- An interaction with the value of the coefficient for the exponent `j`. -/
def atExponent (j : ℕ) : In F.odd H →ₗ[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  (LinearMap.lcomp ℂ _ (singletWeight κ N o j)) ∘ₗ TensorProduct.mk ℂ (In F.odd H) R

theorem atExponent_apply (j : ℕ) (y : In F.odd H) (c : Coeff A R) :
    atExponent o F κ N j y c = y ⊗ₜ[ℂ] singletWeight κ N o j c := rfl

variable (o) in
/-- The value of a combination of products of words. The products with `m` words, among them `n` singlets, get the value
of the coefficient for the exponent `2m - n`. -/
abbrev singletWords : Words odd H →ₗ[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  sortedWords (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) o F e fun m n => atExponent o F κ N (2 * m - n)

variable (o) in
/-- **The value of an interaction in words with fields without indices**, for the indices `I`, for the numbers `N a` of
the indices of the types `a ≠ o`, and for the even parameter `κ`. The coefficients are polynomials in `ħ²` and the
`ν_a`. -/
def singletValue : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  TensorProduct.lift (liftClasses (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) (singletWords o F e κ N)
    (sortedWords_derivative F e _))

theorem singletValue_tmul (x : Words odd H) (c : Coeff A R) :
    singletValue o F e κ N (wordClass odd H x ⊗ₜ[ℂ] c) = singletWords o F e κ N x c := rfl

theorem singletWords_apply (x : Words odd H) (c : Coeff A R) : singletWords o F e κ N x c =
    sortedWords o F e (fun m n => (TensorProduct.mk ℂ (In F.odd H) R).flip (singletWeight κ N o (2 * m - n) c)) x :=
  map_sortedWords (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) F e (fun m n => atExponent o F κ N (2 * m - n))
    (LinearMap.applyₗ c) x

/-- The value depends only on the coefficients at `ν_o = 1`. -/
theorem singletValue_atOne (y : Classes odd H ⊗[ℂ] Coeff A R) :
    singletValue o F e κ N ((Coeff.atOne o).toLinearMap.lTensor _ y) = singletValue o F e κ N y := by
  refine LinearMap.congr_fun (f := singletValue o F e κ N ∘ₗ (Coeff.atOne o).toLinearMap.lTensor _)
    (TensorProduct.ext' fun x c => ?_) y
  obtain ⟨x, rfl⟩ : ∃ y, wordClass odd H y = x := Submodule.mkQ_surjective _ x
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, singletValue_tmul, singletValue_tmul, AlgHom.toLinearMap_apply,
    singletWords_apply, singletWords_apply]
  simp only [singletWeight_atOne]

/-- **The value for letters with a permutation** is a sum over the indices. -/
theorem singletValue_traceClass {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (K : JetClass k H)
    (C : Coeff A R) : singletValue o F e κ N (traceClass odd H i π K ⊗ₜ[ℂ] C) = traceSum i π fun y =>
      F.realizeClass (e.name ∘ y) K ⊗ₜ[ℂ] singletWeight κ N o (exponent o (q.src ∘ i) π) C := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [traceClass_apply, singletValue_tmul, sortedWords_of_count F e _ (countWords_traces i π Q)
    (countSinglets_traces i π Q), evaluate_traces F e h, map_sum, map_sum, LinearMap.sum_apply, traceSum_closed h]
  rfl

/-- The value of a product of words with a coefficient. -/
theorem singletValue_words (L : List (List (Jet ι H))) (c : Coeff A R) :
    singletValue o F e κ N (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) =
      F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
        singletWeight κ N o (2 * L.length - (L.map fun w => w.countP fun j => q.src j.1 = o).sum) c := by
  rw [singletValue_tmul, sortedWords_of_count F e _ (countWords_wordProduct _ L) (countLetters_wordProduct _ _ L),
    atExponent_apply, wordProduct, map_list_prod, List.map_map]
  congr 3
  exact List.map_congr_left fun w _ => evaluate_word e w

/-- **The formula of `SPEC.md` for the values.** Let `s₁, …, s_n` be letters of singlets, let `w₁, …, w_b` be words in
the other letters, and let `h_o = 0`. The product with the coefficient `ħ^(2g) ∏ ν_a^(h_a) r` has the value
`κ^(4g + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a) s₁ ⋯ s_n tr w₁ ⋯ tr w_b ⊗ r`. The matrix of a singlet has one entry, if there
is one index of the type `o`, and `s` stands for its trace. Let the exponent of `κ` not be negative (`hw`). This
excludes only a single singlet with `g = b = h = 0` and the empty product. -/
theorem singletValue_product (S : List (Jet ι H)) (hS : ∀ j ∈ S, q.src j.1 = o) (L : List (List (Jet ι H)))
    (hL : ∀ w ∈ L, ∀ j ∈ w, q.src j.1 ≠ o) (g : ℕ) (h : A →₀ ℕ) (h0 : h o = 0) (r : R)
    (hw : 2 ≤ 4 * g + 2 * (h.sum fun _ k => k) + 2 * L.length + S.length) :
    singletValue o F e κ N (wordClass odd H (wordProduct _ (S.map (fun j => [j]) ++ L)) ⊗ₜ[ℂ]
      ((MvPolynomial.X none ^ g * h.prod fun a k => MvPolynomial.X (some a) ^ k) ⊗ₜ[ℂ] r)) =
      F.localClass ((S.map fun j => (block e j).trace).prod *
        (L.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
          ((κ : R) ^ (4 * g + 2 * L.length + 2 * (h.sum fun _ k => k) + S.length - 2) *
            ((h.prod fun a k => N a ^ k : ℕ) * r)) := by
  have h1 : ((S.map fun j => [j]).map fun w : List (Jet ι H) => w.countP fun j => q.src j.1 = o).sum = S.length := by
    clear hw
    induction S with
    | nil => rfl
    | cons j S ih =>
      have h2 := hS j List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih fun j' hj' => hS j' (List.mem_cons_of_mem _ hj')]
      simp [h2, add_comm]
  have h2 : (L.map fun w => w.countP fun j => q.src j.1 = o).sum = 0 := List.sum_eq_zero fun m hm => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hm
    exact List.countP_eq_zero.mpr fun j hj => by simpa using hL w hw' j hj
  have h3 : 2 * (S.map (fun j => [j]) ++ L).length -
      ((S.map (fun j => [j]) ++ L).map fun w => w.countP fun j => q.src j.1 = o).sum = 2 * L.length + S.length := by
    rw [List.map_append, List.sum_append, h1, h2, List.length_append, List.length_map]
    omega
  have h4 : 4 * g + 2 * (h.sum fun _ k => k) + (2 * L.length + S.length) - 2 =
      4 * g + 2 * L.length + 2 * (h.sum fun _ k => k) + S.length - 2 := by omega
  rw [singletValue_words, h3, singletWeight_monomial _ _ _ h0 _ (by omega), h4, List.map_append, List.prod_append,
    List.map_map]
  congr 4
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, product_cons, product_nil, mul_one]

end Value

/-! ## Families of words -/

section Family

variable {R : Type} [Ring R] [Algebra ℂ R] (κ : Subalgebra.center ℂ R) (N : A → ℕ)

variable (o) in
/-- The values of the coefficients of a family of products of words. -/
def TraceFamily.singletCoeff (f : TraceFamily q H (Coeff A R)) (i : f.Index) : R :=
  singletWeight κ N o ((f.word i).exponent o) (f.coeff i)

/-- **The value of a sum of words** is the sum of the words in the entries. -/
theorem TraceFamily.singletValue_sum [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (f : TraceFamily q H (Coeff A R)) :
    singletValue o F e κ N (f.sum odd) = (f.expandWith e (f.singletCoeff o κ N)).value F := by
  rw [TraceFamily.sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (singletValue_traceClass F e κ N (f.word i).closed _ _).trans
    (traceSum_closed (f.word i).closed _)) ?_
  exact (Fintype.sum_sigma fun x : Σ i, Typed τ (q.src ∘ (f.word i).label) =>
    F.wordClass ((f.word x.1).entry e x.2) ⊗ₜ[ℂ] f.singletCoeff o κ N x.1).symm

variable (o) in
/-- **The families for fields without indices.** Every singlet is a word of its own, and the coefficient of a single
singlet without other words has no constant term. -/
def TraceFamily.Singlet (f : TraceFamily q H (Coeff A R)) : Prop :=
  ∀ i, (f.word i).Alone o ∧ Allowed o ((f.word i).exponent o) (f.coeff i)

end Family

/-! ## The bracket -/

section Bracket

variable {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι H T} (ε : ℂ) [Fintype I] {F : PairingData ν H T}
  (e : Names q τ G.odd F.odd) (he : e.Respects) (hq : Opposite q G) (hs : SingletType q o) (hτ : sizes τ o = 1)
  (κ : Subalgebra.center ℂ R) (hd : 0 < H + T)
include he hq hs hτ

/-- **The value of the bracket** is the sum over all indices of the brackets of the words in the entries of the
matrices. The loop parameter of these is `ε κ²`. -/
theorem singletValue_bracket {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (hx : ∀ v, (x v).Alone o) (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) :
    singletValue o F e κ (sizes τ) (bracket G ε x t c) = ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label),
      F.wordBracket hd (fun v => (x v).entry e (r v)) t
        (fun v => singletWeight κ (sizes τ) o ((x v).exponent o) (c v)) (ε • (κ : R) ^ 2) := by
  rw [sum_wordBracket ε x t e he hq ((κ : R) ^ 2) hd, bracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : G.output (labels (lists x)) ε p (tensorJets (jets (lists x))) = 0
  · rw [bracketTerm, h0, map_zero, zero_tmul, map_zero]
    exact (Finset.sum_eq_zero fun y _ => (congrArg (· ⊗ₜ[ℂ] _) (map_zero _)).trans (zero_tmul _ _)).symm
  have h1 := h0
  rw [output_shape] at h1
  have ho (d) (hd : d ∈ p.val) := hq _ _ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_smul h1) d hd)
  obtain ⟨⟨hp, hL, -⟩, hcl⟩ := output_ne_zero hq x p h0
  rw [bracketTerm, singletValue_traceClass F e κ _ hcl]
  refine congrArg (traceSum _ _) (funext fun y => congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  exact (weight_singlets p hx hs ho hτ (hL.connected hd (Finset.card_pos.mpr hp)) κ _ t hc).symm

/-- The value of the sum over the graphs is the vector field for the words in the entries of the matrices. -/
theorem TraceFamily.singletValue_eta (f : TraceFamily q H (Coeff A R)) (hf : f.Singlet o) (N : ℕ) :
    singletValue o F e κ (sizes τ) (f.eta G ε N) = F.finiteEta hd (ε • (κ : R) ^ 2)
      (f.expandWith e (f.singletCoeff o κ (sizes τ))).word (f.expandWith e (f.singletCoeff o κ (sizes τ))).parity
        (f.expandWith e (f.singletCoeff o κ (sizes τ))).coeff N := by
  rw [TraceFamily.eta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) ?_
  exact Eq.trans (Finset.sum_congr rfl fun u _ => singletValue_bracket ε e he hq hs hτ κ hd (f.word ∘ u) (f.parity ∘ u)
    (f.coeff ∘ u) (fun v => (hf (u v)).1) fun v => (hf (u v)).2)
    (sum_tuples (S := fun i => Typed τ (q.src ∘ (f.word i).label)) fun u =>
      F.wordBracket hd ((f.expandWith e (f.singletCoeff o κ (sizes τ))).word ∘ u)
        ((f.expandWith e (f.singletCoeff o κ (sizes τ))).parity ∘ u)
          ((f.expandWith e (f.singletCoeff o κ (sizes τ))).coeff ∘ u) (ε • (κ : R) ^ 2)).symm

end Bracket

end HTProof.Uniform
end
