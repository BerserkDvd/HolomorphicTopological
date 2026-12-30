module

public import HTProof.Fields.LoopPolynomial
public import HTProof.Fields.WordFamily
public import HTProof.Uniform.Coefficients
public import HTProof.Uniform.Matrices
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# The values of interactions in words

Layer F, for section 8 of `SPEC.md`. An interaction in words with coefficients in the polynomials in `ħ²` and the `ν_a`
has a value for every finite set of indices and every loop parameter `ħ` (`value`). A product of `b` words gets the
factor `ħ^(b-1)`, that is, `ħ` for every trace and `1/ħ` in front, and the variables have the values `ħ²` and `ħ N_a`:

  `ev(w₁ ⋯ w_b ⊗ ħ^(2g) ν^h r) = tr w₁ ⋯ tr w_b ⊗ ħ^(b-1) ħ^(2g) (ħ N)^h r`   (`value_words`).

Interactions are given by letters with a permutation, the next letter of each word (`TraceWord`), and finite sums of
these with coefficients by `TraceFamily`. The value of such a sum is a sum of words in the entries of the matrices
(`TraceFamily.expand`, `value_sum`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Pairing.LoopPolynomial (times)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## The number of words -/

section Count

variable {I : Type} (odd : I → Bool)

/-- Multiply every word by a variable. -/
def countWords : Str odd →ₐ[ℂ] Polynomial (Str odd) :=
  Strings.lift odd (fun w => Polynomial.X * Polynomial.C (word odd w))
    (fun u v => by
      have h (x y : Str odd) : (Polynomial.X * Polynomial.C x) * (Polynomial.X * Polynomial.C y) =
          Polynomial.X ^ 2 * Polynomial.C (x * y) := by
        rw [mul_assoc, ← mul_assoc (Polynomial.C x), ← Polynomial.X_mul_C, mul_assoc, ← mul_assoc, ← pow_two,
          Polynomial.C_mul]
      rw [h, h, word_comm, ← Polynomial.smul_C, mul_smul_comm])
    (isCyclic_iff.mpr fun i u => by
      rw [isCyclic_iff.mp (word_cyclic odd), ← Polynomial.smul_C, mul_smul_comm])

theorem countWords_word (w : List I) : countWords odd (word odd w) = Polynomial.X * Polynomial.C (word odd w) :=
  lift_word _ _ _ _ _

theorem countWords_cycleProduct {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    countWords odd (cycleProduct odd π w) = Polynomial.X ^ cycleCount π * Polynomial.C (cycleProduct odd π w) := by
  induction r with
  | zero => rw [cycleProduct, cycleCount, map_one, pow_zero, one_mul, map_one]
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, cycleCount_fixed, map_mul, countWords_word, ih, Polynomial.C_mul, pow_succ',
        mul_assoc, ← mul_assoc (Polynomial.C _), ← Polynomial.X_pow_mul_C, mul_assoc, mul_assoc]
    · rw [cycleProduct_succ, cycleCount_succ, map_smul, ih, ← Polynomial.smul_C, mul_smul_comm]

theorem countWords_wordProduct (L : List (List I)) :
    countWords odd (wordProduct odd L) = Polynomial.X ^ L.length * Polynomial.C (wordProduct odd L) := by
  induction L with
  | nil => rw [wordProduct_nil, map_one, List.length_nil, pow_zero, one_mul, map_one]
  | cons w L ih =>
    rw [wordProduct_cons, map_mul, countWords_word, ih, List.length_cons, Polynomial.C_mul, pow_succ',
      mul_assoc, ← mul_assoc (Polynomial.C _), ← Polynomial.X_pow_mul_C, mul_assoc, mul_assoc]

variable {odd} {M R : Type} [AddCommGroup M] [Module ℂ M] [Ring R] [Algebra ℂ R]

/-- A linear map of the words, with the factor `ħ^(b-1)` for a product of `b` words. -/
def withLoops (f : Str odd →ₗ[ℂ] M) (ħ : R) : Str odd →ₗ[ℂ] M ⊗[ℂ] R :=
  (Polynomial.lsum fun n => ((TensorProduct.mk ℂ M R).flip (ħ ^ (n - 1))).comp f).comp (countWords odd).toLinearMap

theorem withLoops_of_count (f : Str odd →ₗ[ℂ] M) (ħ : R) {x : Str odd} {b : ℕ}
    (h : countWords odd x = Polynomial.X ^ b * Polynomial.C x) : withLoops f ħ x = f x ⊗ₜ[ℂ] (ħ ^ (b - 1)) := by
  rw [withLoops, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, Polynomial.X_pow_mul_C,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

end Count

/-! ## Interactions -/

variable {ι A I ν : Type} {odd : ι → Bool} {q : Types ι A} {τ : I → A} {H T : ℕ} (F : PairingData ν H T)
  (e : Names q τ odd F.odd) [Fintype I] {R : Type} [Ring R] [Algebra ℂ R]

theorem countWords_derivative (a : Fin H) (x : Words odd H) (n : ℕ) :
    (countWords _ (derivative odd a x)).coeff n = derivative odd a ((countWords _ x).coeff n) := by
  induction x using str_induction generalizing n with
  | scalar z =>
    rw [derivative_scalar, map_zero, Polynomial.coeff_zero, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.coeff_C]
    split_ifs
    · rw [derivative_scalar]
    · rw [map_zero]
  | add x y hx hy => rw [map_add, map_add, Polynomial.coeff_add, hx, hy, map_add, Polynomial.coeff_add, map_add]
  | cons w x ih =>
    have h : countWords _ (derivedWord odd a w) = Polynomial.X * Polynomial.C (derivedWord odd a w) := by
      have h1 := cuts_map (countWords (letterOdd odd H)).toLinearMap
        (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w
      have h2 := cuts_map ((LinearMap.mulLeft ℂ Polynomial.X).comp
        (Polynomial.CAlgHom (R := ℂ) (A := Words odd H)).toLinearMap)
          (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact cuts_congr fun x j y _ => countWords_word _ _
    rw [derivative_mul, map_add, map_mul, map_mul, map_mul, derivative_word, h, countWords_word,
      Polynomial.coeff_add, mul_assoc, mul_assoc, mul_assoc]
    cases n with
    | zero => rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, add_zero,
      map_zero]
    | succ n =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ih, derivative_mul, derivative_word]

/-- The value of a class of words for the loop parameter `ħ`, with the factor `ħ^(b-1)` for a product of `b` words. -/
def classValue (ħ : R) : Classes odd H →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  liftClasses (withLoops (F.localClass.comp (evaluate e).toLinearMap) ħ) fun a x => by
    rw [withLoops, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply, Polynomial.sum_def]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [countWords_derivative, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      evaluate_derivative, F.localClass_derivative, map_zero]

theorem classValue_wordProduct (ħ : R) (L : List (List (Jet ι H))) :
    classValue F e ħ (wordClass odd H (wordProduct _ L)) =
      F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ] (ħ ^ (L.length - 1)) := by
  rw [classValue, liftClasses_apply, withLoops_of_count _ _ (countWords_wordProduct _ L), LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, wordProduct, map_list_prod, List.map_map]
  congr 3
  exact List.map_congr_left fun w _ => evaluate_word e w

omit [Fintype I] in
theorem countWords_traces {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (P : Jets (Fin k) H) :
    countWords _ (traces odd H i π P) = Polynomial.X ^ cycleCount π * Polynomial.C (traces odd H i π P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.C_add, mul_add]
  | monomial n c =>
    rw [traces_monomial, map_smul, traceMonomial, countWords_cycleProduct, ← Polynomial.smul_C, mul_smul_comm]

/-- The value of the words along a permutation. -/
theorem classValue_traces (ħ : R) {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (P : Jets (Fin k) H) :
    classValue F e ħ (traceClass odd H i π (jetClass k H P)) = ∑ p : Typed τ (q.src ∘ i),
      F.realizeClass (e.name ∘ entries h p) (jetClass k H P) ⊗ₜ[ℂ] (ħ ^ (cycleCount π - 1)) := by
  rw [traceClass_apply, classValue, liftClasses_apply, withLoops_of_count _ _ (countWords_traces i π P),
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, evaluate_traces F e h, map_sum,
    TensorProduct.sum_tmul]
  rfl

variable (P : Parameters R)

/-- **The value of an interaction in words** with coefficients in the polynomials in `ħ²` and the `ν_a`, for the indices
`I` and the loop parameter of `P`. -/
def value : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x c => times (Coeff.value P (sizes τ) c) (classValue F e P.hbar x))
    (fun x y c => by rw [map_add, map_add]) (fun z x c => by rw [map_smul, map_smul])
    (fun x c d => by
      rw [map_add]
      generalize classValue F e P.hbar x = y
      induction y using TensorProduct.inductionOn with
      | tmul y r => simp only [LoopPolynomial.times_tmul, mul_add, tmul_add]
      | add y y' hy hy' => simp only [map_add, hy, hy']; abel)
    (fun z x c => by
      rw [map_smul]
      generalize classValue F e P.hbar x = y
      induction y using TensorProduct.inductionOn with
      | tmul y r => simp only [LoopPolynomial.times_tmul, mul_smul_comm, tmul_smul]
      | add y y' hy hy' => simp only [map_add, hy, hy', smul_add]))

theorem value_tmul (x : Classes odd H) (c : Coeff A R) :
    value F e P (x ⊗ₜ[ℂ] c) = times (Coeff.value P (sizes τ) c) (classValue F e P.hbar x) := rfl

/-- **The formula of `SPEC.md` for the values.** A product of `b` words with the coefficient `c` becomes the product of
the traces of the matrices, times `ħ^(b-1)` and the value of `c` at `ħ²` and `ν_a = ħ N_a`. -/
theorem value_words (L : List (List (Jet ι H))) (c : Coeff A R) :
    value F e P (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) =
      F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
        (P.hbar ^ (L.length - 1) * Coeff.value P (sizes τ) c) := by
  rw [value_tmul, classValue_wordProduct, LoopPolynomial.times_tmul]

/-! ## Letters with a permutation -/

/-- **A product of closed words**, as a list of letters with derivatives and a permutation, which maps every letter to
the next one of its word. -/
structure TraceWord (q : Types ι A) (H : ℕ) extends JetWord ι H where
  /-- The next letter of the word. -/
  next : Perm (Fin len)
  /-- The columns of a letter have the type of the rows of the next letter. -/
  closed : q.Closed label next

namespace TraceWord

variable (X : TraceWord q H)

variable (odd) in
/-- The interaction. -/
def class' : Classes odd H := traceClass odd H X.label X.next (jetClass _ _ (tensorJets X.jet))

/-- The number of the words. -/
def words : ℕ := cycleCount X.next

/-- The word in the entries of the matrices, for given indices. -/
def entry {o : ν → Bool} (e : Names q τ odd o) (p : Typed τ (q.src ∘ X.label)) : JetWord ν H :=
  ⟨X.len, X.pos, e.name ∘ entries X.closed p, X.jet⟩

omit [Fintype I] in
theorem degree_entry {o : ν → Bool} (e : Names q τ odd o) (p : Typed τ (q.src ∘ X.label)) :
    (X.entry e p).degree o = X.toJetWord.degree odd := by
  refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
  change o (e.name _) = true ↔ _
  rw [e.odd_eq]
  rfl

theorem value_class (c : Coeff A R) : value F e P (X.class' odd ⊗ₜ[ℂ] c) = ∑ p : Typed τ (q.src ∘ X.label),
    F.wordClass (X.entry e p) ⊗ₜ[ℂ] (P.hbar ^ (X.words - 1) * Coeff.value P (sizes τ) c) := by
  rw [value_tmul, class', classValue_traces F e _ X.closed, map_sum]
  rfl

end TraceWord

/-- **A finite family of products of closed words** with coefficients, and the parities of the coefficients. -/
structure TraceFamily (q : Types ι A) (H : ℕ) (S : Type) where
  Index : Type
  finite : Fintype Index
  word : Index → TraceWord q H
  parity : Index → ℕ
  coeff : Index → S

attribute [instance] TraceFamily.finite

namespace TraceFamily

variable (odd) in
/-- The interaction which the family presents. -/
def sum {S : Type} [AddCommGroup S] [Module ℂ S] (f : TraceFamily q H S) : Classes odd H ⊗[ℂ] S :=
  ∑ i, (f.word i).class' odd ⊗ₜ[ℂ] f.coeff i

/-- **The family of words in the entries of the matrices** with given coefficients `b`: for every word all choices of
the indices. -/
def expandWith {S R : Type} {o : ν → Bool} (f : TraceFamily q H S) (e : Names q τ odd o) (b : f.Index → R) :
    Family ν H R where
  Index := Σ i, Typed τ (q.src ∘ (f.word i).label)
  finite := inferInstance
  word x := (f.word x.1).entry e x.2
  parity x := f.parity x.1
  coeff x := b x.1

/-- **The family of words in the entries of the matrices**: for every word all choices of the indices. -/
def expand {o : ν → Bool} (f : TraceFamily q H (Coeff A R)) (e : Names q τ odd o) (P : Parameters R) :
    Family ν H R :=
  f.expandWith e fun i => P.hbar ^ ((f.word i).words - 1) * Coeff.value P (sizes τ) (f.coeff i)

/-- **The value of a sum of words** is the sum of the words in the entries. -/
theorem value_sum (f : TraceFamily q H (Coeff A R)) : value F e P (f.sum odd) = (f.expand e P).value F := by
  rw [sum, map_sum]
  simp only [TraceWord.value_class]
  exact (Fintype.sum_sigma (fun x : Σ i, Typed τ (q.src ∘ (f.word i).label) =>
    F.wordClass ((f.word x.1).entry e x.2) ⊗ₜ[ℂ]
      (P.hbar ^ ((f.word x.1).words - 1) * Coeff.value P (sizes τ) (f.coeff x.1)))).symm

end TraceFamily

end HTProof.Uniform
end
