module

public import HTProof.Fields.EtaField
public import HTProof.Uniform.Words

/-!
# Fields with values in matrices

Layer F, for section 8 of `SPEC.md`. Let every field `φ_i` have a type of index for its rows and one for its columns
(`Types ι A`), such that only fields with opposite types are paired (`Opposite`). For a finite set `I` of indices with
the types `τ : I → A` the fields of the theory `G.matrices q τ` are the entries of matrices `φ_i`. The rows of `φ_i`
are the indices of the type `src i` and the columns those of the type `tgt i`. The pairing is that of the trace of a
product of two matrices. For one type of index this is the theory of the fields with values in `𝔤𝔩_N`.

The homomorphism `evaluate` maps the algebra of cyclic words to the local operators of a theory which contains these
entries. The value of a word is the trace of the product of the matrices of its letters. The names of the entries in
the theory are given by `Names`, since on a defect they are written in another way.

* `evaluate_derivative`: the total derivative of words becomes the total derivative of local operators.
* `evaluate_traces`: the value of the words along the cycles of a permutation `π` is the sum over all functions `p` of
  the product of the entries `(φ_(i s))_(p s, p (π s))`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator MvPolynomial
open Strings.Lines (Typed)
open scoped Classical

variable {ι A I : Type} (q : Types ι A) (τ : I → A)

/-- **The entries of the matrices**: `(i, p, p')` is the entry of `φ_i` in the row `p` and the column `p'`. -/
def Entry : Type := {x : ι × I × I // τ x.2.1 = q.src x.1 ∧ τ x.2.2 = q.tgt x.1}

/-- Two fields are paired only if the rows of each have the type of the columns of the other one. -/
def Opposite {H T : ℕ} (G : PairingData ι H T) : Prop :=
  ∀ i j, G.pair i j ≠ 0 → q.src i = q.tgt j ∧ q.tgt i = q.src j

/-- **The theory of the matrix entries.** The pairing is that of the trace of a product of two matrices. -/
def _root_.HTProof.Pairing.Operator.PairingData.matrices {H T : ℕ} (G : PairingData ι H T) :
    PairingData (Entry q τ) H T where
  odd x := G.odd x.1.1
  pair x y := if x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1 then G.pair x.1.1 y.1.1 else 0
  parity x y h := G.parity _ _ fun h0 => h (by rw [h0, ite_self])

theorem matrices_compatible {H T : ℕ} {G : PairingData ι H T} (hG : G.fields.Compatible) :
    (G.matrices q τ).fields.Compatible := by
  intro x y
  change (if y.1.2.1 = x.1.2.2 ∧ y.1.2.2 = x.1.2.1 then G.pair y.1.1 x.1.1 else 0) =
    (-1 : ℂ) ^ (H + T) * exchange G.odd x.1.1 y.1.1 *
      if x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1 then G.pair x.1.1 y.1.1 else 0
  by_cases h : x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.symm, h.1.symm⟩]
    exact hG x.1.1 y.1.1
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.symm, h'.1.symm⟩, mul_zero]

variable {q τ}

/-- The entries `(φ_(i s))_(p s, p (π s))` for a function `p` with values in the indices. -/
def entries {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (p : Typed τ (q.src ∘ i)) (s : Fin k) :
    Entry q τ := ⟨(i s, p.1 s, p.1 (π s)), p.2 s, (p.2 (π s)).trans (h s).symm⟩

variable (q τ) in
/-- **Names of the entries** in a theory with the fields `ν`. -/
structure Names (odd : ι → Bool) {ν : Type} (o : ν → Bool) where
  /-- The name of an entry. -/
  name : Entry q τ → ν
  /-- Different entries have different names. -/
  injective : Function.Injective name
  /-- The entries of `φ_i` have the parity of `φ_i`. -/
  odd_eq : ∀ x, o (name x) = odd x.1.1

/-- In the theory of the matrix entries every entry is its own name. -/
def Names.self {H T : ℕ} (G : PairingData ι H T) : Names q τ G.odd (G.matrices q τ).odd :=
  ⟨id, Function.injective_id, fun _ => rfl⟩

variable {odd : ι → Bool} {ν : Type} {o : ν → Bool} (e : Names q τ odd o) {H : ℕ}

/-- The matrix of a letter. The entries whose indices do not have the right types are zero. -/
def block (j : Jet ι H) : Matrix I I (Alg o H) := .of fun p p' =>
  if h : τ p = q.src j.1 ∧ τ p' = q.tgt j.1 then jet o (e.name ⟨(j.1, p, p'), h⟩) j.2 else 0

theorem block_typed {j : Jet ι H} {p p' : I} (h : τ p = q.src j.1 ∧ τ p' = q.tgt j.1) :
    block e j p p' = jet o (e.name ⟨(j.1, p, p'), h⟩) j.2 := dite_eq_left h

theorem block_zero {j : Jet ι H} {p p' : I} (h : ¬(τ p = q.src j.1 ∧ τ p' = q.tgt j.1)) : block e j p p' = 0 :=
  dite_eq_right h

theorem block_commute (j j' : Jet ι H) (p p' r r' : I) : block e j p p' * block e j' r r' =
    exchange odd j.1 j'.1 • (block e j' r r' * block e j p p') := by
  by_cases h : τ p = q.src j.1 ∧ τ p' = q.tgt j.1
  · by_cases h' : τ r = q.src j'.1 ∧ τ r' = q.tgt j'.1
    · have h1 : o (e.name ⟨(j.1, p, p'), h⟩) = odd j.1 := e.odd_eq _
      have h2 : o (e.name ⟨(j'.1, r, r'), h'⟩) = odd j'.1 := e.odd_eq _
      rw [block_typed e h, block_typed e h', commute, exchange, exchange, h1, h2]
    · rw [block_zero e h', mul_zero, zero_mul, smul_zero]
  · rw [block_zero e h, mul_zero, zero_mul, smul_zero]

variable [Fintype I]

/-- The entries of the matrices of all letters as local operators. -/
def blocks : Strings.Entries (letterOdd odd H) I →ₐ[ℂ] Alg o H :=
  Operator.lift _ (fun x _ => block e x.1 x.2.1 x.2.2) fun x y _ _ => block_commute e x.1 y.1 _ _ _ _

/-- **The value of a cyclic word** is the trace of the product of the matrices of its letters. -/
def evaluate : Words odd H →ₐ[ℂ] Alg o H := (blocks e).comp (Strings.value (letterOdd odd H) I 1)

theorem blocks_product (w : List (Jet ι H)) (p p' : I) :
    blocks e (Strings.product (letters (letterOdd odd H) I) w p p') = Strings.product (block e) w p p' := by
  induction w generalizing p with
  | nil => rw [product_nil, product_nil, Matrix.one_apply, Matrix.one_apply, apply_ite (blocks e), map_one, map_zero]
  | cons j w ih =>
    rw [product_cons, product_cons, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, ih]
    exact congrArg (· * _) (Operator.lift_jet _ _ _ _ _)

theorem evaluate_word (w : List (Jet ι H)) : evaluate e (word _ w) = (Strings.product (block e) w).trace := by
  rw [evaluate, AlgHom.comp_apply, value_word, one_smul, trace, Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun p _ => blocks_product e w p p

/-! ## Total derivatives -/

omit [Fintype I] in
theorem derivative_block (a : Fin H) (j : Jet ι H) (p p' : I) :
    (derivatives o H).D a (block e j p p') = block e (stepLetter a j) p p' := by
  by_cases h : τ p = q.src j.1 ∧ τ p' = q.tgt j.1
  · rw [block_typed e h, block_typed e (j := stepLetter a j) h, Operator.step]
    rfl
  · rw [block_zero e h, block_zero e (j := stepLetter a j) h, map_zero]

theorem derivative_product (a : Fin H) (w : List (Jet ι H)) (p p' : I) :
    (derivatives o H).D a (Strings.product (block e) w p p') =
      cuts (fun x j y => Strings.product (block e) (x ++ stepLetter a j :: y) p p') w := by
  induction w generalizing p with
  | nil =>
    rw [product_nil, cuts_nil, Matrix.one_apply]
    split_ifs
    · rw [← map_one (algebraMap ℂ (Alg o H)), Operator.derivative_scalar]
    · rw [map_zero]
  | cons j w ih =>
    rw [product_cons, Matrix.mul_apply, map_sum, cuts_cons, List.nil_append, product_cons, Matrix.mul_apply]
    have h (x : List (Jet ι H)) (j' : Jet ι H) (y : List (Jet ι H)) :
        Strings.product (block e) (j :: x ++ stepLetter a j' :: y) p p' =
          ∑ r, block e j p r * Strings.product (block e) (x ++ stepLetter a j' :: y) r p' := by
      rw [List.cons_append, product_cons, Matrix.mul_apply]
    simp only [h, cuts_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Derivatives.leibniz, derivative_block, ih]
    exact congrArg (_ + ·) (cuts_map (LinearMap.mulLeft ℂ (block e j p r)) _ w)

/-- **The total derivatives.** -/
theorem evaluate_derivative (a : Fin H) (x : Words odd H) :
    evaluate e (derivative odd a x) = (derivatives o H).D a (evaluate e x) := by
  induction x using str_induction with
  | scalar z => rw [derivative_scalar, map_zero, AlgHom.commutes, Operator.derivative_scalar]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | cons w x ih =>
    rw [derivative_mul, map_add, map_mul, map_mul, ih, map_mul, Derivatives.leibniz, derivative_word, evaluate_word]
    refine congrArg (· * _ + _) ?_
    have h := cuts_map (evaluate e).toLinearMap (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w
    refine h.trans ?_
    simp only [AlgHom.toLinearMap_apply, evaluate_word]
    rw [Matrix.trace, map_sum]
    simp only [Matrix.trace, Matrix.diag_apply, derivative_product, cuts_sum]

/-! ## The words along a permutation -/

/-- **The value of the words along the cycles of a permutation** is the sum over the functions `p` with values in the
indices of the product of the entries `(φ_(i s))_(p s, p (π s))`, in the order of the letters. -/
theorem evaluate_traces {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) {k : ℕ} {i : Fin k → ι}
    {π : Perm (Fin k)} (h : q.Closed i π) (P : Jets (Fin k) H) : evaluate e (traces odd H i π P) =
      ∑ p : Typed τ (q.src ∘ i), (F.fields.letters (e.name ∘ entries h p)).realize P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Finset.sum_add_distrib]
  | monomial n c =>
    simp only [traces_monomial, map_smul, Letters.realize_monomial, ← Finset.smul_sum]
    refine congrArg (c • ·) ?_
    rw [traceMonomial, evaluate, AlgHom.comp_apply, value_cycleProduct, one_pow, one_smul, cycleValue_letters, map_sum]
    have h1 (p : Fin k → I) : blocks e (mono (entryOdd (letterOdd odd H) I)
        fun s => ((i s, fun a => n (s, a)), p s, p (π s))) =
          orderedProduct fun s => block e (i s, fun a => n (s, a)) (p s) (p (π s)) := by
      rw [mono, map_list_prod, List.map_ofFn, orderedProduct_ofFn]
      exact congrArg (fun l => (List.ofFn l).prod) (funext fun s => Operator.lift_jet _ _ _ _ _)
    refine Eq.trans (b := ∑ p : Fin k → I, orderedProduct fun s =>
      block e (i s, fun a => n (s, a)) (p s) (p (π s))) (Finset.sum_congr rfl fun p _ => h1 p) ?_
    refine Eq.symm (Fintype.sum_of_injective (fun p : Typed τ (q.src ∘ i) => p.1)
      (fun _ _ h => Subtype.ext h) _ _ (fun p hp => ?_) fun p => ?_)
    · -- one of the indices does not have the right type
      obtain ⟨s, hs⟩ : ∃ s, τ (p s) ≠ q.src (i s) := by
        by_contra h2
        push Not at h2
        exact hp ⟨⟨p, h2⟩, rfl⟩
      rw [orderedProduct_ofFn]
      exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨s, block_zero e fun h2 => hs h2.1⟩)
    · refine congrArg orderedProduct (funext fun s => ?_)
      exact (block_typed e (j := (i s, fun a => n (s, a))) ⟨p.2 s, (p.2 (π s)).trans (h s).symm⟩).symm

end HTProof.Uniform
end
