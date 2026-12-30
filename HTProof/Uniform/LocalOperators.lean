module

public import HTProof.Fields.CoefficientWords
public import HTProof.Uniform.LastDerivation

/-!
# The operator of a uniform coupling on the local operators

Layer F, statement M4 (c) of `SPEC.md`, section 8. A local operator is an element of the algebra of cyclic words, with
nothing divided out. Let `g` be a uniform coupling, written as the sum of a family of products of closed words. For a
product `O` of closed words let `Q(O)` be the sum over `n ≥ 1` of `1/n!` times the terms of the bracket of `n` copies of
`g` and of `O`, with `O` at the last vertex, which is at the origin (`TraceFamily.localOperator`). Here the terms are
polynomials in the derivatives of the remaining letters, not classes modulo total derivatives, and the terms without
letters are included.

The theorem `TraceFamily.Good.localOperator_derivation` says that the coefficient of `ħ^0` in `Q` is an odd derivation
of the algebra of cyclic words. The reason is M4 (b): in genus zero only one word of `O` has letters in pairs, and the
other words are spectators. The operator depends only on `g`, see `OperatorFamilies.lean`. It is the linear part of the
vector field in the presence of a field without pairing (`LocalDifferential.lean`), and at a zero of the vector field
its square is zero (`AddedField.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## Definitions -/

variable (odd : ι → Bool) in
/-- **The local operator** of a product of closed words: the product in the algebra of words, with nothing divided
out. -/
def TraceWord.operator (O : TraceWord q H) : Words odd H := traces odd H O.label O.next (tensorJets O.jet)

/-- The class of the local operator modulo total derivatives is the interaction. -/
theorem TraceWord.wordClass_operator (odd : ι → Bool) (O : TraceWord q H) :
    wordClass odd H (O.operator odd) = O.class' odd := rfl

/-! ### The constant term -/

section Constant

variable (odd : ι → Bool)

variable (H) in
/-- **The part without the constant term.** An element of the algebra of words is a combination of products of words,
and the term with the product of zero words is left out. -/
def withoutConstant : Words odd H →ₗ[ℂ] Words odd H :=
  LinearMap.id - ((Polynomial.lcoeff (Words odd H) 0).restrictScalars ℂ).comp
    (countWords (letterOdd odd H)).toLinearMap

variable {odd}

theorem withoutConstant_apply (x : Words odd H) :
    withoutConstant H odd x = x - (countWords (letterOdd odd H) x).coeff 0 := rfl

/-- The product of zero words is constant. -/
theorem withoutConstant_one : withoutConstant H odd 1 = 0 := by
  rw [withoutConstant_apply, map_one, ← Polynomial.C_1, Polynomial.coeff_C_zero, sub_self]

/-- There is no constant term if there is at least one letter. -/
theorem withoutConstant_traces {k : ℕ} (hk : 0 < k) (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    withoutConstant H odd (traces odd H i π Q) = traces odd H i π Q := by
  have h : 0 < cycleCount π := cycleCount_pos hk π
  rw [withoutConstant_apply, countWords_traces, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]

/-- There is only a constant term if there is no letter. -/
theorem withoutConstant_empty (i : Fin 0 → ι) (π : Perm (Fin 0)) (Q : Jets (Fin 0) H) :
    withoutConstant H odd (traces odd H i π Q) = 0 := by
  rw [withoutConstant_apply, countWords_traces, cycleCount, pow_zero, one_mul, Polynomial.coeff_C_zero, sub_self]

/-- The product with a word has no constant term. -/
theorem withoutConstant_mul_word (x : Words odd H) (w : List (Jet ι H)) :
    withoutConstant H odd (x * word _ w) = x * word _ w := by
  rw [withoutConstant_apply, map_mul, countWords_word, ← mul_assoc, ← Polynomial.X_mul, mul_assoc,
    Polynomial.coeff_X_mul_zero, sub_zero]

end Constant

section Definition

variable (G : PairingData ι H T) (ε : ℂ)

/-- **The term of a matching** in the bracket of products of closed words with the coefficients `c`, whose parities are
`t`, as an element of the algebra of words. Nothing is divided out. If no letter remains, it is a multiple of `1`. -/
def operatorTerm {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : Words G.odd H ⊗[ℂ] Coeff A R :=
  traces G.odd H (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x))
    (operatorJet G ε (labels (lists x)) p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ]
      (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ)

/-- If a letter remains, the class modulo total derivatives is the term of the bracket. -/
theorem operatorTerm_class {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) (hp : (unused p).Nonempty) :
    (wordClass G.odd H).rTensor _ (operatorTerm G ε x t c p) = bracketTerm G ε x t c p := by
  rw [operatorTerm, bracketTerm, LinearMap.rTensor_tmul, ← jetClass_operatorJet _ _ _ _ hp, traceClass_apply]

/-- **The operator `Q`** for the coupling which the family `f` presents, on a product `O` of closed words: the sum over
`1 ≤ n ≤ N` of `1/n!` times the terms of the bracket of `n` copies of the coupling and of `O`, with `O` at the last
vertex and with the coefficient `1`. The number `ε` is a factor for every loop. -/
def TraceFamily.localOperator (f : TraceFamily q H (Coeff A R)) (N : ℕ) (O : TraceWord q H) :
    Words G.odd H ⊗[ℂ] Coeff A R :=
  ∑ n ∈ Finset.range N, (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ u : Fin (n + 1) → f.Index, ∑ p,
    operatorTerm G ε (finalWord (f.word ∘ u) O) (finalWord (f.parity ∘ u) 0) (finalWord (f.coeff ∘ u) 1) p

end Definition

/-! ## One tuple of words -/

section Tuple

variable {n : ℕ} (y : Fin n → TraceWord q H) (t : Fin n → ℕ) (c : Fin n → Coeff A R) (O : TraceWord q H)

theorem finalWord_last {M : Type} (v : Fin n → M) (p : M) : finalWord v p (Fin.last n) = p :=
  Fin.snoc_last (α := fun _ => M) p v

theorem finalWord_cast {M : Type} (v : Fin n → M) (p : M) (i : Fin n) : finalWord v p i.castSucc = v i :=
  Fin.snoc_castSucc (α := fun _ => M) p v i

theorem degree_finalWord (odd : ι → Bool) : degree odd ∘ lists (finalWord y O) =
    finalWord (degree odd ∘ lists y) (O.degree odd) := funext fun v => by
  change (finalWord y O v).degree odd = _
  induction v using Fin.lastCases with
  | last => rw [finalWord_last, finalWord_last]
  | cast v => rw [finalWord_cast, finalWord_cast]; rfl

/-- The sum over the matchings for a tuple, with the coefficients as a factor. -/
theorem sum_operatorTerm (G : PairingData ι H T) (ε : ℂ) (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) : ∑ p, operatorTerm G ε x t c p =
      (LinearMap.mulRight ℂ (collect (degree G.odd ∘ lists x) t c Finset.univ)).lTensor _
        (gluedSum q R G ε (owner (lists x)) (labels (lists x)) (nextAll x) (tensorJets (jets (lists x)))) := by
  rw [gluedSum, LinearMap.sum_apply, map_sum]
  rfl

/-- The value at `ħ² = 0` of a product with a coefficient. -/
theorem planarPart_mulRight {V : Type} [AddCommGroup V] [Module ℂ V] (C : Coeff A R) (z : V ⊗[ℂ] Coeff A R) :
    planarPart V ((LinearMap.mulRight ℂ C).lTensor _ z) =
      (LinearMap.mulRight ℂ (Coeff.planar C)).lTensor _ (planarPart V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c => exact congrArg (v ⊗ₜ[ℂ] ·) (map_mul Coeff.planar c C)

variable {G : PairingData ι H T} {P : Parameters R} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (hq : Opposite q G)
include hd hG hq

/-- The sum over the matchings as a function of the last member. -/
theorem gluedSum_final : gluedSum q R G ε (owner (lists (finalWord y O))) (labels (lists (finalWord y O)))
    (nextAll (finalWord y O)) (tensorJets (jets (lists (finalWord y O)))) =
      lastSum q R G ε (owner (lists y)) (labels (lists y)) (nextAll y) (tensorJets (jets (lists y))) O.label O.next
        (tensorJets O.jet) := by
  let Ψ (s : Fin n → Fin (n + 1)) (y : Fin n → TraceWord q H) (O : TraceWord q H) : Words G.odd H ⊗[ℂ] Coeff A R :=
    slotSum q R G ε (Fin.last n) (s ∘ owner (lists y)) (labels (lists y)) (nextAll y) (tensorJets (jets (lists y)))
      O.label O.next (tensorJets O.jet)
  have h1 : (Fin.last n).succAbove = Fin.castSucc := Fin.succAbove_last
  have h2 : otherWords (finalWord y O) (Fin.last n) = y := funext fun u => by
    rw [otherWords, h1, finalWord_cast]
  refine (gluedSum_tuple (finalWord y O) (Fin.last n) ε hd hG hq).trans ?_
  change Ψ (Fin.last n).succAbove (otherWords (finalWord y O) (Fin.last n)) (finalWord y O (Fin.last n)) =
    Ψ Fin.castSucc y O
  rw [h1, h2, finalWord_last]

/-- **The sum of the terms of all matchings** as a function of the local operator at the last vertex. The coefficients
at the other vertices pass this operator, which gives the sign. -/
theorem sum_operatorTerm_final : ∑ p, operatorTerm G ε (finalWord y O) (finalWord t 0) (finalWord c 1) p =
    (-1 : ℂ) ^ ((∑ v, t v) * (oddPlaces G.odd O.label).card) •
      (LinearMap.mulRight ℂ (collect (degree G.odd ∘ lists y) t c Finset.univ)).lTensor _
        (lastSum q R G ε (owner (lists y)) (labels (lists y)) (nextAll y) (tensorJets (jets (lists y))) O.label O.next
          (tensorJets O.jet)) := by
  have h1 (z : ℂ) (B : Coeff A R) : LinearMap.mulRight ℂ (z • B) = z • LinearMap.mulRight ℂ B :=
    LinearMap.ext fun b => mul_smul_comm z b B
  rw [sum_operatorTerm, gluedSum_final y O ε hd hG hq, degree_finalWord, collect_final, mul_one, h1,
    LinearMap.lTensor_smul, LinearMap.smul_apply]
  rfl

/-- M4 (c) for given words at the other vertices. -/
theorem planar_operatorTerm (hn : 0 < n)
    (h1 : ∀ v, (-1 : ℂ) ^ ((y v).degree G.odd + t v) = (-1) ^ (H + T))
    (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v) (h3 : ∀ v, c v ∈ Coeff.ideal A P) :
    ∃ D : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R, IsDerivation (coeffSign P) 1 D ∧
      (∀ x, D x ∈ (Boundary.ideal A P).baseChange (Words G.odd H)) ∧ ∀ O : TraceWord q H,
        genusExpansion (∑ p, operatorTerm G ε (finalWord y O) (finalWord t 0) (finalWord c 1) p) 0 =
          D (O.operator G.odd) := by
  let C := collect (degree G.odd ∘ lists y) t c Finset.univ
  obtain ⟨D, h4, h5, h6⟩ := exists_lastDerivation (P₀ := P) (q := q) ε (owner (lists y)) (a := labels (lists y))
    (τ := nextAll y) (tensorJets (jets (lists y))) (C := Coeff.planar C) hd hG hq (closed_nextAll y) (t := t)
    (fun v => by rw [JetWord.count_owner]; exact h1 v)
    (by rw [Coeff.planar_parity, reflect_collect _ _ _ _ h2, map_smul]) hn (owner_nextAll y)
  refine ⟨D, h4, h6 (Coeff.planar_mem_ideal (Coeff.collect_mem_ideal _ _ _ ⟨⟨0, hn⟩, h3 _⟩)), fun O => ?_⟩
  rw [genusExpansion_zero, sum_operatorTerm_final y t c O ε hd hG hq, map_smul, planarPart_mulRight,
    TraceWord.operator, h5 O.label O.next O.closed, lastValue_apply]

end Tuple

/-! ## The derivation -/

variable {G : PairingData ι H T} {P : Parameters R} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (hq : Opposite q G) {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))

include hf in
/-- The coefficients of the coupling are in the ideal of the parameters. -/
theorem TraceFamily.Good.coeff_mem (i : f.Index) : f.coeff i ∈ Coeff.ideal A P :=
  (hf i).2.2.resolve_right fun h => h ⟨0, (f.word i).pos⟩

include hf in
/-- **The coefficients of `Q(O)`** are in the ideal of the parameters. -/
theorem TraceFamily.Good.localOperator_mem (N : ℕ) (O : TraceWord q H) :
    f.localOperator G ε N O ∈ (Coeff.ideal A P).baseChange (Words G.odd H) := by
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_of_tower_mem _ _ ?_
  refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun p _ => ?_
  refine Submodule.tmul_mem_baseChange_of_mem _ (Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ ?_))
  exact ⟨Fin.castSucc 0, by rw [finalWord_cast]; exact hf.coeff_mem _⟩

include hd hG hq hf in
/-- **M4 (c).** Let `f` present a uniform coupling, and let `Q(O)` be the sum over the graphs with a local operator `O`
at the last vertex, with nothing divided out. The coefficient of `ħ^0` in `Q(O)` is `Q₀(O)`, where `Q₀` is an odd
derivation of the algebra of cyclic words. Its coefficients are polynomials in the `ν_a` over the ideal of the
parameters. The rule of Leibniz is `Q₀(x y) = Q₀(x) · y + (-1)^|x| x · Q₀(y)`. In the first term `y` passes the
coefficients of `Q₀(x)`, with the sign of Koszul (`rightMul`). -/
theorem TraceFamily.Good.localOperator_derivation (N : ℕ) :
    ∃ Q₀ : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R, IsDerivation (coeffSign P) 1 Q₀ ∧
      (∀ x, Q₀ x ∈ (Boundary.ideal A P).baseChange (Words G.odd H)) ∧
        ∀ O : TraceWord q H, genusExpansion (f.localOperator G ε N O) 0 = Q₀ (O.operator G.odd) := by
  have h (n : ℕ) (u : Fin (n + 1) → f.Index) := planar_operatorTerm (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) ε hd hG
    hq (Nat.succ_pos n) (fun v => (hf (u v)).1) (fun v => (hf (u v)).2.1) fun v => hf.coeff_mem (u v)
  choose D h1 h2 h3 using h
  refine ⟨∑ n ∈ Finset.range N, (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ u, D n u,
    .sum _ fun n => (IsDerivation.sum _ fun u => h1 n u).smul _, fun x => ?_, fun O => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun u _ => h2 n u x)
  · rw [genusExpansion_zero, TraceFamily.localOperator, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← genusExpansion_zero, h3 n u O]

end HTProof.Uniform
end
