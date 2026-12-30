module

public import HTProof.Fields.CoefficientFactors
public import HTProof.Uniform.MatchingSum
public import HTProof.Uniform.Tuples

/-!
# The sum over the matrix indices with the powers of `ħ`

Layer F, for statement M1 of `SPEC.md`, section 8. Place products of closed words with coefficients at the vertices
of a connected graph, which is given by a matching `p` of the letters. In the theory of the matrix entries there is a
term for every choice of the indices. The coefficient at a vertex with `W` words has the factor `ħ^(W-1)`, and the
graph has the factor `ħ^(number of loops)`. By `sum_matching` the sum of these terms is the term of `p` for the fields
without indices, with the remaining letters as matrices in the traces of the new words (`traceSum`), and with the
coefficient at `ħ` and `N` of a uniform coupling: it has the factor `ħ²` for every handle of the surface and `ν_a` for
every closed index line of the type `a` (`surface`).

The term is given by a function `Φ` of the remaining letters and of the coefficient. It is arbitrary in the letters and
linear in the coefficient. So the same statement is used for the vector field, for the effective action and for defects.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Sums over the indices -/

section TraceSum

variable {ι A I : Type} {q : Types ι A} {τ : I → A} [Fintype I] {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k))
  {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

/-- **The sum over the matrix indices** along the cycles of the permutation `π` of the letters: the sum of `Φ` at the
entries `(φ_(i s))_(p s, p (π s))` over all functions `p` for which these are entries of the matrices. If `Φ` is a
product of functions of the entries, this is the product of the traces for the cycles. -/
def traceSum (Φ : (Fin k → Entry q τ) → M) : M :=
  ∑ p : {p : Fin k → I // ∀ s, τ (p s) = q.src (i s) ∧ τ (p (π s)) = q.tgt (i s)},
    Φ fun s => ⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩

theorem traceSum_map (u : M →+ M') (Φ : (Fin k → Entry q τ) → M) : u (traceSum i π Φ) = traceSum i π (u ∘ Φ) :=
  map_sum u _ _

theorem traceSum_smul (z : ℂ) {M : Type*} [AddCommGroup M] [Module ℂ M] (Φ : (Fin k → Entry q τ) → M) :
    traceSum i π (fun y => z • Φ y) = z • traceSum i π Φ := Finset.smul_sum.symm

variable {i π}

/-- For closed words the sum is over the indices of the rows of the letters. -/
theorem traceSum_closed (h : q.Closed i π) (Φ : (Fin k → Entry q τ) → M) :
    traceSum i π Φ = ∑ p : Typed τ (q.src ∘ i), Φ (entries h p) := by
  let E : {p : Fin k → I // ∀ s, τ (p s) = q.src (i s) ∧ τ (p (π s)) = q.tgt (i s)} ≃ Typed τ (q.src ∘ i) :=
    Equiv.subtypeEquivRight fun p => ⟨fun h1 s => (h1 s).1, fun h1 s => ⟨h1 s, (h1 (π s)).trans (h s).symm⟩⟩
  exact Fintype.sum_equiv E _ _ fun p => rfl

end TraceSum

/-! ## The weight of a surface -/

section Weight

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) {ι A : Type} (q : Types ι A)
  (a : Fin l → ι) (R : Type) [Ring R] [Algebra ℂ R]

/-- The weight of the surface of a matching as a polynomial in `ħ²` and the `ν_a`. -/
def surfacePolynomial : MvPolynomial (Option A) ℂ :=
  MvPolynomial.X none ^ genus p σ * ∏ c : ClosedLine p σ, MvPolynomial.X (some (lineType p σ q a c))

/-- **The weight of the surface** of a matching: `ħ²` for every handle and `ν_a` for every closed index line of the type
`a`. -/
def surface : Coeff A R :=
  (MvPolynomial.X none ^ genus p σ * ∏ c : ClosedLine p σ, MvPolynomial.X (some (lineType p σ q a c))) ⊗ₜ 1

/-- The value of the weight. -/
theorem value_surface (P : Parameters R) (N : A → ℕ) : Coeff.value P N (surface p σ q a R) =
    (∏ c : ClosedLine p σ, N (lineType p σ q a c)) • P.hbar ^ (2 * genus p σ + Fintype.card (ClosedLine p σ)) := by
  let ħ : Subalgebra.center ℂ R := ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩
  have h : MvPolynomial.aeval (Coeff.point P N) (MvPolynomial.X none ^ genus p σ *
      ∏ c : ClosedLine p σ, MvPolynomial.X (some (lineType p σ q a c)) : MvPolynomial (Option A) ℂ) =
        (∏ c : ClosedLine p σ, N (lineType p σ q a c)) • ħ ^ (2 * genus p σ + Fintype.card (ClosedLine p σ)) := by
    rw [map_mul, map_pow, map_prod, MvPolynomial.aeval_X]
    simp only [MvPolynomial.aeval_X]
    change (ħ ^ 2) ^ _ * ∏ c, (N (lineType p σ q a c) : Subalgebra.center ℂ R) * ħ = _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, pow_add, nsmul_eq_mul, Nat.cast_prod]
    ring
  rw [surface, Coeff.value_tmul, h, mul_one]
  rfl

theorem parity_surface (P : Parameters R) : Coeff.parity A P (surface p σ q a R) = surface p σ q a R := by
  rw [surface, Coeff.parity_tmul, map_one]

theorem commute_surface (x : Coeff A R) : Commute (surface p σ q a R) x := Coeff.commute_poly _ x

end Weight

/-! ## One matching -/

section Tuple

variable {ι A I : Type} {q : Types ι A} {H n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x)))
  {R : Type} [Ring R] [Algebra ℂ R]

variable (R) in
/-- The weight of the surface for a matching of the letters of a tuple of words. -/
abbrev tupleSurface : Coeff A R := surface p (nextAll x) q (labels (lists x)) R

variable {τ : I → A} [Fintype I]

/-- The powers of `ħ` in the coefficients. -/
theorem collect_words (P : Parameters R) (f t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R) (N : A → ℕ) :
    collect f t (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P N (c v)) Finset.univ =
      P.hbar ^ (∑ v, ((x v).words - 1)) * Coeff.value P N (collect f t c Finset.univ) := by
  have h := collect_central (z := fun v => P.hbar ^ ((x v).words - 1)) (fun v s => (P.central s).pow_left _) f t
    (Coeff.value P N ∘ c) Finset.univ
  have h1 (l : List (Fin (n + 1))) : (l.map fun v => P.hbar ^ ((x v).words - 1)).prod =
      P.hbar ^ (l.map fun v => (x v).words - 1).sum := by
    induction l with
    | nil => simp
    | cons v l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
  refine h.trans ?_
  rw [collect_map, h1, indices_univ, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The sum over the matrix indices for one matching**, for a fixed coefficient `z` in the theory of the matrix
entries. Let `u e` be the pairing of the two letters of the pair `e`, which is zero unless their types are opposite, and
let `U e` be the pairing of the entries of the matrices. The function `Φ` gives the term of the matching for the
remaining letters and for the coefficient. Every closed index line gives the number of the indices of its type. -/
theorem sum_matching_of (u : Edge (JetWord.size (lists x)) → ι → ι → ℂ)
    (U : Edge (JetWord.size (lists x)) → Entry q τ → Entry q τ → ℂ)
    (hU : ∀ e y z, U e y z = if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then u e y.1.1 z.1.1 else 0)
    (hu : ∀ e i j, u e i j ≠ 0 → q.src i = q.tgt j ∧ q.tgt i = q.src j)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (Φ : (Fin (unused p).card → Entry q τ) → R →ₗ[ℂ] M) (z : R) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label),
      (∏ e ∈ p.val, U e (entries (closed_nextAll x) (joinIndices x r) (ofLex e).1)
        (entries (closed_nextAll x) (joinIndices x r) (ofLex e).2)) •
          Φ (entries (closed_nextAll x) (joinIndices x r) ∘ freeLabel p) z =
      (∏ e ∈ p.val, u e (labels (lists x) (ofLex e).1) (labels (lists x) (ofLex e).2)) •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          Φ y ((∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) q (labels (lists x)) c)) • z) := by
  let a := labels (lists x)
  let hσ := closed_nextAll x
  let w := ∏ e ∈ p.val, u e (a (ofLex e).1) (a (ofLex e).2)
  -- the pairings of the entries
  have h1 (r : Typed τ (q.src ∘ a)) : ∏ e ∈ p.val, U e (entries hσ r (ofLex e).1) (entries hσ r (ofLex e).2) =
      if ∀ e ∈ p.val, r.1 (ofLex e).1 = r.1 (nextAll x (ofLex e).2) ∧ r.1 (nextAll x (ofLex e).1) = r.1 (ofLex e).2
        then w else 0 := by
    split_ifs with h
    · exact Finset.prod_congr rfl fun e he => (hU _ _ _).trans (ite_eq_left (h e he))
    · push Not at h
      obtain ⟨e, he, h⟩ := h
      exact Finset.prod_eq_zero he ((hU _ _ _).trans (ite_eq_right fun h' => h h'.1 h'.2))
  refine ((joinIndices x (τ := τ)).sum_comp fun r => (∏ e ∈ p.val, U e (entries hσ r (ofLex e).1)
    (entries hσ r (ofLex e).2)) • Φ (entries hσ r ∘ freeLabel p) z).trans ?_
  by_cases hw : w = 0
  · refine Eq.trans (Finset.sum_eq_zero fun r _ => ?_) ((congrArg (· • _) hw).trans (zero_smul ℂ _)).symm
    rw [h1, hw, ite_self, zero_smul]
  have ho (e) (he : e ∈ p.val) := hu e _ _ (Finset.prod_ne_zero_iff.mp hw e he)
  have h4 := sum_indices hσ ho (τ := τ) fun y => w • Φ y z
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h4.trans ?_)
  · rw [h1]
    split_ifs
    · rfl
    · rw [zero_smul]
  · rw [traceSum_closed (closed_newWords hσ ho), ← Finset.smul_sum, smul_comm]
    refine congrArg (w • ·) ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => (map_nsmul (Φ _) _ _).symm

/-- **The powers of `ħ` for one matching.** Let the graph be connected and let at least one letter remain. The
factors for the closed index lines, for the loops and for the words at the vertices are the value of the weight of the
surface with the factor for the new words. -/
theorem weight_matching (hp : (graph p).Connected) (hk : 0 < (unused p).card) (P : Parameters R)
    (f t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R) :
    (∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) q (labels (lists x)) c)) •
      (P.hbar ^ loops (n + 1) p.val.card *
        collect f t (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) Finset.univ) =
      P.hbar ^ (cycleCount (newWords p (nextAll x)) - 1) *
        Coeff.value P (sizes τ) (tupleSurface x p R * collect f t c Finset.univ) := by
  have h2 : P.hbar ^ loops (n + 1) p.val.card *
      collect f t (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) Finset.univ =
        P.hbar ^ (2 * genus p (nextAll x) + (cycleCount (newWords p (nextAll x)) - 1) +
          Fintype.card (ClosedLine p (nextAll x))) * Coeff.value P (sizes τ) (collect f t c Finset.univ) := by
    rw [collect_words, ← mul_assoc, ← pow_add, genus_eq (W := fun v => (x v).words)
      (fun v => cycleCount_pos (x v).pos _) (cycleCount_nextAll x) (owner_nextAll x) (owner_surjective x) hp hk]
  rw [h2, map_mul, value_surface, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_add]
  congr 3
  omega

/-- **M1: the sum over the matrix indices for one matching.** Let `u e` be the pairing of the two letters of the pair
`e`, which is zero unless their types are opposite, and let `U e` be the pairing of the entries of the matrices. The
function `Φ` gives the term of the matching for the remaining letters and for the coefficient. -/
theorem sum_matching (hp : (graph p).Connected) (hk : 0 < (unused p).card) (P : Parameters R)
    (u : Edge (JetWord.size (lists x)) → ι → ι → ℂ) (U : Edge (JetWord.size (lists x)) → Entry q τ → Entry q τ → ℂ)
    (hU : ∀ e y z, U e y z = if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then u e y.1.1 z.1.1 else 0)
    (hu : ∀ e i j, u e i j ≠ 0 → q.src i = q.tgt j ∧ q.tgt i = q.src j)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (Φ : (Fin (unused p).card → Entry q τ) → R →ₗ[ℂ] M)
    (f t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label),
      (∏ e ∈ p.val, U e (entries (closed_nextAll x) (joinIndices x r) (ofLex e).1)
        (entries (closed_nextAll x) (joinIndices x r) (ofLex e).2)) •
          Φ (entries (closed_nextAll x) (joinIndices x r) ∘ freeLabel p) (P.hbar ^ loops (n + 1) p.val.card *
            collect f t (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) Finset.univ) =
      (∏ e ∈ p.val, u e (labels (lists x) (ofLex e).1) (labels (lists x) (ofLex e).2)) •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          Φ y (P.hbar ^ (cycleCount (newWords p (nextAll x)) - 1) *
            Coeff.value P (sizes τ) (tupleSurface x p R * collect f t c Finset.univ)) :=
  (sum_matching_of x p u U hU hu Φ _).trans (congrArg (_ • traceSum _ _ ·) (funext fun y =>
    congrArg (Φ y) (weight_matching x p hp hk P f t c)))

end Tuple

end HTProof.Uniform
end
