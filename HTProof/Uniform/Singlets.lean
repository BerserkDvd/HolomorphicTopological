module

public import HTProof.Strings.FixedLetters
public import HTProof.Uniform.SingletWeights
public import HTProof.Uniform.Surfaces

/-!
# Fields without indices

Layer F, for statement M8 of `SPEC.md`, section 8. Let `o` be a type of indices such that no field has only one of its
two types equal to `o` (`SingletType`). The fields of the type `o` are the singlets. If there is exactly one index of
the type `o`, a singlet is one field. In the products of words a singlet is a word of one letter (`Alone`).

If a product has `b` closed words in the other letters and `n` singlets, then it has `b + n` words, and
`exponent = 2 (b + n) - n = 2b + n`. For one matching with a connected graph:

* a singlet which remains is again a word of one letter (`alone_newWords`),
* the closed index lines of the type `o` are in bijection with the pairs of singlets, and by `exponent_matching` the
  powers of `κ` fit together,
* `weight_singlets`: if there is one index of the type `o`, the factors for the closed index lines, for the loops and
  for the words and singlets at the vertices are the value `singletWeight` of the weight of the surface.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels)
open Strings.Lines (sizes)
open scoped Classical

variable {ι A I R : Type} [Ring R] [Algebra ℂ R]

/-- **The type `o` is that of fields without indices**: no field has only one of its two types equal to `o`. The
fields of this type are the singlets. -/
def SingletType (q : Types ι A) (o : A) : Prop := ∀ i, q.src i = o ↔ q.tgt i = o

section Words

variable (o : A) {k : ℕ} (c : Fin k → A) (π : Perm (Fin k))

/-- The number of the letters of the type `o`, where the letter `s` has the type `c s`. -/
def singlets : ℕ := (Finset.univ.filter fun s => c s = o).card

/-- **Every letter of the type `o` is a word of its own.** -/
def Alone : Prop := ∀ s, c s = o → π s = s

/-- **The number `2b + n`** for a product of `b` closed words in the other letters and `n` letters of the type `o`.
There are `b + n` words. -/
def exponent : ℕ := 2 * cycleCount π - singlets o c

variable {o c π}

/-- A word with a singlet has no other letter. -/
theorem Alone.eq_of_mk (h : Alone o c π) {s t : Fin k} (hs : c s = o)
    (hst : (Quot.mk _ s : Quot fun x y => y = π x) = Quot.mk _ t) : t = s := by
  have h1 : (s = s) = (t = s) := congrArg (Quot.lift (fun x => x = s) fun x y hxy => propext (by
    rw [hxy]
    refine ⟨fun hx => ?_, fun hx => π.injective (hx.trans (h s hs).symm)⟩
    rw [hx, h s hs])) hst
  exact h1.mp rfl

/-- The singlets are among the words. -/
theorem Alone.le (h : Alone o c π) : singlets o c ≤ cycleCount π := by
  rw [cycleCount_card, singlets, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun s : {s // c s = o} => (Quot.mk _ s.1 : Quot fun x y => y = π x))
    fun s s' hs => (Subtype.ext (h.eq_of_mk s.2 hs)).symm

theorem Alone.exponent_eq (h : Alone o c π) : exponent o c π + singlets o c = 2 * cycleCount π := by
  have := h.le
  rw [exponent]
  omega

theorem Alone.exponent_pos (h : Alone o c π) (hk : 0 < k) : 1 ≤ exponent o c π := by
  have h1 := h.le
  have h2 := cycleCount_pos hk π
  rw [exponent]
  omega

/-- If the number `2b + n` is one, there is only one letter, and it is a singlet. -/
theorem Alone.single (h : Alone o c π) (hk : 0 < k) (h1 : exponent o c π = 1) :
    k = 1 ∧ cycleCount π = 1 ∧ ∀ s, c s = o := by
  have h2 := h.le
  have h3 := cycleCount_pos hk π
  have h4 := h.exponent_eq
  have h5 : cycleCount π = 1 := by omega
  have h6 : singlets o c = 1 := by omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h6
  have hs' : c s = o := by
    have h7 := Finset.mem_singleton_self s
    rw [← hs] at h7
    exact (Finset.mem_filter.mp h7).2
  -- all letters are in the word of this singlet
  have h7 (t : Fin k) : t = s := by
    rw [cycleCount_card] at h5
    have := (Nat.card_eq_one_iff_unique.mp h5).1
    exact h.eq_of_mk hs' (Subsingleton.elim _ _)
  refine ⟨?_, h5, fun t => h7 t ▸ hs'⟩
  have h8 : Fintype.card (Fin k) = 1 := Fintype.card_eq_one_iff.mpr ⟨s, h7⟩
  rwa [Fintype.card_fin] at h8

/-- A product with only one letter, a singlet, has the number `1`. -/
theorem exponent_single {c : Fin 1 → A} (π : Perm (Fin 1)) (h : c 0 = o) : exponent o c π = 1 := by
  have h1 : cycleCount π = 1 := by rw [Subsingleton.elim π 1, cycleCount_one]
  have h2 : singlets o c = 1 := by
    rw [singlets, Finset.filter_true_of_mem fun s _ => by rw [Subsingleton.elim s 0, h], Finset.card_univ,
      Fintype.card_fin]
  rw [exponent, h1, h2]

/-- The numbers do not depend on the numbering of the letters. -/
theorem exponent_renumber {k' : ℕ} (ρ : Fin k ≃ Fin k') : exponent o (c ∘ ρ.symm) (ρ.permCongr π) = exponent o c π := by
  have h1 : singlets o (c ∘ ρ.symm) = singlets o c := by
    rw [singlets, singlets, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (ρ.symm.subtypeEquiv fun s => Iff.rfl)
  rw [exponent, exponent, h1, cycleCount_conj]

end Words

/-! ## One matching -/

section Matching

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) {q : Types ι A} {o : A}
  (hs : SingletType q o) {a : Fin l → ι}
  (ho : ∀ e ∈ p.val, q.src (a (ofLex e).1) = q.tgt (a (ofLex e).2) ∧ q.tgt (a (ofLex e).1) = q.src (a (ofLex e).2))
  (ha : Alone o (q.src ∘ a) σ)

/-- The closed index lines of other types than `o`. -/
abbrev OtherLine (q : Types ι A) (o : A) (a : Fin l → ι) := {c : ClosedLine p σ // lineType p σ q a c ≠ o}

include hs ho in
/-- The partner of a singlet is a singlet. -/
theorem partner_singlet (x : Fin l) : q.src (a (Surface.partner (places p) x)) = o ↔ q.src (a x) = o := by
  refine Surface.letter_cases (places p) (P := fun x => q.src (a (Surface.partner (places p) x)) = o ↔ q.src (a x) = o)
    (fun v => ?_) (fun v => ?_) (fun _ => by rw [Surface.partner_rest]) x
  · rw [Surface.partner_start]
    have h := (ho _ (label_mem p v)).1
    change q.src (a (ofLex (label p v)).2) = o ↔ q.src (a (ofLex (label p v)).1) = o
    rw [h, hs]
  · rw [Surface.partner_finish]
    have h := (ho _ (label_mem p v)).1
    change q.src (a (ofLex (label p v)).1) = o ↔ q.src (a (ofLex (label p v)).2) = o
    rw [h, hs]

include ha in
/-- **A singlet which remains is again a word of its own.** -/
theorem alone_newWords : Alone o (q.src ∘ a ∘ freeLabel p) (newWords p σ) := fun _ hk =>
  Surface.next_fixed (places p) σ (S := fun x => q.src (a x) = o) ha hk

include hs ho ha in
/-- The numbers of the singlets and of the closed index lines: every pair of singlets gives one closed index line of the
type `o`. -/
theorem singlets_matching : singlets o (q.src ∘ a) + 2 * Fintype.card (OtherLine p σ q o a) =
    singlets o (q.src ∘ a ∘ freeLabel p) + 2 * Fintype.card (ClosedLine p σ) := by
  have h1 := Surface.card_fixedLetters (places p) (fun x => q.src (a x) = o) (partner_singlet p hs ho)
  have h2 := Surface.card_fixedLines (places p) σ (S := fun x => q.src (a x) = o) ha (partner_singlet p hs ho)
  have h3 : Fintype.card (ClosedLine p σ) = Fintype.card {c : ClosedLine p σ // q.src (a c.1.out) = o} +
      Fintype.card (OtherLine p σ q o a) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun c : ClosedLine p σ => q.src (a c.1.out) = o).symm
  have h4 : singlets o (q.src ∘ a) = Fintype.card {x // q.src (a x) = o} := (Fintype.card_subtype _).symm
  have h5 : singlets o (q.src ∘ a ∘ freeLabel p) = Fintype.card {k // q.src (a (Surface.rest (places p) k)) = o} :=
    (Fintype.card_subtype _).symm
  rw [h3, h4, h5, h1, h2]
  omega

include hs ho ha in
/-- **The powers of `κ` for one matching.** Let `m v` be the exponents of the products of words at the
vertices: together with the number of the singlets they add up to twice the number of the words. These exponents, twice
the number of loops, four times the genus, the exponent of the new words and twice the number of the closed index lines
of other types than `o` fit together. -/
theorem exponent_matching {m : Fin (n + 1) → ℕ} (hm : ∑ v, m v + singlets o (q.src ∘ a) = 2 * cycleCount σ)
    (hσ : ∀ s, w (σ s) = w s) (hw : Function.Surjective w) (hg : (graph p).Connected) :
    2 * (n + 1) + exponent o (q.src ∘ a ∘ freeLabel p) (newWords p σ) +
      (4 * genus p σ + 2 * Fintype.card (OtherLine p σ q o a)) = 2 + 2 * loops (n + 1) p.val.card + ∑ v, m v := by
  have h1 := genus_count hσ hw hg
  have h2 := edge_bound _ hg
  have h3 := (alone_newWords p σ ha).exponent_eq
  have h4 := singlets_matching p σ hs ho ha
  rw [loops]
  omega

end Matching

/-! ## The weight of a surface -/

section Tuple

variable {q : Types ι A} {H n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x))) {o : A}

/-- The exponent of a product of words. -/
abbrev TraceWord.exponent (o : A) (X : TraceWord q H) : ℕ := Uniform.exponent o (q.src ∘ X.label) X.next

/-- Every singlet in the product is a word of its own. -/
abbrev TraceWord.Alone (o : A) (X : TraceWord q H) : Prop := Uniform.Alone o (q.src ∘ X.label) X.next

variable {x} (hx : ∀ v, (x v).Alone o)
include hx

theorem alone_nextAll : Alone o (q.src ∘ labels (lists x)) (nextAll x) :=
  place_cases x (P := fun s => q.src (labels (lists x) s) = o → nextAll x s = s) fun v j h => by
    rw [JetWord.labels_place] at h
    rw [nextAll_place, hx v j h]

/-- The exponents of the vertices and all singlets together are twice the number of all words. -/
theorem sum_exponent : ∑ v, (x v).exponent o + singlets o (q.src ∘ labels (lists x)) = 2 * cycleCount (nextAll x) := by
  have h1 : singlets o (q.src ∘ labels (lists x)) = ∑ v, singlets o (q.src ∘ (x v).label) := by
    have h2 (v : Fin (n + 1)) : singlets o (q.src ∘ (x v).label) = ∑ j, if q.src ((x v).label j) = o then 1 else 0 := by
      rw [singlets, Finset.card_filter]
      rfl
    rw [Finset.sum_congr rfl fun v _ => h2 v, singlets, Finset.card_filter, ← Fintype.sum_sigma']
    refine Fintype.sum_equiv ((JetWord.index (lists x)).toEquiv.trans ofLex) _ _ fun s => ?_
    obtain ⟨j, hj⟩ := JetWord.place_surj (lists x) (rfl : owner (lists x) s = owner (lists x) s)
    rw [← hj]
    have h3 : ((JetWord.index (lists x)).toEquiv.trans ofLex) (JetWord.place (lists x) (owner (lists x) s) j) =
        ⟨owner (lists x) s, j⟩ :=
      congrArg ofLex ((JetWord.index (lists x)).apply_symm_apply (toLex ⟨owner (lists x) s, j⟩))
    rw [h3, Function.comp_apply, JetWord.labels_place]
  rw [h1, ← Finset.sum_add_distrib, cycleCount_nextAll, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => (hx v).exponent_eq

variable (hs : SingletType q o) (ho : ∀ e ∈ p.val, q.src (labels (lists x) (ofLex e).1) =
    q.tgt (labels (lists x) (ofLex e).2) ∧ q.tgt (labels (lists x) (ofLex e).1) = q.src (labels (lists x) (ofLex e).2))
  {τ : I → A} [Fintype I] (hτ : sizes τ o = 1) (hp : (graph p).Connected)
include hs ho hτ hp

/-- **The powers of `κ` for one matching, with the coefficients.** Let every singlet at the vertices be a word of its
own, let there be one index of the type `o`, and let the coefficients be allowed. The factors for the closed index
lines, for the loops and for the words and singlets at the vertices are the value of the weight of the surface times
the product of the coefficients, for the exponent of the new words. -/
theorem weight_singlets (κ : Subalgebra.center ℂ R) (f t : Fin (n + 1) → ℕ) {c : Fin (n + 1) → Coeff A R}
    (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) :
    (∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) q (labels (lists x)) c)) •
      (((κ : R) ^ 2) ^ loops (n + 1) p.val.card *
        collect f t (fun v => singletWeight κ (sizes τ) o ((x v).exponent o) (c v)) Finset.univ) =
      singletWeight κ (sizes τ) o (exponent o (q.src ∘ labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)))
        (tupleSurface x p R * collect f t c Finset.univ) := by
  let σ := nextAll x
  let a := labels (lists x)
  have h1 : powersMap (sizes τ) o (tupleSurface x p R) =
      (∏ c : ClosedLine p σ, sizes τ (lineType p σ q a c)) •
        monomialAt R (4 * genus p σ + 2 * Fintype.card (OtherLine p σ q o a)) := by
    have h2 : powers (sizes τ) o (MvPolynomial.X none ^ genus p σ *
        ∏ c : ClosedLine p σ, MvPolynomial.X (some (lineType p σ q a c))) =
          (∏ c : ClosedLine p σ, sizes τ (lineType p σ q a c)) •
            Polynomial.X ^ (4 * genus p σ + 2 * Fintype.card (OtherLine p σ q o a)) := by
      have h3 (c : ClosedLine p σ) : powers (sizes τ) o (MvPolynomial.X (some (lineType p σ q a c))) =
          (sizes τ (lineType p σ q a c) : Polynomial ℂ) *
            Polynomial.X ^ (2 * if lineType p σ q a c ≠ o then 1 else 0) := by
        rw [powers, MvPolynomial.aeval_X, Option.elim_some]
        by_cases h : lineType p σ q a c = o
        · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), h, hτ]
          simp
        · rw [ite_eq_right h, ite_eq_left h, mul_one]
      rw [map_mul, map_pow, map_prod, Finset.prod_congr rfl fun c _ => h3 c, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Fintype.card_subtype, nsmul_eq_mul,
        Nat.cast_prod, pow_add, pow_mul, pow_mul, powers, MvPolynomial.aeval_X, Option.elim_none, mul_left_comm]
    rw [tupleSurface, surface, powersMap_tmul, h2, monomialAt, smul_tmul']
  have h2 := exponent_matching p σ hs ho (alone_nextAll hx) (sum_exponent hx) (owner_nextAll x) (owner_surjective x) hp
  rw [singletWeight_collect hc f t h1 h2, ← pow_mul]

end Tuple

end HTProof.Uniform
end
