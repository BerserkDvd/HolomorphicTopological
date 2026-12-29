module

public import HTProof.Examples.Consistency
public import HTProof.Fields.CoefficientFactors
public import HTProof.Fields.WordReplacement

/-!
# Odd symmetries of the pairing and terms with loops

Layer D, for statement D22 of `SPEC.md`. Let `δ φ^i = ∑_j d_(ij) φ^j` be an odd vector field which
is linear in the fields, preserves the pairing and has the square zero (`PairingData.OddSymmetry`).
Let `S` be a set of fields without pairings among themselves, and let `W` be a density in the fields
of `S`. Then the terms with loops in the brackets of the density `δ W` cancel, in every dimension
(`OddSymmetry.eta_variation`). So `δ W` defines a theory if and only if it solves the classical
master equation (`OddSymmetry.consistent_iff`).

**Source.** Costello (arXiv:1303.2632, section 16) uses such a symmetry for holomorphic BF theory of
a Lie algebra with an invariant form: `∂/∂ε` maps the gauge field to the field `B`. For semisimple
Lie algebras there is a unique quantization with this and certain other symmetries, also on
Calabi–Yau surfaces (Theorem 16.0.7). The argument there is cohomological and is about functionals.
For holomorphic BF theory on `ℂ²` of a graded Lie algebra `L'[θ]` with an odd parameter `θ`
Elliott–Gwilliam–Williams (arXiv:2108.13392, Proposition 3.10) prove that the loops cancel, as in
Saberi–Williams (arXiv:1910.04120, proof of Proposition 7.7) and Gwilliam–Rabinovich–Williams
(arXiv:2107.06734, Proposition 6.5) for `N=2` gauge theories.

**The proof.** The terms cancel for every matching of the letters separately. No property of the
integrals is used for this. In a word of `δ W` one letter of a word of `W` is replaced by its image
under `δ` (`WordReplacement.lean`). So a bracket of `n+1` words of `δ W` is a sum over the choices
of one letter in every word. A term with a loop is a matching with more than `n` pairs. Consider the
contribution of such a matching as a function of the labels of all letters. Replace one letter in
each of the words `1, …, n`, and none in the word `0`. Then at most `n` letters are not in `S`.
Every pair needs such a letter, and there are more than `n` pairs. So the sum over one more
replacement is zero, by the Leibniz rule for a matching (`sum_replaceAt_eq_zero` in
`LetterReplacement.lean`). By `JetWord.sum_replace` the sum over the choices is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct
open scoped Classical

namespace Operator

namespace PairingData

open JetWord

/-! ### Brackets and eta of words with replaced letters -/

section Brackets

variable {ν R : Type} [Ring R] [Algebra ℂ R] {H T n l : ℕ} (G : PairingData ν H T)

/-- The contribution of a matching to a bracket of words is a function of the labels as in
`matchingValue`. -/
theorem output_matchingValue {w : Fin l → Fin (n + 1)} (p : Matching w) (P : Jets (Fin l) H) :
    ∃ f : (Fin (unused p).card → ν) → In G.odd H, ∀ a,
      G.realizeClass (a ∘ freeLabel p) (G.output a 1 p P) = matchingValue G.odd G.pair p f a := by
  by_cases h : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · refine ⟨fun f => diagonal (H + T) (n + 1) • G.realizeClass f (jetClass _ _ (wickJet p T P)),
      fun a => ?_⟩
    have h1 : ∏ e ∈ p.val, G.fields.coeff a e =
        ∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2) :=
      Finset.prod_congr rfl fun e he => ite_eq_right (p.prop.ordered e he).ne
    rw [output, ite_eq_left h, one_pow, one_smul, map_smul, matchingValue, wickFactor, h1,
      smul_smul, mul_comm (diagonal _ _)]
  · refine ⟨0, fun a => ?_⟩
    rw [output, ite_eq_right h, map_zero, matchingValue, Pi.zero_apply, smul_zero]

/-- Words with the coefficient zero do not contribute to eta. -/
theorem finiteEta_nonzero {β : Type} [Fintype β] (hT : 0 < H + T) (h : R) (X : β → JetWord ν H)
    (c : β → ℂ) (r : R) (m : ℕ) :
    G.finiteEta hT h (fun i : {i // c i ≠ 0} => X i) (fun _ => 0) (fun i => c i • r) m =
      G.finiteEta hT h X (fun _ => 0) (fun i => c i • r) m := by
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Fintype.sum_of_injective (fun e : Fin (k + 2) → {i // c i ≠ 0} => Subtype.val ∘ e)
    Subtype.val_injective.comp_left _ _ (fun e he => ?_) fun e => rfl
  obtain ⟨v, hv⟩ : ∃ v, c (e v) = 0 := by
    by_contra h0
    exact he ⟨fun v => ⟨e v, fun h1 => h0 ⟨v, h1⟩⟩, rfl⟩
  rw [G.wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 : collect (JetWord.degree G.odd ∘ X ∘ e) ((fun _ => 0) ∘ e) ((fun i => c i • r) ∘ e)
      Finset.univ = 0 := (collect_multiples _ (c ∘ e) r).trans
    (smul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) hv) _)
  rw [h1, mul_zero, tmul_zero]

end Brackets

section Symmetry

variable {ν R : Type} [Fintype ν] [Ring R] [Algebra ℂ R] {H T n : ℕ}

/-- **An odd linear symmetry of the pairing**: an odd vector field `δ φ^i = ∑_j d_(ij) φ^j` with
`δ² = 0` and `⟨δ φ^i, φ^j⟩ + (-1)^|i| ⟨φ^i, δ φ^j⟩ = 0`. -/
structure OddSymmetry (G : PairingData ν H T) where
  /-- The matrix `d_(ij)`. -/
  matrix : ν → ν → ℂ
  /-- The vector field is odd. -/
  odd : ∀ i j, matrix i j ≠ 0 → G.odd j ≠ G.odd i
  /-- The square of the vector field is zero. -/
  square : ∀ i k, ∑ j, matrix i j * matrix j k = 0
  /-- The vector field preserves the pairing. -/
  pair : ∀ i j, ∑ k, matrix i k * G.pair k j +
    (-1) ^ (G.odd i).toNat * ∑ k, matrix j k * G.pair i k = 0

namespace OddSymmetry

variable {G : PairingData ν H T} (δ : G.OddSymmetry)

/-- The image `δ φ^i = ∑_j d_(ij) φ^j` of a field. -/
def value (i : ν) : Alg G.odd H := ∑ j, δ.matrix i j • jet G.odd j 0

/-- The vector field `δ` is odd. -/
theorem value_parity (i : ν) : Homogeneous G.odd ((G.odd i).toNat + 1) (δ.value i) := by
  refine Homogeneous.sum _ fun j _ => ?_
  by_cases h0 : δ.matrix i j = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine ((homogeneous_jet G.odd j 0).congr ?_).smul _
    have h1 := δ.odd i j h0
    cases h2 : G.odd i <;> cases h3 : G.odd j <;> simp_all

/-- The action of the vector field `δ` on local operators. -/
def variation : Alg G.odd H →ₗ[ℂ] Alg G.odd H := G.evolution δ.value δ.value_parity

variable {S : Set ν} (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0)

section

include hS

/-- **The terms with loops cancel.** Take `n+1` words with letters in `S`, where the pairings of the
fields in `S` are zero. In every word replace one letter by its image under `δ`. The sum of the
brackets over the replaced letters and their new labels does not contain the loop parameter. -/
theorem sum_wordBracket (hT : 0 < H + T) (x : Fin (n + 1) → JetWord ν H)
    (hx : ∀ v i, (x v).label i ∈ S) (z : Fin (n + 1) → ℂ) (r h : R) :
    ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) h =
      ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) 0 := by
  have key (h : R) : ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT
      (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) h =
      ∑ p : Matching (JetWord.owner x), (∑ c : ∀ v, Fin (x v).len × ν,
        (∏ v, replaceCoeff G.odd δ.matrix (x v) (c v)) •
          G.realizeClass ((labelsOfWords x fun v => ((x v).replace (c v)).label) ∘ freeLabel p)
            (G.output (labelsOfWords x fun v => ((x v).replace (c v)).label) 1 p
              (tensorJets (jets x)))) ⊗ₜ[ℂ]
          (h ^ loops (n + 1) p.val.card * (∏ v, z v) • r ^ (n + 1)) := by
    simp only [sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [G.wordBracket_sum, collect_multiples, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_smul, ← smul_tmul', ← tmul_smul, ← mul_smul_comm, smul_comm]
    rfl
  rw [key, key]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : n < p.val.card
  · obtain ⟨f, hf⟩ := G.output_matchingValue p (tensorJets (jets x))
    simp only [hf]
    rw [sum_replace δ.odd δ.square x hx fun a hv ha =>
      sum_replaceAt_eq_zero p δ.odd δ.pair hS f hp hv ha, zero_tmul, zero_tmul]
  · rw [show loops (n + 1) p.val.card = 0 by unfold loops; omega, pow_zero, pow_zero]

/-- Eta of the words with one replaced letter does not contain the loop parameter. -/
theorem finiteEta_replace {β : Type} [Fintype β] (hT : 0 < H + T) (X : β → JetWord ν H)
    (hX : ∀ m i, (X m).label i ∈ S) (z : β → ℂ) (r h : R) (N : ℕ) :
    G.finiteEta hT h (fun q : Σ m, Fin (X m).len × ν => (X q.1).replace q.2) (fun _ => 0)
        (fun q => (z q.1 * replaceCoeff G.odd δ.matrix (X q.1) q.2) • r) N =
      G.finiteEta hT 0 (fun q : Σ m, Fin (X m).len × ν => (X q.1).replace q.2) (fun _ => 0)
        (fun q => (z q.1 * replaceCoeff G.odd δ.matrix (X q.1) q.2) • r) N := by
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  let E : (Fin (k + 2) → Σ m, Fin (X m).len × ν) ≃
      Σ e : Fin (k + 2) → β, ∀ v, Fin (X (e v)).len × ν :=
    ⟨fun t => ⟨fun v => (t v).1, fun v => (t v).2⟩, fun s v => ⟨s.1 v, s.2 v⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [← E.symm.sum_comp, ← E.symm.sum_comp, Fintype.sum_sigma, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => δ.sum_wordBracket hS hT (X ∘ e) (fun v => hX (e v))
    (z ∘ e) r h

end

/-- The words of a density `W` with one replaced letter present the interaction `δ W`. -/
theorem present_replace {k : ℕ} {C : (n : ℕ) → (Fin n → ν) → Prop} (w : Words G.odd H k C)
    (r : R) : ∑ q : Σ m, Fin (w.input m).len × ν, G.wordClass ((w.input q.1).replace q.2) ⊗ₜ[ℂ]
        ((w.coeff q.1.val * replaceCoeff G.odd δ.matrix (w.input q.1) q.2) • r) =
      G.localClass (δ.variation w.value) ⊗ₜ[ℂ] r := by
  have h1 (m : {m // 0 < w.len m}) (q : Fin (w.len m.val) × ν) :
      G.wordClass ((w.input m).replace q) = G.localClass (product G.odd
        (Function.update (w.label m.val) q.1 q.2) (w.order m.val)) := G.localClass_word m.prop _ _
  have h2 (i : ν) (p : Fin H → ℕ) : iterD G.odd p (δ.value i) =
      ∑ j, δ.matrix i j • jet G.odd j p := by
    rw [value, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, iterD_jet, zero_add]
  rw [Words.value, map_sum, map_sum, sum_tmul, Fintype.sum_sigma]
  refine Eq.trans ?_ (G.sum_input w (fun m => G.localClass (δ.variation
    (w.coeff m • product G.odd (w.label m) (w.order m))) ⊗ₜ[ℂ] r) fun m hm => ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    have h3 : δ.variation (product G.odd (w.label m.val) (w.order m.val)) = _ :=
      derivation_word (fun i p => (δ.value_parity i).iterD p) h2 _ _
    rw [map_smul, map_smul, h3, map_sum, Fintype.sum_prod_type, Finset.smul_sum, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum, sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (congrArg (· ⊗ₜ[ℂ] _) (h1 m (i, j))).trans ?_
    rw [tmul_smul, smul_tmul', map_smul, smul_smul]
    rfl
  · have h3 (n : ℕ) (hn : n = 0) (a : Fin n → ν) (p : Fin n → Fin H → ℕ) :
        δ.variation (product G.odd a p) = 0 := by
      subst hn
      exact (congrArg _ (map_one _).symm).trans (G.evolution_scalar _ _ 1)
    rw [map_smul, h3 _ hm, smul_zero, map_zero, zero_tmul]

variable (hT : 0 < H + T) (hG : G.fields.Compatible) {W : Alg G.odd H}
  (hW : W ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet G.odd i p = y})
  (hp : Homogeneous G.odd (H + T + 1) W) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)
  (h : G.localClass F = G.localClass (δ.variation W))

include hS hW hp h

/-- **The interaction `δ W` has no terms with loops.** Let `δ` be an odd linear symmetry of the
pairing. Let `S` be a set of fields without pairings among themselves, and let `W` be a density in
these fields. If `F` is equal to `δ W` up to total derivatives and constants, eta of `F ⊗ r` is the
classical bracket of `F` with itself, in every dimension. -/
theorem eta_variation (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    (G.eta hT hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.selfBracket F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd (adjoin_wordSpan _ S hW) hp
  let Q := Σ m, Fin (w.input m).len × ν
  let c (q : Q) : ℂ := w.coeff q.1.val * replaceCoeff G.odd δ.matrix (w.input q.1) q.2
  let X (q : Q) : JetWord ν H := (w.input q.1).replace q.2
  -- a word with a nonzero coefficient has the right parity
  have h1 (q : {q // c q ≠ 0}) : (-1 : ℂ) ^ (degree G.odd (X q) + 0) = (-1) ^ (H + T) := by
    have h2 := degree_replace (w.input q.val.1) q.val.2
      (δ.odd _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul q.prop)))
    have h3 := G.degree_input w q.val.1
    rw [add_zero] at h3 ⊢
    rw [h2, h3, pow_succ, mul_neg_one, neg_neg]
  have h2 : G.present (fun q : {q // c q ≠ 0} => X q) (fun q => c q • r) =
      G.localClass F ⊗ₜ[ℂ] r := by
    rw [h, ← δ.present_replace w r]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun q hq => ?_)
      fun q => rfl
    have h3 : c q = 0 := by
      by_contra h4
      exact hq ⟨⟨q, h4⟩, rfl⟩
    exact (congrArg (fun z : ℂ => _ ⊗ₜ[ℂ] (z • r)) h3).trans (by rw [zero_smul, tmul_zero])
  -- eta does not depend on the loop parameter
  have h3 (P : Parameters R) (hr : r ∈ P.ideal) (he : P.parity r = r) :
      (G.eta hT hG P (G.coupling P hF hr he)).val =
        G.finiteEta hT 0 X (fun _ => 0) (fun q => c q • r) P.bound := by
    rw [G.eta_eq hT hG P _ (fun q : {q // c q ≠ 0} => X q) (fun _ => 0) (fun q => c q • r) P.nil h1
      (fun q => (P.ideal.restrictScalars ℂ).smul_mem (c q) hr)
        (fun q => (map_smul P.parity _ _).trans (by rw [he, pow_zero, one_smul])) h2,
      G.finiteEta_nonzero hT _ X c r]
    exact δ.finiteEta_replace hS hT w.input (fun m => w.good m.val) (fun m => w.coeff m.val) r _ _
  exact (h3 P hr he).trans ((h3 (P.withLoop 0) hr he).symm.trans
    (G.eta_classical_limit hT hG (P.withLoop 0) (zero_smul _ _) hF hr he))

include hT hG hF in
/-- **The interaction `δ W` defines a theory if and only if it solves the classical master
equation**, in every dimension. The hypotheses are those of `eta_variation`. -/
theorem consistent_iff : G.Consistent F ↔ G.selfBracket F = 0 := by
  refine ⟨fun h0 => h0.classical, fun h0 => ⟨hT, hG, hF, fun R _ _ P r hr he => Subtype.ext ?_⟩⟩
  rw [δ.eta_variation hS hT hG hW hp hF h P hr he, h0, zero_tmul, smul_zero]
  rfl

end OddSymmetry

end Symmetry

end PairingData

end Operator

end HTProof.Pairing
end
