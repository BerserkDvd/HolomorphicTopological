module

public import HTProof.Fields.TreeLevel
public import HTProof.Uniform.Surfaces

/-!
# The brackets of products of words

Layer F, for statements M1 and M2 of `SPEC.md`, section 8. The bracket of `n` products of closed words with
coefficients is the sum over the matchings `p` of their letters with a Laman graph (`bracket`). The term of `p` has the
signs, the pairings and the operator of the graph as in the theory of the fields `φ_i` without indices. The remaining
letters are in the new words of M1, and the weight of the surface is in the place of the powers of the loop parameter.

The theorem `value_bracket` is about any theory which contains the entries of the matrices with the pairing of the trace
(`Names.Respects`). The value of the bracket is the sum of the brackets of the words in the entries, over all indices.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {H T n l : ℕ} {R : Type} [Ring R] [Algebra ℂ R]

/-- The names of the entries respect the pairings: the pairing of two entries in the theory `F` is that of the trace
of a product of two matrices. -/
def Names.Respects {τ : I → A} {G : PairingData ι H T} {F : PairingData ν H T} (e : Names q τ G.odd F.odd) : Prop :=
  ∀ y z, F.pair (e.name y) (e.name z) = if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then G.pair y.1.1 z.1.1 else 0

theorem Names.self_respects (G : PairingData ι H T) (τ : I → A) : (Names.self (q := q) (τ := τ) G).Respects :=
  fun _ _ => rfl

/-! ## The term of a matching without the pairings -/

/-- The operator of a matching with the signs, but without the pairings of the letters. The odd letters are at the
places `s`. -/
def shape {w : Fin l → Fin (n + 1)} (T : ℕ) (s : Finset (Fin l)) (p : Matching w) (P : Jets (Fin l) H) :
    JetClass (unused p).card H :=
  if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
    (diagonal (H + T) (n + 1) * signs s (grouped w) (grouped (rankOf p))) • jetClass _ _ (wickJet p T P)
  else 0

theorem output_shape (G : PairingData ι H T) {w : Fin l → Fin (n + 1)} (a : Fin l → ι) (c : ℂ) (p : Matching w)
    (P : Jets (Fin l) H) : G.output a c p P = (∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2)) •
      c ^ loops (n + 1) p.val.card • shape T (oddPlaces G.odd a) p P := by
  rw [PairingData.output, shape]
  split_ifs
  · have h1 : ∏ e ∈ p.val, G.fields.coeff a e = ∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2) :=
      Finset.prod_congr rfl fun e he => ite_eq_right (p.prop.ordered e he).ne
    rw [wickFactor, h1, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · rw [smul_zero, smul_zero]

/-! ## The bracket -/

variable (G : PairingData ι H T) (ε : ℂ) (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
  (c : Fin (n + 1) → Coeff A R)

/-- **The term of a matching** in the bracket of products of closed words with the coefficients `c`, whose parities are
`t`. The interaction `G.output` is that of the theory of the fields `φ_i`. It is zero unless the graph is Laman and a
letter remains. The number `ε` is a factor for every loop. -/
def bracketTerm (p : Matching (owner (lists x))) : Classes G.odd H ⊗[ℂ] Coeff A R :=
  traceClass G.odd H (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x))
    (G.output (labels (lists x)) ε p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ]
      (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ)

/-- **The bracket of products of closed words.** -/
def bracket : Classes G.odd H ⊗[ℂ] Coeff A R := ∑ p, bracketTerm G ε x t c p

variable {G}

/-- If the output of a matching is not zero, the matching is not empty, its graph is Laman, a letter remains, and the
new words are closed. -/
theorem output_ne_zero {G : PairingData ι H T} (hq : Opposite q G) {ε : ℂ} (x : Fin (n + 1) → TraceWord q H)
    (p : Matching (owner (lists x))) {Q : Jets (Fin (JetWord.size (lists x))) H}
    (h0 : G.output (labels (lists x)) ε p Q ≠ 0) :
    (p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty) ∧
      q.Closed (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) := by
  rw [output_shape] at h0
  refine ⟨?_, closed_newWords (closed_nextAll x) fun d hd => hq _ _ ?_⟩
  · by_contra h
    exact h0 (by rw [shape, ite_eq_right h, smul_zero, smul_zero])
  · exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_smul h0) d hd

/-- The value of words along a permutation, as a sum over the indices. -/
theorem value_traceClass {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ G.odd F.odd) (P : Parameters R)
    {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (K : JetClass k H) (C : Coeff A R) :
    value F e P (traceClass G.odd H i π K ⊗ₜ[ℂ] C) = traceSum i π fun y =>
      F.realizeClass (e.name ∘ y) K ⊗ₜ[ℂ] (P.hbar ^ (cycleCount π - 1) * Coeff.value P (sizes τ) C) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [value_tmul, classValue_traces F e _ h, map_sum, traceSum_closed h]
  rfl

theorem oddPlaces_entries {τ : I → A} {F : PairingData ν H T} (e : Names q τ G.odd F.odd) {i : Fin l → ι}
    {π : Perm (Fin l)} (h : q.Closed i π) (r : Typed τ (q.src ∘ i)) :
    oddPlaces F.odd (e.name ∘ entries h r) = oddPlaces G.odd i :=
  Finset.filter_congr fun s _ => by
    rw [Function.comp_apply, e.odd_eq]
    rfl

/-- **The sum over all indices of the brackets of the words in the entries of the matrices**, for arbitrary coefficients
`b v`. It is the sum over the matchings `p` of the interactions of the output of `p` in the theory of the fields `φ_i`,
with the remaining letters as entries of matrices along the new words. Every closed index line gives the number of the
indices of its type. The loop parameter is `ε ħ`. -/
theorem sum_wordBracket {τ : I → A} [Fintype I] {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (he : e.Respects)
    (hq : Opposite q G) (ħ : R) (hd : 0 < H + T) (b : Fin (n + 1) → R) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label), F.wordBracket hd (fun v => (x v).entry e (r v)) t b (ε • ħ) =
      ∑ p : Matching (owner (lists x)), traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
        F.realizeClass (e.name ∘ y) (G.output (labels (lists x)) ε p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ]
          ((∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) q (labels (lists x)) c)) •
            (ħ ^ loops (n + 1) p.val.card * collect (degree G.odd ∘ lists x) t b Finset.univ)) := by
  let a := labels (lists x)
  let hσ := closed_nextAll x
  let Q := tensorJets (jets (lists x))
  let f := degree G.odd ∘ lists x
  -- the function of the remaining letters and of the coefficient
  let Φ (p : Matching (owner (lists x))) (y : Fin (unused p).card → Entry q τ) : R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
    ε ^ loops (n + 1) p.val.card • TensorProduct.mk ℂ _ R (F.realizeClass (e.name ∘ y)
      (shape T (oddPlaces G.odd a) p Q))
  let term (b : Fin (JetWord.size (lists x)) → ν) (s : R) (p : Matching (owner (lists x))) : In F.odd H ⊗[ℂ] R :=
    F.realizeClass (b ∘ freeLabel p) (F.output b 1 p Q) ⊗ₜ[ℂ] ((ε • ħ) ^ loops (n + 1) p.val.card * s)
  have h2 (r : Typed τ (q.src ∘ a)) (s : R) (p : Matching (owner (lists x))) : term (e.name ∘ entries hσ r) s p =
      (∏ d ∈ p.val, F.pair (e.name (entries hσ r (ofLex d).1)) (e.name (entries hσ r (ofLex d).2))) •
        Φ p (entries hσ r ∘ freeLabel p) (ħ ^ loops (n + 1) p.val.card * s) := by
    dsimp only [term, Φ]
    rw [output_shape, oddPlaces_entries e hσ, one_pow, one_smul, map_smul, ← smul_tmul', smul_pow, smul_mul_assoc,
      tmul_smul]
    rfl
  have h1 (r : ∀ v, Typed τ (q.src ∘ (x v).label)) :
      F.wordBracket hd (fun v => (x v).entry e (r v)) t b (ε • ħ) = ∑ p : Matching (owner (lists x)),
        (∏ d ∈ p.val, F.pair (e.name (entries hσ (joinIndices x r) (ofLex d).1))
          (e.name (entries hσ (joinIndices x r) (ofLex d).2))) •
            Φ p (entries hσ (joinIndices x r) ∘ freeLabel p) (ħ ^ loops (n + 1) p.val.card *
              collect f t b Finset.univ) := by
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => h2 (joinIndices x r) _ p)
    refine (PairingData.wordBracket_sum (G := F) hd _ t b _).trans ?_
    exact congrArg₂ (fun b s => ∑ p, term b s p) (labels_entry x e r)
      (congrArg (fun f => collect f t b Finset.univ) (funext fun v => (x v).degree_entry e (r v)))
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (sum_matching_of x p (fun _ => G.pair) (fun _ y z => F.pair (e.name y) (e.name z)) (fun _ => he) (fun _ => hq)
    (Φ p) _).trans ?_
  rw [← traceSum_smul]
  refine congrArg (traceSum _ _) (funext fun y => ?_)
  rw [output_shape, (F.realizeClass (e.name ∘ y)).map_smul, (F.realizeClass (e.name ∘ y)).map_smul, ← smul_tmul',
    ← smul_tmul']
  rfl

/-- **The value of the bracket** is the sum over all indices of the brackets of the words in the entries of the
matrices. The loop parameter of these is `ε ħ`. -/
theorem value_bracket {τ : I → A} [Fintype I] {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (he : e.Respects)
    (hq : Opposite q G) (P : Parameters R) (hd : 0 < H + T) :
    value F e P (bracket G ε x t c) = ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label),
      F.wordBracket hd (fun v => (x v).entry e (r v)) t
        (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) (ε • P.hbar) := by
  rw [sum_wordBracket ε x t e he hq P.hbar hd, bracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : G.output (labels (lists x)) ε p (tensorJets (jets (lists x))) = 0
  · rw [bracketTerm, h0, map_zero, zero_tmul, map_zero]
    exact (Finset.sum_eq_zero fun y _ => (congrArg (· ⊗ₜ[ℂ] _) (map_zero _)).trans (zero_tmul _ _)).symm
  obtain ⟨⟨hp, hL, hk⟩, hc⟩ := output_ne_zero hq x p h0
  rw [bracketTerm, value_traceClass F e P hc]
  refine congrArg (traceSum _ _) (funext fun y => congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  exact (weight_matching x p (hL.connected hd (Finset.card_pos.mpr hp)) (Finset.card_pos.mpr hk) P _ t c).symm

/-! ## Tuples -/

/-- The sum over tuples of pairs of an index and an element of a set which depends on it. -/
theorem sum_tuples {B : Type} [Fintype B] {S : B → Type} [∀ i, Fintype (S i)] {m : ℕ} {M : Type*} [AddCommMonoid M]
    (Θ : (Fin m → Σ i, S i) → M) :
    ∑ u, Θ u = ∑ u : Fin m → B, ∑ r : ∀ v, S (u v), Θ fun v => ⟨u v, r v⟩ := by
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv ⟨fun u => ⟨fun v => (u v).1, fun v => (u v).2⟩, fun u v => ⟨u.1 v, u.2 v⟩, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl

end HTProof.Uniform
end
