module

public import HTProof.Examples.Consistency

/-!
# Quantum mechanics with one constraint

Layer D, statement D6 of `SPEC.md`. Let there be no holomorphic direction, and let `c` be an odd
field. A density defines a theory if each of its words contains `c` and no letter which is paired
with `c` (`unpairedLetter`). Indeed eta is a sum over the contractions of two or more words, and
the letters `c` are never contracted. So the product of the remaining letters contains `c` at
least twice. It is zero, because the letters have no derivatives and `c² = 0`. The weights of the
graphs do not matter.

The main example is topological quantum mechanics, `(H,T) = (0,1)`, with the even coordinates
`q_i, p_i` of a phase space, a ghost `c` and its antighost `b`. The density is `c h(q,p)` for any
polynomial `h` (`oneConstraint`). This is quantum mechanics with the constraint `h = 0`. The BRST
charge is `c h`, and the one-form component of `c` is the Lagrange multiplier. For `h = ∑ p_i²` it
is the worldline theory of a massless particle, and for `h = ∑ q_i p_i - k` it is quantum mechanics
with the gauge group `ℂ^×` at level `k`.

The words of this density are not at tree level in general, so the theorem does not follow from
those of `TreeLevel.lean`. At `(0,1)` the connected Laman graphs have two vertices and any number
`m ≥ 1` of edges. The weight is zero if the number `m-1` of loops is odd (`Graph.I_odd_loops`). If
it is even the weight is `±2^(1-m)`, so every even number of loops occurs in the brackets of
suitable words. Up to a factor and constants, eta is the square of the density for the Moyal
product (Gaiotto–Kulp–Wu, arXiv:2403.13049, section "Brackets in Topological Quantum Mechanics").
That the quantum master equation is `[F, F] = 0` for this product is Theorem 3.10 of Grady–Li–Li,
arXiv:1507.01812, there on the circle. The value of the weight and the relation with the Moyal
product are not proved in this library, and they are not used here.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial
open scoped Classical

namespace OneConstraint

section Words

variable {ι : Type} (odd : ι → Bool) {H n : ℕ} {c : ι} (hc : odd c = true)

include hc

/-- The square of an odd jet is zero. -/
theorem jet_sq (q : Fin H → ℕ) : jet odd c q * jet odd c q = 0 := by
  have h := commute odd c c q q
  rw [exchange, ite_eq_left ⟨hc, hc⟩, neg_one_smul] at h
  linear_combination (norm := module) (2⁻¹ : ℂ) • h

/-- An odd jet times a word which contains this jet is zero. -/
theorem jet_mul_word (q : Fin H → ℕ) (a : Fin n → ι) (p : Fin n → Fin H → ℕ) (r : Fin n)
    (hr : a r = c) (hq : p r = q) : jet odd c q * product odd a p = 0 := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    rw [product_succ, ← mul_assoc]
    induction r using Fin.cases with
    | zero => rw [hr, hq, jet_sq odd hc, zero_mul]
    | succ r =>
      rw [commute, smul_mul_assoc, mul_assoc, ih (a ∘ Fin.succ) (p ∘ Fin.succ) r hr hq, mul_zero,
        smul_zero]

/-- A word which contains the same odd jet twice is zero. -/
theorem word_twice (a : Fin n → ι) (p : Fin n → Fin H → ℕ) {r s : Fin n} (h : r ≠ s)
    (hr : a r = c) (hs : a s = c) (hp : p r = p s) : product odd a p = 0 := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    rw [product_succ]
    induction r using Fin.cases with
    | zero =>
      induction s using Fin.cases with
      | zero => exact absurd rfl h
      | succ s => rw [hr, jet_mul_word odd hc (p 0) (a ∘ Fin.succ) (p ∘ Fin.succ) s hs hp.symm]
    | succ r =>
      induction s using Fin.cases with
      | zero => rw [hs, jet_mul_word odd hc (p 0) (a ∘ Fin.succ) (p ∘ Fin.succ) r hr hp]
      | succ s =>
        rw [ih (a ∘ Fin.succ) (p ∘ Fin.succ) (fun he => h (congrArg _ he)) hr hs hp, mul_zero]

end Words

section Bracket

open PairingData JetWord

variable {ι : Type} {T n : ℕ} (G : PairingData ι 0 T) {c : ι} (hc : G.odd c = true)

include hc

/-- Without holomorphic directions the letters have no derivatives. So every operator on a list of
letters which contains the odd letter `c` twice is zero. -/
theorem realizeClass_twice (a : Fin n → ι) {r s : Fin n} (h : r ≠ s) (hr : a r = c) (hs : a s = c)
    (y : JetClass n 0) : G.realizeClass a y = 0 := by
  obtain ⟨P, rfl⟩ := Submodule.mkQ_surjective _ y
  have hw := word_twice (H := 0) G.odd hc a (fun _ => 0) h hr hs rfl
  have hP : (G.fields.letters a).realize P = 0 := by
    rw [eq_C_of_isEmpty P]
    exact (Letters.realize_monomial _ 0 _).trans ((congrArg _ hw).trans (smul_zero _))
  exact (G.realizeClass_apply a P).trans (by rw [hP, map_zero, map_zero])

/-- If each word contains `c` and no letter which is paired with `c`, no matching contributes to
the bracket of two or more words. -/
theorem realize_output (hG : G.fields.Compatible) (x : Fin (n + 2) → JetWord ι 0)
    (hx : ∀ i, (∃ r, (x i).label r = c) ∧ ∀ r, G.pair c ((x i).label r) = 0) (z : ℂ)
    (p : Matching (JetWord.owner x)) (P : Jets (Fin (size x)) 0) :
    G.realizeClass (labels x ∘ freeLabel p) (G.output (labels x) z p P) = 0 := by
  by_cases h0 : G.output (labels x) z p P = 0
  · rw [h0, map_zero]
  have hl (j : Fin (size x)) : G.pair c (labels x j) = 0 := (hx _).2 _
  have hl' (j : Fin (size x)) : G.pair (labels x j) c = 0 :=
    (hG c (labels x j)).trans (mul_eq_zero_of_right _ (hl j))
  have hf (j : Fin (size x)) (hj : labels x j = c) : j ∈ Set.range (freeLabel p) := by
    rw [freeLabel, Finset.range_orderEmbOfFin]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun e he h => G.output_pairs _ z p P h0 e he ?_⟩
    rcases Finset.mem_insert.mp h with h | h
    · rw [← h, hj, hl]
    · rw [← Finset.mem_singleton.mp h, hj, hl']
  have hu (i : Fin (n + 2)) : ∃ r, labels x (freeLabel p r) = c ∧
      JetWord.owner x (freeLabel p r) = i := by
    obtain ⟨s, hs⟩ := (hx i).1
    obtain ⟨r, hr⟩ := hf (place x i s) ((labels_place x i s).trans hs)
    exact ⟨r, by rw [hr, labels_place, hs], by rw [hr, owner_place]⟩
  obtain ⟨r, hr, hr'⟩ := hu 0
  obtain ⟨s, hs, hs'⟩ := hu 1
  refine realizeClass_twice G hc (labels x ∘ freeLabel p) (fun h => ?_) hr hs _
  rw [h, hs'] at hr'
  exact one_ne_zero hr'

end Bracket

section PhaseSpace

variable {β : Type}

/-- The ghost `c` is odd and the coordinates `q_i` are even. In dimension one their momenta `b` and
`p_i` have the same parities. -/
def constraintOdd (β : Type) : Unit ⊕ β → Bool := Sum.elim (fun _ => true) fun _ => false

/-- The coordinates `q_i` (`Sum.inl i`) and `p_i` (`Sum.inr i`) of the phase space. -/
def coordinate (i : β ⊕ β) : Alg (cotangentOdd 0 1 (constraintOdd β)) 0 :=
  jet _ (i.map .inr .inr) 0

/-- The coordinates of the phase space are even. -/
theorem coordinate_even (i : β ⊕ β) :
    cotangentOdd 0 1 (constraintOdd β) (i.map .inr .inr) = false := by
  cases i <;> rfl

/-- The coordinates of the phase space commute. -/
theorem coordinate_commute (i j : β ⊕ β) :
    coordinate i * coordinate j = coordinate j * coordinate i := by
  rw [coordinate, coordinate, commute, exchange, coordinate_even, ite_eq_right (by simp), one_smul]

/-- A polynomial `h(q,p)` as an operator. -/
def phasePolynomial : MvPolynomial (β ⊕ β) ℂ →ₐ[ℂ] Alg (cotangentOdd 0 1 (constraintOdd β)) 0 :=
  centralEval coordinate coordinate_commute

/-- The operator `h(q,p)` is even. -/
theorem phasePolynomial_even (h : MvPolynomial (β ⊕ β) ℂ) :
    Homogeneous _ 0 (phasePolynomial h) := by
  change reflectFields _ 0 _ = _
  rw [pow_zero, one_smul]
  refine fixed_centralEval _ coordinate_commute (reflectFields _ 0) (fun i => ?_) h
  rw [coordinate, reflect_jet, fieldSign, coordinate_even]
  exact one_smul _ _

end PhaseSpace

end OneConstraint

open OneConstraint

/-- **An odd letter which is not contracted.** Without holomorphic directions a density defines a
theory if each of its words contains the odd letter `c` and no letter which is paired with `c`. -/
theorem unpairedLetter {ι : Type} {T : ℕ} {G : PairingData ι 0 T} (hT : 1 ≤ T)
    (hG : G.fields.Compatible) {c : ι} (hc : G.odd c = true) {F : Alg G.odd 0}
    (hF : Homogeneous G.odd T F)
    (hw : F ∈ wordSpan G.odd fun _ a => (∃ r, a r = c) ∧ ∀ r, G.pair c (a r) = 0) :
    G.Consistent F := by
  have hF : Homogeneous G.odd (0 + T) F := by rwa [zero_add]
  refine ⟨by omega, hG, hF, fun R _ _ P r hr he => Subtype.ext ?_⟩
  obtain ⟨w, rfl⟩ := exists_words G.odd hw hF
  rw [G.eta_eq _ hG P _ w.input (fun _ => 0) (fun i => w.coeff i.val • r) P.nil
    (G.degree_input w) (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (G.present_input w r)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PairingData.etaOrder, Finset.sum_eq_zero, smul_zero]
  intro e _
  rw [PairingData.wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [realize_output G hc hG _ (fun i => w.good (e i).val), TensorProduct.zero_tmul]

/-- **Quantum mechanics with one constraint.** In dimension one let `c, b` be odd with
`⟨b,c⟩ = ⟨c,b⟩ = 1`, and let `q_i, p_i` be even with `⟨p_i,q_i⟩ = 1 = -⟨q_i,p_i⟩`. The density
`c h(q,p)` defines a theory for every polynomial `h`. -/
theorem oneConstraint {β : Type} (h : MvPolynomial (β ⊕ β) ℂ) :
    (cotangent 0 1 (constraintOdd β)).Consistent
      (jet _ (.inl (.inl ())) 0 * phasePolynomial h) := by
  refine unpairedLetter le_rfl (cotangent_compatible _ _ _) (c := .inl (.inl ())) rfl
    ((homogeneous_jet _ _ 0).mul (phasePolynomial_even h)) ?_
  refine jet_mul_wordSpan _ _ _ (fun n a ha => ⟨⟨0, rfl⟩, Fin.cases rfl fun r => ?_⟩)
    (adjoin_wordSpan _ (Set.range (Sum.map .inr .inr))
      (Algebra.adjoin_mono ?_ (centralEval_mem _ coordinate_commute h)))
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, 0, rfl⟩
  · obtain ⟨i, hi⟩ := ha r
    rw [Fin.cons_succ, ← hi]
    cases i with
    | inl i => rfl
    | inr i => exact ite_eq_right Sum.inl_ne_inr

end HTProof.Pairing.Examples
end
