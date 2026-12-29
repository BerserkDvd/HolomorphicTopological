module

public import HTProof.Examples.Consistency
public import HTProof.Fields.TreeDensities

/-!
# Terms with one loop

Layer D, for statement D6 of `SPEC.md`. Let the letters of a theory be of two types, such that only
letters of different types are paired, for example momenta and fields. Take words with at most one
letter of the first type.

* A matching which contributes to a bracket has at most as many pairs as there are words
  (`HolomorphicGauge.pairs_le`). So there is at most one loop, and the terms with one loop are the
  only ones which contain the loop parameter (`HolomorphicGauge.wordBracket_loop`).
* Without topological directions only the brackets of `H+1` words have terms with a loop
  (`HolomorphicGauge.loopPart_degree`).
* So eta of a density with such words is its value at the loop parameter zero, plus one term
  (`ChiralDefect.eta_loop`).

These facts are used for the holomorphic gauge theories in `HolomorphicGauge.lean`, for fields on a
defect in `ChiralDefect.lean`, and for theories with more fields in `AddedFields.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct
open scoped Classical

namespace HolomorphicGauge

variable {H n : ℕ}

section Bracket

variable {κ B R : Type} [Ring R] [Algebra ℂ R] {T : ℕ}

/-- Let every nonzero pairing be between a letter of type `β` and a letter which is not of type `β`,
and let every word have at most one letter of type `β`. Then a contributing matching has at most as
many pairs as there are words. If there are as many, each word has a letter of type `β`. -/
theorem pairs_le (G : PairingData κ H T) {β : κ → Prop} {X : B → JetWord κ H}
    (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))
    (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a')
    {M : B → Prop} (hM : ∀ i a, β ((X i).label a) → M i) (u : Fin (n + 1) → B)
    (p : Matching (JetWord.owner (X ∘ u)))
    (h : G.output (JetWord.labels (X ∘ u)) 1 p (tensorJets (JetWord.jets (X ∘ u))) ≠ 0) :
    p.val.card ≤ n + 1 ∧ (p.val.card = n + 1 → ∀ v, M (u v)) := by
  have hc := card_pairs_le p (fun r => β (JetWord.labels (X ∘ u) r))
    (Finset.univ.filter fun v => M (u v)) (fun f hf => by
      obtain ⟨i, hi, _, _, hb, _⟩ := G.output_ends _ _ p _ β hβ h f hf
      exact ⟨i, hi, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM _ _ hb⟩⟩)
    (PairingData.charge_unique X β hX u)
  have hu := Finset.card_filter_le Finset.univ fun v => M (u v)
  rw [Finset.card_univ, Fintype.card_fin] at hu
  refine ⟨hc.trans hu, fun hp v => (Finset.card_filter_eq_iff (s := Finset.univ)
    (p := fun v => M (u v))).mp ?_ v (Finset.mem_univ v)⟩
  rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- The terms with one loop in the bracket of `n+1` words, without coefficients. -/
def loopPart (G : PairingData κ H T) (x : Fin (n + 1) → JetWord κ H) : In G.odd H :=
  ∑ p : Matching (JetWord.owner x) with p.val.card = n + 1,
    G.realizeClass (JetWord.labels x ∘ freeLabel p)
      (G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)))

/-- If there is at most one loop, the bracket is the sum of its value at `ħ = 0` and the terms with
one loop. -/
theorem wordBracket_loop (G : PairingData κ H T) (hd : 0 < H + T) (x : Fin (n + 1) → JetWord κ H)
    (hx : ∀ p : Matching (JetWord.owner x), G.output (JetWord.labels x) 1 p
      (tensorJets (JetWord.jets x)) ≠ 0 → p.val.card ≤ n + 1) (t : Fin (n + 1) → ℕ)
    (r : Fin (n + 1) → R) (h : R) :
    G.wordBracket hd x t r h = G.wordBracket hd x t r 0 + loopPart G x ⊗ₜ[ℂ]
      (h * collect (JetWord.degree G.odd ∘ x) t r Finset.univ) := by
  rw [G.wordBracket_sum, G.wordBracket_sum, loopPart, Finset.sum_filter, sum_tmul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)) = 0
  · simp only [h0, map_zero, zero_tmul, ite_self, add_zero]
  · have hp := hx p h0
    split_ifs with h1
    · rw [h1, show loops (n + 1) (n + 1) = 1 by unfold loops; omega, pow_one, pow_one, zero_mul,
        tmul_zero, zero_add]
    · rw [show loops (n + 1) p.val.card = 0 by unfold loops; omega, pow_zero, pow_zero, zero_tmul,
        add_zero]

/-- Coefficients which are multiples of one parameter of parity zero. -/
theorem collect_smul (f : Fin n → ℕ) (c : Fin n → ℂ) (r : R) :
    collect f (fun _ => 0) (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  have h : koszulPairs (fun i j => interchange 0 (f j)) (indices (Finset.univ : Finset (Fin n))) =
      1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  have hl (l : List (Fin n)) : (l.map fun v => c v • r).prod = (l.map c).prod • r ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        smul_mul_smul_comm, pow_succ']
  rw [collect, h, one_smul, hl, indices_prod, indices, List.length_ofFn, Finset.card_univ,
    Fintype.card_fin]

/-- Without topological directions only `H+1` words can form a closed loop. -/
theorem loopPart_degree (G : PairingData κ H 0) (hH : 0 < H) (hn : n ≠ H)
    (x : Fin (n + 1) → JetWord κ H) : loopPart G x = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases h0 : G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)) = 0
  · rw [h0, map_zero]
  · refine absurd ?_ hn
    obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
    have h := laman_degree (H := d + 1) (T := 0) _ hH (G.output_support _ p _ h0).1
    rw [(Finset.mem_filter.mp hp).2, add_zero, Nat.add_sub_cancel] at h
    linarith

end Bracket

section Parameters

/-- The parameter `ħ r^(H+1)` is not zero in `ℂ[r, ħ]/(r, ħ)^(H+3)`. -/
theorem parameter_ne_zero (H : ℕ) :
    (Parameters.truncated (H + 3)).hbar * Parameters.coupling (H + 3) ^ (H + 1) ≠ 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.X 1) * Ideal.Quotient.mk _ (MvPolynomial.X 0) ^ _ ≠ 0
  rw [← map_pow, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, map_add, Finsupp.degree_single,
    Finsupp.degree_single]
  omega

/-- A vector vanishes if its product with a nonzero parameter vanishes. -/
theorem zero_of_tmul {M R : Type} [AddCommGroup M] [Module ℂ M] [Ring R] [Algebra ℂ R] {x : M}
    {r : R} (hr : r ≠ 0) (h : x ⊗ₜ[ℂ] r = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ r).mp hr)
  have h1 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hf

end Parameters

end HolomorphicGauge

namespace ChiralDefect

open HolomorphicGauge (loopPart loopPart_degree pairs_le wordBracket_loop)

section OneLoop

variable {ν B R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} {β : ν → Prop} {X : B → JetWord ν H}

/-- Coefficients which are multiples of one even parameter, if the nonzero ones have parity zero. -/
theorem collect_even (f t : Fin n → ℕ) (c : Fin n → ℂ) (ht : ∀ v, c v ≠ 0 → t v = 0) (r : R) :
    collect f t (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  by_cases h : ∀ v, c v ≠ 0
  · rw [funext fun v => ht v (h v)]
    exact HolomorphicGauge.collect_smul f c r
  · push Not at h
    obtain ⟨v, hv⟩ := h
    have h0 : ((indices (Finset.univ : Finset (Fin n))).map fun v => c v • r).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨v, (mem_indices _ _).mpr (Finset.mem_univ v),
        by rw [hv, zero_smul]⟩)
    rw [collect, h0, smul_zero, Finset.prod_eq_zero (Finset.mem_univ v) hv, zero_smul]

variable [Fintype B] (y : B → ℂ)

variable (X) in
/-- The sum of the terms with one loop in the brackets of `H+1` words `X i` with the coefficients
`y i`. -/
def loopTotal (G : PairingData ν H T) : In G.odd H :=
  ∑ u : Fin (H + 1) → B, (∏ v, y (u v)) • loopPart G (X ∘ u)

variable (G : PairingData ν H 0) (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))
  (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a') (hH : 0 < H)

include hβ hX

/-- Without topological directions the sum over the brackets of words with at most one letter of
type `β` is its value at `ħ = 0` plus the terms with one loop, which are of order `H+1`. -/
theorem finiteEta_loop (t : B → ℕ) (ht : ∀ i, y i ≠ 0 → t i = 0) (r h : R) {m : ℕ}
    (hm : H + 2 ≤ m) : G.finiteEta hH h X t (fun i => y i • r) m =
      G.finiteEta hH 0 X t (fun i => y i • r) m +
        ((H + 1).factorial : ℂ)⁻¹ • loopTotal X y G ⊗ₜ[ℂ] (h * r ^ (H + 1)) := by
  have h1 (k : ℕ) : G.etaOrder hH h X t (fun i => y i • r) k =
      G.etaOrder hH 0 X t (fun i => y i • r) k + ((k + 2).factorial : ℂ)⁻¹ •
        (∑ u : Fin (k + 2) → B, (∏ v, y (u v)) • loopPart G (X ∘ u)) ⊗ₜ[ℂ] (h * r ^ (k + 2)) := by
    rw [PairingData.etaOrder, PairingData.etaOrder, ← smul_add, sum_tmul,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    refine (wordBracket_loop G hH (X ∘ u) (fun p hp => (pairs_le (M := fun _ => True) G hβ hX
      (fun _ _ _ => trivial) u p hp).1) _ _ h).trans (congrArg _ ?_)
    rw [← smul_tmul', ← tmul_smul, ← mul_smul_comm]
    exact congrArg _ (congrArg _ (collect_even _ (t ∘ u) (y ∘ u) (fun v => ht (u v)) r))
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [PairingData.finiteEta, PairingData.finiteEta, Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_eq_single d (fun k _ hk => ?_)
    fun hd => absurd (Finset.mem_range.mpr (by omega)) hd)
  rw [Finset.sum_eq_zero fun u _ => smul_eq_zero_of_right _
    (loopPart_degree G hH (by omega) (X ∘ u)), zero_tmul, smul_zero]

/-- **Eta at one loop.** Without topological directions let the density `F` be the sum of the words
`X i` with the coefficients `y i`, with at most one letter of type `β` in each word. Then eta of
`F ⊗ r` is the sum of its value at `ħ = 0` and of the terms with one loop. -/
theorem eta_loop (hG : G.fields.Compatible) (P : Parameters R) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + 0) F) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)
    (hy : ∀ i, y i ≠ 0 → (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0))
    (hw : G.present X (fun i => y i • r) = G.localClass F ⊗ₜ[ℂ] r) :
    (G.eta hH hG P (G.coupling P hF hr he)).val =
      (G.eta hH hG (P.withLoop 0) (G.coupling (P.withLoop 0) hF hr he)).val +
        ((H + 1).factorial : ℂ)⁻¹ • loopTotal X y G ⊗ₜ[ℂ] (P.hbar * r ^ (H + 1)) := by
  let t (i : B) : ℕ := if (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0) then 0 else 1
  have ht (i) (hi : y i ≠ 0) : t i = 0 := ite_eq_left (hy i hi)
  have h0 : P.ideal ^ max P.bound (H + 2) = ⊥ :=
    P.nil_of_le (le_max_left P.bound (H + 2))
  have h1 (i) : (-1 : ℂ) ^ (JetWord.degree G.odd (X i) + t i) = (-1) ^ (H + 0) := by
    by_cases h : (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0)
    · rw [show t i = 0 from ite_eq_left h, add_zero, h]
    · rw [show t i = 1 from ite_eq_right h, pow_succ]
      rcases neg_one_pow_eq_or ℂ (JetWord.degree G.odd (X i)) with h2 | h2 <;>
        rcases neg_one_pow_eq_or ℂ (H + 0) with h3 | h3 <;> rw [h2, h3] at h ⊢ <;> simp at h ⊢
  have h2 (i) : y i • r ∈ P.ideal := (P.ideal.restrictScalars ℂ).smul_mem _ hr
  have h3 (i) : P.parity (y i • r) = (-1 : ℂ) ^ t i • y i • r := by
    by_cases hi : y i = 0
    · rw [hi, zero_smul, map_zero, smul_zero]
    · rw [ht i hi, map_smul, he, pow_zero, one_smul]
  rw [G.eta_eq hH hG P _ X t (fun i => y i • r) h0 h1 h2 h3 hw,
    G.eta_eq hH hG (P.withLoop 0) _ X t (fun i => y i • r) h0 h1 h2 h3 hw,
    finiteEta_loop y G hβ hX hH t ht r P.hbar (le_max_right _ _),
    show (P.withLoop 0).hbar = 0 from zero_smul _ _]

end OneLoop

end ChiralDefect

end HTProof.Pairing.Examples
end
