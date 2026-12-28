module

public import HTProof.Examples.LoopMatching
public import HTProof.Fields.ClosedLoop

/-!
# The value of a closed loop

Layer D, statement D6 of `SPEC.md`. Let `T = 0`, let `f` be a field with the momentum `b`, and let
`c_0, …, c_H` be odd fields. In the bracket of the `H+1` words `b c_v f` consider the matchings in
which the words are joined to one closed loop: the letter `b` of the word `v` is paired with the
letter `f` of the word `σ v`, where `σ` is a cycle through all words. All of them have the value

  `± ε / H! [∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} c_H]`   (`HolomorphicGauge.loop_value`)

with the sign `+` for odd `f` and `-` for even `f`. Here `ε = -1` if `4` divides `H` and `ε = 1` if
not (`HolomorphicGauge.anomalySign`). These are the signs of eta in Lean. The sign `χ` of `SPEC.md`,
which is `(-1)^(H/2)` for `H` even and one loop, replaces `ε` by `(-1)^(H+1)`. (This is a
computation by hand.)

The proof goes as follows.

* By a permutation of the words and because the class of the operator is symmetric in the fields
  `c_v`, it is enough to know one of these matchings (`term_words`, `gradientDet_symmetric`). In the
  standard one the letter `b` of each word is paired with the letter `f` of the word before it.
* Its graph is a closed loop with the edges in the order of the words. So its weight at zero shift
  is `(-1)^H det λ / H!`, with the momenta `λ` of all words but the last (`applyI_closedLoop`,
  `rest_standard`).
* Its Wick sign is a count of inversions (`loopSign_standard`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.HolomorphicGauge

open Operator Koszul TensorProduct
open Abelian (Place vertex kind site loopSign loopSign_not vertex_site site_eq site_lt crossings
  crossings_one crossings_ghost crossings_equal crossings_mutual rank_zero rank_one rank_two
  signs_eq)
open scoped Classical

section Standard

variable {H : ℕ} {p : Pairings H H} {J : Fin (H + 1) ≃ Fin p.val.card}
  (hJ : Follows p (finRotate (H + 1))⁻¹ J)

include hJ

/-- The pairs of the standard loop: the letter `0` of the first word with the letter `2` of the last
one, and then the letter `2` of each word with the letter `0` of the next one. -/
theorem label_zero : label p (J 0) = toLex (site 0 0, site (Fin.last H) 2) := by
  rw [hJ, rotate_inv_zero, ite_eq_right (Fin.not_lt_zero _)]

theorem label_succ (v : Fin H) : label p (J v.succ) = toLex (site v.castSucc 2, site v.succ 0) := by
  rw [hJ, rotate_inv_succ, ite_eq_left v.castSucc_lt_succ]

/-- The pairs of the standard loop are in the order of the words. -/
theorem standard_strictMono : StrictMono J := by
  intro v u h
  obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt h)
  refine (label p).lt_iff_lt.mp (Prod.Lex.lt_iff.mpr (.inl ?_))
  rw [label_succ hJ]
  refine Fin.cases (fun h => ?_) (fun v h => ?_) v h
  · rw [label_zero hJ]
    refine site_lt.mpr ?_
    rcases Fin.eq_zero_or_eq_succ u.castSucc with h0 | ⟨w, h0⟩
    · exact .inr ⟨h0.symm, by decide⟩
    · exact .inl (h0 ▸ Fin.succ_pos _)
  · rw [label_succ hJ]
    exact site_lt.mpr (.inl (Fin.succ_lt_succ_iff.mp h))

/-- All pairs but the first go from `σ v` to `v`. -/
theorem standard_ends : (∏ v, if (graph p).src (J v) = v then 1 else (-1 : ℂ) ^ H) = (-1) ^ H := by
  have h0 : (graph p).src (J 0) = 0 := by
    change vertex (ofLex (label p (J 0))).1 = _
    rw [label_zero hJ]
    exact vertex_site _ _
  have hs (v : Fin H) : (graph p).src (J v.succ) ≠ v.succ := by
    change vertex (ofLex (label p (J v.succ))).1 ≠ _
    rw [label_succ hJ]
    exact (vertex_site _ _).trans_ne v.castSucc_lt_succ.ne
  rw [Fin.prod_univ_succ, ite_eq_left h0, one_mul]
  simp only [hs, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul]
  rcases Nat.even_or_odd H with h | h
  · rw [h.neg_one_pow, (h.mul_right _).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

/-- The value of the standard loop without its sign. -/
theorem rest_standard {ι : Type} (G : PairingData ι H 0) (c : Fin (H + 1) → ι) :
    rest G p c = (H.factorial : ℂ)⁻¹ • G.localClass (gradientDet G.odd c) := by
  have hj := hJ.joined
  have hc := hJ.card
  have hL := hJ.closedLoop (rotate_cycle H)
  let F {k : ℕ} (f : Fin k → Place H H) : In G.odd H :=
    G.realizeClass (fun r => c (vertex (f r))) (jetClass _ _ (vertexDet (vertex ∘ f)))
  have h1 : rest G p c = (H.factorial : ℂ)⁻¹ • F (freeLabel p) := by
    have hw : wickJet p 0 (tensorJets (JetWord.jets (Abelian.shape H H))) =
        ((-1) ^ H * (H.factorial : ℂ)⁻¹) • vertexDet (vertex ∘ freeLabel p) := by
      rw [jets_one, ← standard_ends hJ]
      change applyI (graph p) 0 (freeOwner p) (arrange p 1) = _
      rw [map_one, applyI_closedLoop hL (standard_strictMono hJ)]
      rfl
    have hs (x : ℂ) : diagonal (H + 0) (H + 1) * ((-1 : ℂ) ^ H * x) = x := by
      rw [diagonal, ← mul_assoc, ← pow_add, Even.neg_one_pow, one_mul]
      simp only [add_zero, Nat.add_sub_cancel]
      rw [Nat.even_add, Nat.even_mul, Nat.even_mul]
      tauto
    rw [rest, ite_eq_left ⟨Finset.card_pos.mp (by omega), hL.laman, _, (mem_unused hj hc _).mpr
      ⟨0, rfl⟩⟩, hw]
    simp only [map_smul, smul_smul, hs]
    rfl
  have h2 : F (fun v : Fin (H + 1) => site v 1) = G.localClass (gradientDet G.odd c) := by
    have hv : vertex ∘ (fun v => site v 1 : Fin (H + 1) → Place H H) = id :=
      funext fun v => vertex_site v 1
    have hc : (fun v => c (vertex (site v 1 : Place H H))) = c :=
      funext fun v => congrArg c (vertex_site v 1)
    change G.realizeClass (fun v => c (vertex (site v 1 : Place H H)))
      (jetClass _ _ (vertexDet (vertex ∘ fun v => site v 1))) = _
    rw [hv, hc, vertexDet_id, PairingData.localClass_gradientDet]
  rw [h1, freeLabel_loop hj hc F, h2]

end Standard

section Sign

/-- The sign of the anomaly at one loop: `-1` if `4` divides `H`, and `1` otherwise. -/
def anomalySign (H : ℕ) : ℂ := if 4 ∣ H then -1 else 1

theorem anomalySign_ne_zero (H : ℕ) : anomalySign H ≠ 0 := by
  unfold anomalySign
  split_ifs <;> norm_num

theorem prod_le_sign (m : ℕ) :
    (∏ v : Fin (2 * m + 1), ∏ u, if v ≤ u then (-1 : ℂ) else 1) = (-1) ^ (m + 1) := by
  have step (N : ℕ) : (∏ v : Fin (N + 1), ∏ u, if v ≤ u then (-1 : ℂ) else 1) =
      (-1) ^ (N + 1) * ∏ v : Fin N, ∏ u, if v ≤ u then (-1 : ℂ) else 1 := by
    rw [Fin.prod_univ_succ]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_le_succ_iff]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, step, step, ih,
      Odd.neg_one_pow ⟨m + 1, by ring⟩, Even.neg_one_pow ⟨m + 1, by ring⟩, pow_succ _ (m + 1)]
    ring

variable {H : ℕ} {p : Pairings H H} {J : Fin (H + 1) ≃ Fin p.val.card}
  (hJ : Follows p (finRotate (H + 1))⁻¹ J)

include hJ

/-- The sign of the standard loop of an odd field. -/
theorem loopSign_standard (hH : 0 < H) :
    loopSign p (finRotate (H + 1))⁻¹ (antighostOdd H) true = anomalySign H := by
  have hg := (hJ.closedLoop (rotate_cycle H)).connected
  let K := crossings (rankOf p)
  have h0 : K 0 0 = 1 := Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun u _ =>
    ite_eq_right fun h => by
      rw [rank_zero hJ, rank_zero hJ, Fin.castSucc_lt_castSucc_iff,
        (standard_strictMono hJ).lt_iff_lt] at h
      have h' := h.1.resolve_right fun h => absurd h.2 (by decide)
      exact h'.not_gt h.2
  have h1 : K 1 0 * K 1 2 = _ := crossings_ghost hJ
  have h2 : K 0 0 * K 2 2 = _ := crossings_equal hJ hg
  have h3 : K 0 2 * K 2 0 * _ = 1 := crossings_mutual hJ
  have hs (a : Bool) : loopSign p (finRotate (H + 1))⁻¹ a true =
      signs (oddPlaces ![a, true, true] kind) (grouped vertex) (grouped (rankOf p)) := by
    rw [loopSign]
    simp
  rw [hs, signs_eq]
  rcases Nat.even_or_odd' H with ⟨m, rfl | rfl⟩
  · have ho : antighostOdd (2 * m) = false := by
      have h : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      simp [antighostOdd, h]
    have h4 : K 1 2 = (-1) ^ (m + 1) := by
      rw [← prod_le_sign]
      refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun u _ => ?_
      obtain ⟨w, rfl⟩ := (finRotate (2 * m + 1))⁻¹.surjective u
      rw [rank_two hJ, rank_one hJ]
      simp [Fin.castSucc_lt_last, le_iff_lt_or_eq]
    have h5 : K 2 2 = 1 := by
      rw [h0, one_mul] at h2
      rw [h2, Odd.neg_one_pow ⟨m, rfl⟩, neg_neg]
    have h6 (k : Fin 3) : K k 1 = 1 := crossings_one hJ k
    rw [ho]
    simp only [Fin.prod_univ_three, Matrix.cons_val, Bool.false_eq_true, false_and, and_false,
      ↓reduceIte, and_self, one_mul, mul_one]
    change K 1 1 * K 1 2 * (K 2 1 * K 2 2) = _
    rw [h6, h6, h5, h4, one_mul, mul_one, mul_one, anomalySign]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ite_eq_left ⟨k, by ring⟩, Odd.neg_one_pow ⟨k, rfl⟩]
    · rw [ite_eq_right (by omega), Even.neg_one_pow ⟨k + 1, by ring⟩]
  · have ho : antighostOdd (2 * m + 1) = true := by simp [antighostOdd]
    have h5 : ¬4 ∣ 2 * m + 1 := by omega
    have h6 (k : Fin 3) : K k 1 = 1 := crossings_one hJ k
    have h7 : (∏ v, if (finRotate (2 * m + 1 + 1))⁻¹ v < v then (-1 : ℂ) else 1) = -1 := by
      rw [Fin.prod_univ_succ, rotate_inv_zero]
      simp only [rotate_inv_succ, Fin.castSucc_lt_succ, ↓reduceIte, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [Odd.neg_one_pow ⟨m, rfl⟩, ite_eq_right (Fin.not_lt_zero _), one_mul]
    rw [h7] at h3
    have h8 : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    rw [h8] at h1 h2
    rw [ho, anomalySign, ite_eq_right h5]
    simp only [Fin.prod_univ_three, Matrix.cons_val, and_self, ↓reduceIte]
    change K 0 0 * K 0 1 * K 0 2 * (K 1 0 * K 1 1 * K 1 2) * (K 2 0 * K 2 1 * K 2 2) = 1
    rw [h6, h6, h6]
    linear_combination K 0 0 * K 2 2 * (K 0 2 * K 2 0) * h1 + K 0 2 * K 2 0 * h2 + h3

end Sign

section Words

variable {ι : Type} {H n : ℕ} {G : PairingData ι H 0} {b f : ι} (hb : G.pair b f = 1)
  {c : Fin (n + 1) → ι} (hc : ∀ v, G.odd (c v) = true)

include hb in
/-- The parity of the momentum of a field. -/
theorem odd_momentum : G.odd b = (G.odd f ^^ decide (Odd (H + 0 - 1))) := by
  have hp := G.parity b f (by rw [hb]; exact one_ne_zero)
  by_cases h : Odd (H + 0 - 1)
  · rw [h.neg_one_pow] at hp
    rw [decide_eq_true h]
    cases hb : G.odd b <;> cases hf : G.odd f <;> simp [hb, hf] at hp ⊢ <;> norm_num at hp
  · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow] at hp
    rw [decide_eq_false h]
    cases hb : G.odd b <;> cases hf : G.odd f <;> simp [hb, hf] at hp ⊢ <;> norm_num at hp

include hb hc in
/-- The words `b c f` have the parity of `H`. -/
theorem letters_parity (hH : 0 < H) : Koszul.Parity
    (oddPlaces G.odd (letters (fun _ => b) c fun _ => f : Place H n → ι)) vertex (H + 0) := by
  intro v
  have key (P : Fin (n + 1) → Prop) {h : ∀ u, Decidable (P u ∧ u = v)} :
      (∏ u, if P u ∧ u = v then (-1 : ℂ) else 1) = if P v then -1 else 1 := by
    rw [Finset.prod_eq_single v (fun u _ hu => ite_eq_right fun h => hu h.2)
      fun h => absurd (Finset.mem_univ _) h]
    simp
  rw [← Abelian.word_parity hH (G.odd f), ← odd_momentum hb, count, ← Finset.prod_const,
    Finset.prod_filter, oddPlaces, Finset.prod_filter, Abelian.prod_place]
  simp only [letters_site, vertex_site, ← ite_and, Fin.prod_univ_three, key]
  simp only [Matrix.cons_val, hc v]
  by_cases h1 : G.odd b = true <;> by_cases h2 : G.odd f = true <;> simp [h1, h2, pow_succ]

/-- A term with a closed loop of the field `f` with the momentum `b` and with the free letters
`c`. -/
theorem term_field (hG : G.fields.Compatible) (hH : 0 < H) (hb : G.pair b f = 1)
    (hc : ∀ v, G.odd (c v) = true) {p : Pairings H n} {σ : Equiv.Perm (Fin (n + 1))}
    {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) :
    term G (letters (fun _ => b) c fun _ => f) p =
      loopSign p σ (G.odd b) (G.odd f) • rest G p c := by
  rw [term_loop G hJ.joined hJ.card, factor_loop G hJ hG hH (fun _ => rfl) hc fun _ => rfl]
  simp [hb]

end Words

section Loop

variable {ι : Type} {H : ℕ} {G : PairingData ι H 0} (hG : G.fields.Compatible) (hH : 0 < H)
  {b f : ι} (hb : G.pair b f = 1) {c : Fin (H + 1) → ι} (hc : ∀ v, G.odd (c v) = true)
  {p : Pairings H H} {σ : Equiv.Perm (Fin (H + 1))} {J : Fin (H + 1) ≃ Fin p.val.card}
  (hJ : Follows p σ J)

include hG hH hb hc hJ

/-- **The value of a closed loop.** Let `f` be a field with the momentum `b`, and `c_0, …, c_H` odd
fields. Every closed loop of `f` through the `H+1` words `b c_v f` has the value

  `± ε / H! · [∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} · c_H]`,

with the sign `+` for odd `f` and `-` for even `f`, and `ε = -1` if `4` divides `H`, `ε = 1` if
not. The left side is the term of these words in the bracket (`term_field`). -/
theorem loop_value (hσ : ∀ u v, σ.SameCycle u v) :
    loopSign p σ (G.odd b) (G.odd f) • rest G p c =
      ((if G.odd f = true then 1 else -1) * anomalySign H * (H.factorial : ℂ)⁻¹) •
        G.localClass (gradientDet G.odd c) := by
  have hr := rotate_cycle H
  obtain ⟨q, K, hK⟩ := exists_follows (H := H) (sameCycle_ne hH hr)
  have h1 (c : Fin (H + 1) → ι) :
      loopSign q (finRotate (H + 1))⁻¹ (G.odd b) (G.odd f) • rest G q c =
        ((if G.odd f = true then 1 else -1) * anomalySign H * (H.factorial : ℂ)⁻¹) •
          G.localClass (gradientDet G.odd c) := by
    have hs : loopSign q (finRotate (H + 1))⁻¹ (G.odd b) (G.odd f) =
        (if G.odd f = true then 1 else -1) * anomalySign H := by
      have hg := (hK.closedLoop hr).connected
      rw [← loopSign_standard hK hH, odd_momentum hb, antighostOdd]
      cases G.odd f
      · have h := loopSign_not hK hg (true ^^ decide (Odd (H + 0 - 1))) true
        rw [← Bool.not_xor, Bool.not_true] at h
        rw [h, ite_eq_right (by decide), neg_one_mul]
      · rw [ite_eq_left rfl, one_mul]
    rw [hs, rest_standard hK, smul_smul]
  obtain ⟨τ, hτ⟩ := sameCycle_conj hH hr hσ
  obtain ⟨K', hK'⟩ := Follows.conj τ hK
  rw [hτ] at hK'
  obtain rfl := hJ.eq_of_eq hK'
  have hl : letters (fun _ => b) (c ∘ τ) (fun _ => f) ∘ (moveWords τ).symm =
      (letters (fun _ => b) c fun _ => f : Place H H → ι) := by
    rw [Equiv.comp_symm_eq]
    funext r
    rw [Function.comp_apply, ← site_eq r, moveWords_site, letters_site, letters_site]
    rfl
  have h2 := term_words (p := q) τ hG hH _ (letters_parity hb (c := c ∘ τ) (fun v => hc _) hH)
  rw [hl, term_field hG hH hb hc hJ, term_field hG hH hb (c := c ∘ τ) (fun v => hc _) hK, h1,
    G.gradientDet_symmetric hc] at h2
  exact h2

end Loop

end HTProof.Pairing.Examples.HolomorphicGauge
end
