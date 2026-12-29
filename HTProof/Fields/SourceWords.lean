module

public import HTProof.Fields.BackgroundFields
public import HTProof.Universal.SourceEdge

/-!
# The words with a background and a source, and their signs

Layer F, for statement D21 of `SPEC.md`. In `SourcedBackground.lean` a background `e` of the bulk is
a field with a conjugate field `f`. Here are the coupling `∑_i e w_i ⊗ x_i` of the bulk
(`backgroundFamily`) and the source `f ⊗ k` on the defect (`singleSource`). If no two letters of the
words `w_i` are paired, only the letters `e` and `f` are paired with each other (`paired_letters`).

**The signs.** Let `w_i` have the parity of `p+1`. The Wick factor of the pair times the sign
`vertexSign` of the Feynman integral is `σ = (-1)^(p (r+s-1) + r t)` (`sourceSign`), for both orders
of the vertices.

* If the vertex in the bulk is the first one, `vertexSign` is `(-1)^(p d + r t)`. The Wick factor is
  `⟨e, f⟩ = 1`, because no sign arises when `f` is moved past `w_i` (`wick_first`).
* If it is the second one, `vertexSign` is `(-1)^(d + r t)`, and the Wick factor is `⟨f, e⟩`
  (`wick_second`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Source

open MvPolynomial Graph Operator JetWord TensorProduct Koszul
open Graph.Defect.Intrinsic.Source (vertexSign)
open scoped Classical

variable {ι κ M σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R]

section Words

/-- The word `e_m w`: the background `e_(m,∅)`, without derivatives, in front of the word `w` of the
bulk. -/
def backgroundWord (m : M) (w : JetWord ι (h+r)) :
    JetWord (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) where
  len := w.len + 1
  pos := Nat.succ_pos _
  label := Fin.cons (.inr (.inr (m, ∅))) (.inl ∘ w.label)
  jet := Fin.cons 1 w.jet

/-- **The coupling of the bulk**: the words `e_m w` for the words `w` of the family `b`, with their
coefficients. -/
def backgroundFamily (m : M) (b : Family ι (h+r) R) :
    Family (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) R :=
  ⟨b.Index, b.finite, backgroundWord m ∘ b.word, b.parity, b.coeff⟩

variable (ι κ h r) in
/-- **The source** `f_m ⊗ k` on the defect: the word `f_(m,∅)`, without derivatives, with the
coefficient `k`. -/
def singleSource (m : M) (k : R) :
    Family (Label (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) κ r) h R where
  Index := Unit
  finite := inferInstance
  word _ := ⟨1, one_pos, fun _ => .inl (.inr (.inl (m, ∅)), 0), fun _ => 1⟩
  parity _ := 0
  coeff _ := k

omit [Ring R] [Algebra ℂ R] in
/-- The word of the source has no derivatives. -/
theorem singleSource_jet (m : M) (k : R) :
    (defectWord ((singleSource ι κ h r m k).word ())).jet = fun _ => 1 :=
  funext fun _ => by simp [defectWord, liftWord, singleSource, asJet]

variable (κ) in
/-- The letters of the word `e_m w`, among the letters of the bulk and of the defect. -/
def backgroundLabels (m : M) (w : JetWord ι (h+r)) :
    Fin (w.len+1) → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ :=
  Sum.inl ∘ (backgroundWord m w).label

variable (ι κ h) in
/-- The letter of the source, among the letters of the bulk and of the defect. -/
def sourceLabels (m : M) : Fin 1 → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ :=
  fun _ => .inl (.inr (.inl (m, ∅)))

/-- The pairing of two letters of the bulk. -/
theorem pair_bulk (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) {n l : ℕ}
    (D : Finset (Fin (n+1))) {z : Fin l → Fin (n+1)} {y : Fin l → ι ⊕ κ} {a b : Fin l} {i j : ι}
    (hi : y a = .inl i) (hj : y b = .inl j) (h0 : G.pair i j = 0) :
    pair G A D z y (toLex (a, b)) = 0 := by
  simp [pair, hi, hj, h0]

/-- Only the background and the source are paired with each other. Here `P` and `Q` are the places
of the letters `e_m` and `f_m`, and no two letters in `S` are paired. -/
theorem paired_letters {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {S : Set ι}
    (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0) {n l : ℕ} {D : Finset (Fin (n+1))}
    {z : Fin l → Fin (n+1)}
    {y : Fin l → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ} {P Q : Fin l → Prop}
    (hy : ∀ a, (P a ∧ y a = .inl (.inr (.inr (m, ∅)))) ∨
      (Q a ∧ y a = .inl (.inr (.inl (m, ∅)))) ∨ ∃ i ∈ S, y a = .inl (.inl i)) {a b : Fin l}
    (hn : pair (sourced M G) A D z y (toLex (a, b)) ≠ 0) : (P a ∧ Q b) ∨ (Q a ∧ P b) := by
  have h1 (i j) (hi : y a = .inl i) (hj : y b = .inl j) : (sourced M G).pair i j ≠ 0 :=
    fun h2 => hn (pair_bulk _ A D hi hj h2)
  rcases hy a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨i, hi, ha⟩ <;>
    rcases hy b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨j, hj, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb')
  · exact .inl ⟨ha, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb)
  · exact .inr ⟨ha, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb')
  · exact absurd rfl (h1 _ _ ha' hb)
  · exact absurd rfl (h1 _ _ ha hb')
  · exact absurd rfl (h1 _ _ ha hb')
  · exact absurd (hS i hi j hj) (h1 _ _ ha hb)

end Words

/-! ### The Wick factors -/

section Signs

/-- The sign of the pair of the first letters of two words. -/
theorem pairSign_zero {m n : ℕ} (o : Fin (m+1) → Bool) (o' : Fin (n+1) → Bool) :
    pairSign o o' 0 0 = (-1) ^ ((o' 0).toNat * oddTotal (o ∘ Fin.succAbove 0)) := by
  simp [pairSign, oddBefore]

theorem sign_first {β N p q e : ℕ} (h1 : Even β ↔ Even p) (h2 : Even N ↔ Even (p+1)) :
    (-1 : ℂ) ^ (β * N) * 1 * (-1) ^ (p * (p + (q+1)) + e) = (-1) ^ (p * q + e) := by
  rw [mul_one, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false] at h2 ⊢
  tauto

theorem sign_second {α β p q e : ℕ} (h1 : Even β ↔ Even p) (h2 : Even (α + β) ↔ Even (p + q)) :
    (-1 : ℂ) ^ (α * 0) * ((-1) ^ (p + (q+1)) * (-1) ^ (β * α)) * (-1) ^ (p + (q+1) + e) =
      (-1) ^ (p * q + e) := by
  rw [mul_zero, pow_zero, one_mul, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul] at h2 ⊢
  tauto

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (m : M) {w : JetWord ι (h+r)}

/-- The parities of the source `f_(m,∅)` and of the background `e_(m,∅)`. -/
theorem even_letters : (Even ((sourced M G).odd (.inr (.inl (m, ∅)))).toNat ↔ Even (h+t)) ∧
    (Even (((sourced M G).odd (.inr (.inr (m, ∅)))).toNat +
      ((sourced M G).odd (.inr (.inl (m, ∅)))).toNat) ↔ Even (h+r+(t+s)-1)) :=
  ⟨even_of_sign (neg_one_pow_bodd (h+t)), even_of_sign ((sourced M G).parity (.inr (.inr (m, ∅)))
    (.inr (.inl (m, ∅))) (ne_of_eq_of_ne (ite_eq_left rfl) one_ne_zero))⟩

variable (hw : (-1 : ℂ) ^ degree G.odd w = (-1) ^ (h+t+1)) (hc : 0 < r+s)

include hw hc in
/-- **The sign of the graph, if the bulk vertex is the first one.** The background is paired with
the source, `⟨e, f⟩ = 1`. The source has to pass the word `w`, which has the parity of `h+t+1`. This
gives no sign. -/
theorem wick_first : wickFactor (oddPlaces (allFields (sourced M G) A).odd
      (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)))
    ((allFields (sourced M G) A).fields.coeff
      (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)))
    (onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0)) * vertexSign h t r s 0 =
      sourceSign h t r s := by
  refine (congrArg (· * _) (wickFactor_side (allFields (sourced M G) A) (m := w.len) (n := 0)
    _ _ 0 0)).trans ?_
  have h1 : oddTotal (((allFields (sourced M G) A).odd ∘ backgroundLabels κ m w) ∘
      Fin.succAbove 0) = degree G.odd w := by
    rw [degree, oddPlaces, Finset.card_filter, oddTotal]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (G.odd (w.label c)).toNat = _
    cases G.odd (w.label c) <;> rfl
  have h2 : (allFields (sourced M G) A).pair (backgroundLabels κ m w 0) (sourceLabels ι κ h m 0) =
      1 := ite_eq_left rfl
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [pairSign_zero, h1, h2, sourceSign, vertexSign, ite_eq_left rfl,
    show h+r+(t+s) = h+t + (q+1) by omega, show r+s-1 = q by omega]
  exact sign_first (even_letters G m).1 (even_of_sign hw)

include hc in
/-- **The sign of the graph, if the bulk vertex is the second one.** The source is paired with the
background, `⟨f, e⟩ = (-1)^(d + |f| |e|)`. -/
theorem wick_second : wickFactor (oddPlaces (allFields (sourced M G) A).odd
      (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)))
    ((allFields (sourced M G) A).fields.coeff
      (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)))
    (onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0)) * vertexSign h t r s 1 =
      sourceSign h t r s := by
  refine (congrArg (· * _) (wickFactor_side (allFields (sourced M G) A) (m := 0) (n := w.len)
    _ _ 0 0)).trans ?_
  have h1 : (allFields (sourced M G) A).pair (sourceLabels ι κ h m 0) (backgroundLabels κ m w 0) =
      (-1) ^ (h+r+(t+s)) * exchange (sourced M G).odd (.inr (.inl (m, ∅)))
        (.inr (.inr (m, ∅))) := ite_eq_left rfl
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have h2 := (even_letters G m).2
  rw [show h+r+(t+s)-1 = h+t + q by omega] at h2
  rw [pairSign_zero, h1, exchange_eq, sourceSign, vertexSign, ite_eq_right one_ne_zero,
    show h+r+(t+s) = h+t + (q+1) by omega, show r+s-1 = q by omega]
  exact sign_second (even_letters G m).1 h2

end Signs

end HTProof.Pairing.Defect.Intrinsic.Source
end
