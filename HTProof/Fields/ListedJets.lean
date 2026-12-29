module

public import HTProof.Fields.CrossMatching
public import HTProof.Fields.WallOperator

/-!
# The sum over the matchings for letters with derivatives, listed in any order

Layer F, for the vector field of statements D8, D12 and D13 of `SPEC.md`. In `orderedTerm` the
letters of a tuple of words are listed word by word. The sum over all matchings only depends on the
words at the vertices (`Momentum.wick_reads`), so one can list the letters in any other order in
which the letters of each word keep their order. For example one can list the letters which are to
be paired first. The letter `a i` is at the vertex `w i`, and `z i` is the polynomial of its
derivatives.

* `realize_outputSymbol`: the interaction which the integral of a graph defines on the test fields
  is the one given by the polynomial of the graph, up to a sign, if the graph is tight, and
  otherwise zero.
* `sum_orderedTerm_jets`: the sum over the matchings of the letters of the words is the sum over the
  matchings of the listed letters. The contribution of a matching is `listedJets`.
* `listedJets_explicit`: the contribution of the matching with the pairs `F 0 < F 1 < …` in
  lexicographic order and the remaining letters `f 0 < f 1 < …`, with all signs. A derivative of the
  first letter of a pair is a derivative in the shift of the edge, one of the second letter is minus
  this derivative, and one of a remaining letter is the derivative of this letter (`placeJet`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator JetWord Koszul Graph TensorProduct
open Graph.Defect.Intrinsic (mixedMaster wholeSign)
open scoped Classical

variable {ι κ R : Type} {h t r s n k l m : ℕ} [Ring R] [Algebra ℂ R]

section Realize

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
  (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (w : Fin k → Fin (n+1)) (Γ : Graph (n+1) m)
  (hg : Γ.Connected) (E : Finset (Fin m)) (he : E ⊆ Γ.edgeSet D) (a : Fin k → ι ⊕ κ) (hk : 0 < k)

/-- The interaction which the integral of a graph defines on the test fields is the one given by the
polynomial of the graph, up to the sign `σ(Γ)`, if the graph is tight, and zero otherwise. -/
theorem realize_outputSymbol (Q : EdgeJets m (Fin k) (h+r)) :
    realize A a hk G.odd (outputSymbol D hd hu w Γ hg E he hc t Q) =
      if Graph.Defect.Intrinsic.Laman D Γ E h t r s then
        wholeSign D h t r s • letterOperator A a hk G.odd (contraction D w Γ t s Q)
      else 0 := by
  have key (x y : Local G.odd A r) (hxy : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
        integral G.odd A φ ψ x = integral G.odd A φ ψ y) : x = y := by
    have h1 := ((sum_eq_zero_iff G A hc (0 : In G.odd (h+r) ⊗[ℂ] ℂ) ((x - y) ⊗ₜ[ℂ] (1 : ℂ))).mp
      fun φ ψ => by rw [map_zero, zero_add, LinearMap.rTensor_tmul, map_sub, hxy φ ψ, sub_self,
        zero_tmul]).2
    have h2 := congrArg (TensorProduct.rid ℂ _) h1
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h2
    exact sub_eq_zero.mp h2
  refine key _ _ fun φ ψ => ?_
  rw [integral_outputSymbol D hd hu hc G A φ ψ]
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

end Realize

section Listed

variable (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (ℏ b : R) (a : Fin l → ι ⊕ κ) (z : Fin l → MvPolynomial (Fin (h+r)) ℂ) {w : Fin l → Fin (n+1)}

/-- **The contribution of a matching for letters with derivatives**, listed in any order. The letter
`a i` with the derivatives `z i` is at the vertex `w i`. The last vertex is on the defect. -/
def listedJets (p : Matching w) : Local G.odd A r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D w a p) h t r s then
    (mixedMaster D (colors D w a p) h t r s *
        (-1) ^ ((h+t) * (1 + (h+r+(t+s) - 1) * (colors D w a p)ᶜ.card)) *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
      (letterOperator A (a ∘ freeLabel p) hp.2.1 G.odd
        (contraction D (freeOwner p) (graph p) t s
          (differences _ _ _ (arrange p (tensorJets z)))) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b))
  else 0

variable {D G A} (hD : Fin.last n ∈ D) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)

include hD in
/-- The contribution of a matching to `Momentum.wick`, at momentum zero. -/
theorem contribution_jets (p : Matching w) :
    (Momentum.atZero G.odd A (n+1) r).rTensor R (Momentum.contribution D hd hu hc G A
      (masterOrientation h t r s) ℏ b 0 a p (tensorJets z)) = listedJets D G A ℏ b a z p := by
  unfold Momentum.contribution listedJets
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [dite_eq_right hp, dite_eq_right fun hh => hp ⟨hh.1, hh.2.1⟩, LinearMap.zero_apply, map_zero]
  rw [dite_eq_left hp]
  have h1 : (Momentum.atZero G.odd A (n+1) r) (Momentum.toClass G.odd A (a ∘ freeLabel p) hp.2 0
      (Momentum.act D (graph p) (colors D w a p) hc hp.1 hd hu (allowed D w a p) (freeOwner p)
        0 t (arrange p (tensorJets z)))) = realize A (a ∘ freeLabel p) hp.2 G.odd (outputSymbol D hd
          hu (freeOwner p) (graph p) hp.1 (colors D w a p) (allowed D w a p) hc t
            (differences _ _ _ (arrange p (tensorJets z)))) := by
    rw [Momentum.act_eq, Momentum.shifted_zero, ← Momentum.pack_class]
    rfl
  dsimp only
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_smul]
  refine (congrArg (fun y => _ • y ⊗ₜ[ℂ] _) h1).trans ?_
  rw [realize_outputSymbol G A D hd hu hc]
  by_cases hl : Graph.Defect.Intrinsic.Laman D (graph p) (colors D w a p) h t r s
  · rw [ite_eq_left hl, dite_eq_left ⟨hp.1, hp.2, hl⟩, ← TensorProduct.smul_tmul', smul_smul,
      wholeSign_graph hD hu hp.1 hl]
    exact congrArg (· • _) (by rw [masterOrientation]; ring)
  · rw [ite_eq_right hl, dite_eq_right fun hh => hl hh.2.2, zero_tmul, smul_zero]

include hD hd hu hc in
/-- **The letters can be listed in any order.** Let the letters `a i` with the derivatives `z i` at
the vertices `w i`, read in increasing order at each vertex, be the words `x`. Then the sum over the
matchings of the letters of the words is the sum over the matchings of the listed letters. -/
theorem sum_orderedTerm_jets (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hp : 0 < h+t)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hr : ∀ i, Reads w a z i (x i)) : ∑ q, orderedTerm D G A ℏ x u c q =
      ∑ p : Matching w, listedJets D G A ℏ
        (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) a z p := by
  have h1 := Momentum.wick_reads (master_counted h t r s) D hd hu hc G A ℏ
    (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) 0 a hG hA hp x w z hr
  have h2 := (congrArg ((Momentum.atZero G.odd A (n+1) r).rTensor R) h1).trans
    ((congrArg _ (Momentum.wick_word D hd hu hc G A _ ℏ 0 x u c)).trans
      (Momentum.zero D hd hu hc G A _ ℏ x u c))
  rw [Momentum.wick, LinearMap.sum_apply, map_sum] at h2
  refine Eq.trans ?_ (h2.symm.trans (Finset.sum_congr rfl fun p _ =>
    contribution_jets ℏ _ a z hD hd hu hc p))
  exact Finset.sum_congr rfl fun q _ => ((etaTerm_eq_weight D hd hu hc G A _ ℏ x u c q).trans
    (weightTerm_last G A ℏ x u c hD hu q)).symm

end Listed

section Explicit

variable {D : Finset (Fin (n+1))} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {ℏ b : R} {a : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ} {w : Fin l → Fin (n+1)}

/-- The graph of a contributing matching is connected and tight, a letter is left, and the paired
letters have a nonzero pairing. -/
theorem listedJets_support {p : Matching w} (hn : listedJets D G A ℏ b a z p ≠ 0) :
    (graph p).Connected ∧ 0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D (graph p)
      (colors D w a p) h t r s ∧ ∀ e ∈ p.val, pair G A D w a e ≠ 0 := by
  unfold listedJets at hn
  split at hn
  · rename_i hp
    refine ⟨hp.1, hp.2.1, hp.2.2, fun e he h0 => hn ?_⟩
    rw [wickFactor, Finset.prod_eq_zero he h0, mul_zero, mul_zero, zero_smul]
  · exact absurd rfl hn

/-- If a pair has the pairing zero, the matching does not contribute. -/
theorem listedJets_pair_zero {p : Matching w} {e : Edge l} (he : e ∈ p.val)
    (h0 : pair G A D w a e = 0) : listedJets D G A ℏ b a z p = 0 := by
  by_contra hn
  exact (listedJets_support hn).2.2.2 e he h0

/-- The variable `X (e, c)` for the derivative in the direction `c` of the letter at the place `e`:
the derivative in the shift of an edge, with a minus sign for the second letter of the pair, or the
derivative of a remaining letter. -/
def placeJet {x y H : ℕ} (e : Pairing.Letter x (Fin y)) (c : Fin H) : EdgeJets x (Fin y) H :=
  Sum.elim (fun i => MvPolynomial.X (.inl i, c))
    (Sum.elim (fun i => -MvPolynomial.X (.inl i, c)) fun j => MvPolynomial.X (.inr j, c)) e

/-- The derivatives of the letters as a polynomial in the shifts of the edges and the derivatives of
the remaining letters. -/
theorem differences_arrange (p : Matching w) :
    differences _ _ _ (arrange p (tensorJets z)) = ∏ e : Positions p,
      MvPolynomial.aeval (placeJet (H := h+r) e) (z (position p e)) := by
  have h1 (i : Fin l) : differences _ _ _ (arrange p
      (MvPolynomial.rename (fun j => (i, j)) (z i))) =
        MvPolynomial.aeval (placeJet (H := h+r) (places p i)) (z i) := by
    rw [arrange, MvPolynomial.rename_rename, differences, MvPolynomial.aeval_rename]
    rfl
  rw [tensorJets, map_prod, map_prod, ← (places p).symm.prod_comp]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [h1, Equiv.apply_symm_apply]
  rfl

/-- **The contribution of an explicit matching** with the pairs `F 0 < F 1 < …` and the remaining
letters `f 0 < f 1 < …`. Here `ρ i` is the number of the pair of the letter `i`, or `x` if this
letter remains, and `P e` is the letter at the place `e`. -/
theorem listedJets_explicit (p : Matching w) {x y : ℕ} {F : Fin x → Edge l} (hF : StrictMono F)
    (hp : ∀ e, e ∈ p.val ↔ ∃ i, F i = e) {f : Fin y → Fin l} (hf : StrictMono f)
    (hu : ∀ i, i ∈ unused p ↔ ∃ j, f j = i) {ρ : Fin l → Fin (x+1)}
    (h1 : ∀ i, ρ (ofLex (F i)).1 = i.castSucc) (h2 : ∀ i, ρ (ofLex (F i)).2 = i.castSucc)
    (h3 : ∀ j, ρ (f j) = Fin.last x) {Γ : Graph (n+1) x} (hs : ∀ i, Γ.src i = w (ofLex (F i)).1)
    (ht : ∀ i, Γ.tgt i = w (ofLex (F i)).2) {C : Finset (Fin x)}
    (hC : ∀ i, i ∈ C ↔ intrinsicEdge D w a (F i)) {P : Pairing.Letter x (Fin y) → Fin l}
    (p1 : ∀ i, P (.inl i) = (ofLex (F i)).1) (p2 : ∀ i, P (.inr (.inl i)) = (ofLex (F i)).2)
    (p3 : ∀ j, P (.inr (.inr j)) = f j) : listedJets D G A ℏ b a z p =
      if hq : Γ.Connected ∧ 0 < y ∧ Graph.Defect.Intrinsic.Laman D Γ C h t r s then
        (mixedMaster D C h t r s * (-1) ^ ((h+t) * (1 + (h+r+(t+s) - 1) * Cᶜ.card)) *
          (signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w) (grouped ρ) *
            ∏ i, pair G A D w a (F i))) •
          (letterOperator A (a ∘ f) hq.2.1 G.odd (contraction D (w ∘ f) Γ t s
            (∏ e, MvPolynomial.aeval (placeJet (H := h+r) e) (z (P e)))) ⊗ₜ[ℂ]
              (ℏ ^ loops (n+1) x * b))
      else 0 := by
  have hx : p.val = Finset.univ.map ⟨F, hF.injective⟩ := by
    ext e
    rw [hp]
    simp
  obtain rfl : x = p.val.card := by rw [hx, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain rfl : F = label p :=
    Finset.orderEmbOfFin_unique rfl (fun i => (hp _).mpr ⟨i, rfl⟩) hF
  have hy : unused p = Finset.univ.map ⟨f, hf.injective⟩ := by
    ext i
    rw [hu]
    simp
  obtain rfl : y = (unused p).card := by
    rw [hy, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain rfl : f = freeLabel p :=
    Finset.orderEmbOfFin_unique rfl (fun i => (hu _).mpr ⟨i, rfl⟩) hf
  obtain rfl : ρ = rankOf p := by
    funext i
    obtain ⟨z, rfl⟩ := (places p).symm.surjective i
    rw [rankOf, Equiv.apply_symm_apply]
    rcases z with e | e | j
    · exact h1 e
    · exact h2 e
    · exact h3 j
  obtain rfl : Γ = graph p := by
    cases Γ
    exact Graph.mk.injEq _ _ _ _ _ _ |>.mpr ⟨funext hs, funext ht⟩
  obtain rfl : C = colors D w a p := by
    ext i
    rw [hC, colors, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  obtain rfl : P = position p := by
    funext e
    rcases e with e | e | j
    · exact p1 e
    · exact p2 e
    · exact p3 j
  have h4 : ∏ i, pair G A D w a (label p i) = ∏ e ∈ p.val, pair G A D w a e := by
    conv_rhs => rw [hx]
    rw [Finset.prod_map]
    rfl
  rw [h4, ← differences_arrange]
  rfl

end Explicit

end HTProof.Pairing.Defect.Intrinsic
end
