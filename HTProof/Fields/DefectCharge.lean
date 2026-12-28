module

public import HTProof.Fields.DefectTwoWords
public import HTProof.Fields.IntrinsicWickExistence

/-!
# The vector field on a linear defect when only single edges join it to the bulk

Layers F and D, for statement D9 of `SPEC.md`, section 7. The bulk has dimension `d = h+r+t+s` and
the defect dimension `p = h+t`. The couplings are `F ⊗ x` in the bulk and `E ⊗ y` on the defect,
with a density `F` in the bulk, a density `E` on the defect in the letters of `DefectRestrict.lean`,
and even parameters `x` and `y`. The vector field on the coupling of the defect is

  `η(F ⊗ x, E ⊗ y) = (-1)^d [{F, E}] ⊗ x y + η_defect(E ⊗ y)`   (`defectEta_tree`),

where `{F, ·}` is the charge of `F` on the operators of the defect (`bulkCharge`), `[ ]` is the
class modulo total derivatives and constants, and `η_defect` is eta of the theory on the defect, in
which only the fields of the defect are paired, with the loop parameter multiplied by `loopSign p`.
Here `p > 0` and `r+s > 0`. (For a defect without fields of its own, which can be a point, see
`OrientedCharge.lean`.) This holds in each of the following cases.

* There are at least two topological directions normal to the defect, `2 ≤ s`. Then the weight of a
  graph with more bulk edges than bulk vertices is zero.
* The densities are charged (`Charged`): every nonzero pairing of bulk fields is between a field of
  type `b` and a field which is not of type `b`, the words of `F` have at most one letter of type
  `b`, and `E` contains no restriction of a field of type `b`. Then each bulk edge of a contributing
  graph ends at the letter of type `b` of a bulk vertex.

In both cases a contributing graph with bulk and defect vertices has at most as many bulk edges as
bulk vertices. A tight graph with this property is a single edge (`laman_single`). So the sum over
the mixed graphs, of all orders in the couplings, is the sum over the pairs of a word of `F` and a
word of `E` of the terms with one contraction (`mixedEta_two`, `mixedEta_charge`). Both orders of
the two vertices give the same, which cancels the factor `1/2!`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData MvPolynomial
open Graph.Defect (Probe)
open Graph.Defect.Intrinsic (mixedPoly mixedPoly_two poly_zero laman_single)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s k l m n : ℕ}
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

section Support

variable {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)

/-- If the weights vanish on all test data, the contribution is zero as an interaction. -/
theorem realize_output_zero (x : Fin k → ι ⊕ κ) (hk : 0 < k) (w : Fin k → Fin (n+1))
    (B : Graph (n+1) m) (hg : B.Connected) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
    (hz : ∀ (q : List (Fin m × Fin (h+r))) (a : Probe (n+1) h t r s),
      Graph.Defect.action a (mixedPoly D B E q.get t hg hd hu he hc) = 0)
    (Q : EdgeJets m (Fin k) (h+r)) :
    realize A x hk G.odd (outputSymbol D hd hu w B hg E he hc t Q) = 0 := by
  rw [outputSymbol, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, edgeSymbol, realize_congr (s := s) G A x hk (Q := 0)
    (fun a => (hz _ a).trans (map_zero _).symm), map_zero, mul_zero, map_zero, smul_zero]

variable (χ : Orientation) {w : Fin l → Fin (n+1)} (y : Fin l → ι ⊕ κ)
  (u : Fin l → MvPolynomial (Fin (h+r)) ℂ) (p : Matching w)

/-- The graph of a contributing matching is connected and tight, the paired letters have a nonzero
pairing, and with two topological directions normal to the defect there are at most as many bulk
edges as bulk vertices. -/
theorem pairTerm_support (hn : pairTerm G A D hd hu hc χ w y u p ≠ 0) :
    (graph p).Connected ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D w y p) h t r s ∧
      (∀ e ∈ p.val, pair G A D w y e ≠ 0) ∧
      (2 ≤ s → (colors D w y p)ᶜ.card ≤ Dᶜ.card) := by
  have hp : (graph p).Connected ∧ 0 < (unused p).card := by
    by_contra hp
    exact hn (dite_eq_right hp)
  have h1 : pairTerm G A D hd hu hc χ w y u p = (χ D (graph p) (colors D w y p) *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) p) •
      realize A (y ∘ freeLabel p) hp.2 G.odd
        (outputSymbol D hd hu (freeOwner p) (graph p) hp.1 (colors D w y p) (allowed D w y p) hc t
          (differences _ _ _ (arrange p (tensorJets u)))) := dite_eq_left hp
  rw [h1] at hn
  have h2 := left_ne_zero_of_smul hn
  have h3 := right_ne_zero_of_smul hn
  refine ⟨hp.1, ?_, fun e he h0 => ?_, fun hs => ?_⟩
  · by_contra hl
    refine h3 (realize_output_zero G A hd hu hc _ _ _ _ _ _ _ (fun q a => ?_) _)
    rw [poly_zero _ _ _ _ _ _ _ _ _ hl, map_zero]
  · exact h2 (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero he h0)))
  · by_contra hx
    exact h3 (realize_output_zero G A hd hu hc _ _ _ _ _ _ _ (fun q a =>
      mixedPoly_two hs hp.1 hd hu _ _ hc q.get (not_le.mp hx) a) _)

end Support

section Sums

variable {G A} {P : Parameters R} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s)

/-- The words at the vertices of a tuple of terms of the two couplings. -/
abbrev tupleWords (e : Fin n → B.Index ⊕ Y.Index) : Fin n → JetWord (ι ⊕ κ) (h+r) :=
  Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e

/-- Only matchings with one pair of two words contribute to the mixed part of the vector field. -/
def SingleEdges : Prop :=
  ∀ (n : ℕ) (e : Fin (n+1) → B.Index ⊕ Y.Index) (hd : (marked e).Nonempty)
    (hu : (marked e)ᶜ.Nonempty) (p : Matching (JetWord.owner (tupleWords B Y e))),
    pairTerm G A (marked e) hd hu hc (masterOrientation h t r s) (JetWord.owner (tupleWords B Y e))
      (JetWord.labels (tupleWords B Y e)) (JetWord.jets (tupleWords B Y e)) p ≠ 0 →
    n = 1 ∧ p.val.card = 1

/-- With two topological directions normal to the defect only single edges contribute. -/
theorem singleEdges_two (hs : 2 ≤ s) : SingleEdges B Y hc := by
  intro n e hd hu p hn
  obtain ⟨hg, hl, -, hx⟩ := pairTerm_support G A hd hu hc _ _ _ p hn
  obtain ⟨h1, h2⟩ := laman_single hg hd hu hl (hx hs)
  exact ⟨by omega, h2⟩

/-- Let every nonzero pairing of bulk fields be between a field of type `β` and a field which is not
of type `β`. Let the words of the bulk have at most one letter of type `β`, and the words on the
defect no restricted letter of type `β`. Then only single edges contribute, because each bulk edge
ends at the letter of type `β` of a bulk vertex. -/
theorem singleEdges_charged (β : ι → Prop) (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))
    (hB : ∀ i (a a' : Fin (B.word i).len),
      β ((B.word i).label a) → β ((B.word i).label a') → a = a')
    (hY : ∀ j (a : Fin (Y.word j).len) c, (Y.word j).label a = .inl c → ¬β c.1) :
    SingleEdges B Y hc := by
  intro n e hd hu p hn
  obtain ⟨hg, hl, hpair, -⟩ := pairTerm_support G A hd hu hc _ _ _ p hn
  -- the letters of type `β` in a word
  let Z : B.Index ⊕ Y.Index → JetWord (ι ⊕ κ) (h+r) :=
    Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word)
  have hZ (x : B.Index ⊕ Y.Index) (a : Fin (Z x).len) (c : ι) (ha : (Z x).label a = .inl c)
      (hc : β c) : x.isRight = false := by
    rcases x with i | j
    · rfl
    · exfalso
      have ha' : (asJet ((Y.word j).label a)).1 = .inl c := ha
      rcases hb : (Y.word j).label a with b | b <;> rw [hb] at ha'
      · exact hY j a b hb ((Sum.inl.inj ha') ▸ hc)
      · exact absurd ha' (by simp [asJet])
  have hZ' (x : B.Index ⊕ Y.Index) (hx : x.isRight = false) (a a' : Fin (Z x).len) (c c' : ι)
      (ha : (Z x).label a = .inl c) (hc : β c) (ha' : (Z x).label a' = .inl c') (hc' : β c') :
      a = a' := by
    rcases x with i | j
    · exact hB i a a' ((Sum.inl.inj ha : (B.word i).label a = c) ▸ hc)
        ((Sum.inl.inj ha' : (B.word i).label a' = c') ▸ hc')
    · exact absurd hx (by simp)
  let X := tupleWords B Y e
  let D := marked e
  let w := JetWord.owner X
  let y := JetWord.labels X
  have hlab (i : Fin (JetWord.size X)) (c : ι) (hi : y i = .inl c) (hc : β c) : w i ∉ D := by
    obtain ⟨a, ha⟩ := JetWord.place_surj X (rfl : JetWord.owner X i = JetWord.owner X i)
    have h1 : (X (w i)).label a = .inl c := by
      rw [← JetWord.labels_place X, ha]
      exact hi
    have h2 := hZ (e (w i)) a c h1 hc
    intro h3
    rw [(Finset.mem_filter.mp h3).2] at h2
    exact absurd h2 (by decide)
  -- the bulk edges
  let q : Matching w := ⟨p.val.filter fun f => ¬internal w D f,
    fun f hf => p.prop.ordered f (Finset.mem_filter.mp hf).1,
    fun f hf => p.prop.separate f (Finset.mem_filter.mp hf).1,
    fun f hf f' hf' => p.prop.unique f (Finset.mem_filter.mp hf).1 f' (Finset.mem_filter.mp hf').1⟩
  have hq : q.val.card = (colors D w y p)ᶜ.card := by
    rw [hl.2.1]
    exact cut_outer_card D p
  have hle : q.val.card ≤ Dᶜ.card := by
    refine card_pairs_le q (fun i => w i ∉ D ∧ ∃ c, y i = .inl c ∧ β c) Dᶜ (fun f hf => ?_) ?_
    · obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
      have h1 := hpair f hf1
      have h2 : ∃ i ∈ ends f, ∃ c, y i = .inl c ∧ β c := by
        unfold pair at h1
        split at h1
        · exact absurd rfl h1
        · rcases h3 : y (ofLex f).1 with a | a <;> rcases h4 : y (ofLex f).2 with b | b <;>
            simp only [y, X] at h3 h4 <;> simp only [h3, h4] at h1
          · by_cases h5 : β a
            · exact ⟨_, by simp [ends], a, h3, h5⟩
            · exact ⟨_, by simp [ends], b, h4, not_not.mp (mt (hβ a b h1).mpr h5)⟩
          all_goals exact absurd rfl h1
      obtain ⟨i, hi, c, hic, hβc⟩ := h2
      have h3 := hlab i c hic hβc
      exact ⟨i, hi, ⟨h3, c, hic, hβc⟩, Finset.mem_compl.mpr h3⟩
    · rintro i j hij ⟨h1, c, hic, hβc⟩ ⟨-, c', hjc, hβc'⟩
      obtain ⟨v, a, a', rfl, rfl⟩ := JetWord.same_owner X hij
      have h3 : (e v).isRight = false := by
        by_contra h4
        refine h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        change (e (JetWord.owner X (JetWord.place X v a))).isRight = true
        rw [JetWord.owner_place]
        simpa using h4
      rw [hZ' (e v) h3 a a' c c' ((JetWord.labels_place X v a).symm.trans hic) hβc
        ((JetWord.labels_place X v a').symm.trans hjc) hβc']
  obtain ⟨h1, h2⟩ := laman_single hg hd hu hl (hq.symm.trans_le hle)
  exact ⟨by omega, h2⟩

/-- Two coefficients of parity zero, in their order. -/
theorem collect_two (f : Fin 2 → ℕ) (c : Fin 2 → R) :
    collect f (fun _ => 0) c Finset.univ = c 0 * c 1 := by
  have h (b : Fin 2 → Fin 2 → ℂ) (hb : ∀ i j, b i j = 1) (L : List (Fin 2)) :
      koszulPairs b L = 1 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [koszulPairs, ih, mul_one]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact hb i j
  have hi : indices (Finset.univ : Finset (Fin 2)) = [0, 1] := by
    have hs : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl : Fin 2 → Fin 2) = id :=
      (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _) strictMono_id).symm
    rw [indices, hs]
    rfl
  rw [collect, h _ (fun i j => by simp [interchange]), one_smul, hi, List.map_cons, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]

variable {B Y hc} (hS : SingleEdges B Y hc) (hB : ∀ i, B.parity i = 0) (hY : ∀ j, Y.parity j = 0)

include hS in
theorem etaTuple_higher (hn : n ≠ 1) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    etaTuple B Y (masterOrientation h t r s) hc e = 0 := by
  unfold etaTuple
  split
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [etaTerm_pair]
    exact (congrArg (· ⊗ₜ[ℂ] _) (not_not.mp fun h0 => hn (hS n e _ _ p h0).1)).trans
      (zero_tmul _ _)
  · rfl

include hS hB hY in
theorem etaTuple_two (e : Fin 2 → B.Index ⊕ Y.Index) (hd : (marked e).Nonempty)
    (hu : (marked e)ᶜ.Nonempty) : etaTuple B Y (masterOrientation h t r s) hc e =
      pairSum G A hd hu hc (tupleWords B Y e) ⊗ₜ[ℂ]
        (Sum.elim B.coeff Y.coeff (e 0) * Sum.elim B.coeff Y.coeff (e 1)) := by
  have hp : Sum.elim B.parity Y.parity ∘ e = fun _ => 0 := by
    funext i
    rw [Function.comp_apply]
    rcases e i with i | j
    · exact hB i
    · exact hY j
  unfold etaTuple
  rw [dite_eq_left ⟨hd, hu⟩, pairSum, sum_tmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [etaTerm_pair]
  split
  · rename_i h1
    rw [h1, show loops (1+1) 1 = 0 from rfl, pow_zero, one_mul, hp, collect_two]
    rfl
  · rename_i h1
    exact (congrArg (· ⊗ₜ[ℂ] _) (not_not.mp fun h0 => h1 (hS 1 e _ _ p h0).2)).trans
      (zero_tmul _ _)

include hS hB hY in
/-- The mixed part of the vector field, if only single edges contribute: the sum over the pairs of a
word of the bulk and a word on the defect, in both orders. -/
theorem mixedEta_two : mixedEta B Y (masterOrientation h t r s) hc = (2 : ℂ)⁻¹ • ∑ i, ∑ j,
    (etaTuple B Y (masterOrientation h t r s) hc ![.inl i, .inr j] +
      etaTuple B Y (masterOrientation h t r s) hc ![.inr j, .inl i]) := by
  have hs : ∑ e : Fin 2 → B.Index ⊕ Y.Index, etaTuple B Y (masterOrientation h t r s) hc e =
      ∑ i, ∑ j, (etaTuple B Y (masterOrientation h t r s) hc ![.inl i, .inr j] +
        etaTuple B Y (masterOrientation h t r s) hc ![.inr j, .inl i]) := by
    have h1 (i i' : B.Index) :
        etaTuple B Y (masterOrientation h t r s) hc ![.inl i, .inl i'] = 0 := by
      refine dite_eq_right ?_
      rintro ⟨⟨v, hv⟩, -⟩
      have := (Finset.mem_filter.mp hv).2
      fin_cases v <;> exact absurd this (by simp)
    have h2 (j j' : Y.Index) :
        etaTuple B Y (masterOrientation h t r s) hc ![.inr j, .inr j'] = 0 := by
      refine dite_eq_right ?_
      rintro ⟨-, ⟨v, hv⟩⟩
      refine Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      fin_cases v <;> rfl
    rw [← (finTwoArrowEquiv (B.Index ⊕ Y.Index)).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, finTwoArrowEquiv_symm_apply, h1, h2, Finset.sum_const_zero,
      zero_add, add_zero, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [← hs]
  by_cases hb : 3 ≤ P.bound
  · rw [mixedEta, Finset.sum_eq_single 0]
    · rw [etaOrder, show Nat.factorial (0+2) = 2 from rfl, Nat.cast_ofNat]
    · intro k _ hk
      rw [etaOrder, Finset.sum_eq_zero, smul_zero]
      exact fun e _ => etaTuple_higher hS (by omega) e
    · exact fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0
  · -- products of two parameters vanish
    have h0 : P.ideal ^ 2 = ⊥ := P.nil_of_le (by omega)
    have h1 (x : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff x ∈ P.ideal := by
      rcases x with i | j
      · exact B.mem i
      · exact Y.mem j
    rw [mixedEta, show P.bound - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty,
      Finset.sum_eq_zero, smul_zero]
    intro e _
    by_cases he : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty
    · have h2 := collect_mem (fun _ => 0) (fun _ => 0) (fun v => Sum.elim B.coeff Y.coeff (e v))
        fun v => h1 (e v)
      rw [collect_two, h0, Ideal.mem_bot] at h2
      rw [etaTuple_two hS hB hY e he.1 he.2, h2, tmul_zero]
    · exact dite_eq_right he

end Sums

section Charge

/-- The presentation of the coupling `F ⊗ x` by the words of the density `F`. -/
def wordPresentation {ν : Type} {H T : ℕ} (F : PairingData ν H T) (P : Parameters R)
    {C : (n : ℕ) → (Fin n → ν) → Prop} (w : Operator.Words F.odd H (H+T) C)
    (hw : Homogeneous F.odd (H+T) w.value) {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    Presentation F P (H+T) (F.coupling P hw hx hx') where
  Index := {i : w.index // 0 < w.len i}
  finite := inferInstance
  word := w.input
  parity _ := 0
  coeff i := w.coeff i.val • x
  degree_eq := F.degree_input w
  mem i := (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hx
  homogeneous i := by rw [map_smul, hx', pow_zero, one_smul]
  presents := F.present_input w x

theorem even_mul_comm (P : Parameters R) {x y : R} (hx : P.parity x = x) (hy : P.parity y = y) :
    y * x = x * y := by
  have h1 : eigen P.parity 0 y := by rw [eigen, pow_zero, one_smul, hy]
  have h2 : eigen P.parity 0 x := by rw [eigen, pow_zero, one_smul, hx]
  have h3 := P.graded h1 h2
  rwa [show interchange 0 0 = 1 by simp [interchange], one_smul] at h3

variable [Fintype ι] (hc : 0 < r+s) (P : Parameters R)
  {C : (n : ℕ) → (Fin n → ι) → Prop} {C' : (n : ℕ) → (Fin n → Label ι κ r) → Prop}
  (w : Operator.Words G.odd (h+r) (h+r+(t+s)) C)
  (v : Operator.Words (theory G.odd A r).odd h (h+t) C')
  (hF : Homogeneous G.odd (h+r+(t+s)) w.value)
  (hE : Homogeneous (theory G.odd A r).odd (h+t) v.value)
  {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

/-- **The mixed part of the vector field is the charge** of the bulk density on the density of the
defect, if only single edges contribute. The dimension of the defect can be zero. -/
theorem mixedEta_charge (hG : G.fields.Compatible)
    (hS : SingleEdges (wordPresentation G P w hF hx hx')
      (wordPresentation (theory G.odd A r) P v hE hy hy') hc) :
    (-1 : ℂ) ^ (h+t) • mixedEta (wordPresentation G P w hF hx hx')
        (wordPresentation (theory G.odd A r) P v hE hy hy') (masterOrientation h t r s) hc =
      (-1 : ℂ) ^ (h+r+(t+s)) •
        (theory G.odd A r).localClass (bulkCharge G A hc hF v.value) ⊗ₜ[ℂ] (x * y) := by
  let B := wordPresentation G P w hF hx hx'
  let Y := wordPresentation (theory G.odd A r) P v hE hy hy'
  have key (i : B.Index) (j : Y.Index) :
      (-1 : ℂ) ^ (h+t) • (etaTuple B Y (masterOrientation h t r s) hc ![.inl i, .inr j] +
        etaTuple B Y (masterOrientation h t r s) hc ![.inr j, .inl i]) =
      (2 : ℂ) • ((-1 : ℂ) ^ (h+r+(t+s)) • ((w.coeff i.val * v.coeff j.val) •
        (theory G.odd A r).localClass (bulkCharge G A hc (word_homogeneous w i.val)
          (product _ (v.label j.val) (v.order j.val)))) ⊗ₜ[ℂ] (x * y)) := by
    have hd (e : Fin 2 → B.Index ⊕ Y.Index) (u : Fin 2) (hu : (e u).isRight = true) :
        (marked e).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    have hn (e : Fin 2 → B.Index ⊕ Y.Index) (u : Fin 2) (hu : (e u).isRight = false) :
        u ∉ marked e := fun h => by
      have := (Finset.mem_filter.mp h).2
      rw [hu] at this
      exact absurd this (by decide)
    have hu (e : Fin 2 → B.Index ⊕ Y.Index) (u : Fin 2) (hu : (e u).isRight = false) :
        (marked e)ᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr (hn e u hu)⟩
    have hX (x x' : B.Index ⊕ Y.Index) : tupleWords B Y ![x, x'] =
        ![Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) x,
          Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) x'] := by
      funext u
      fin_cases u <;> rfl
    have h1 := etaTuple_two hS (fun _ => rfl) (fun _ => rfl) ![.inl i, .inr j]
      (hd _ 1 rfl) (hu _ 0 rfl)
    have h2 := etaTuple_two hS (fun _ => rfl) (fun _ => rfl) ![.inr j, .inl i]
      (hd _ 0 rfl) (hu _ 1 rfl)
    have h3 := pairSum_first G A (hd ![.inl i, .inr j] 1 rfl) (hu ![.inl i, .inr j] 0 rfl) hc
      i.prop (w.label i.val) (w.order i.val) j.prop (v.label j.val) (v.order j.val) (w.parity i.val)
      (word_homogeneous w i.val) (hn _ 0 rfl)
    have h4 := pairSum_second G A (hd ![.inr j, .inl i] 0 rfl) (hu ![.inr j, .inl i] 1 rfl) hc
      i.prop (w.label i.val) (w.order i.val) j.prop (v.label j.val) (v.order j.val) (w.parity i.val)
      (v.parity j.val) (word_homogeneous w i.val) hG (hn _ 1 rfl)
    have h5 : (w.coeff i.val • x) * (v.coeff j.val • y) =
        (w.coeff i.val * v.coeff j.val) • (x * y) := smul_mul_smul_comm _ _ _ _
    have h6 : (v.coeff j.val • y) * (w.coeff i.val • x) =
        (w.coeff i.val * v.coeff j.val) • (x * y) := by
      rw [smul_mul_smul_comm, even_mul_comm P hx' hy', mul_comm (v.coeff j.val)]
    rw [hX] at h1 h2
    rw [h1, h2, smul_add, smul_tmul', smul_tmul', two_smul]
    refine congrArg₂ (· + ·) ((congrArg₂ (· ⊗ₜ[ℂ] ·) h3 h5).trans ?_)
      ((congrArg₂ (· ⊗ₜ[ℂ] ·) h4 h6).trans ?_) <;>
    rw [tmul_smul, smul_tmul', smul_tmul', smul_comm]
  have h1 : (theory G.odd A r).localClass (bulkCharge G A hc hF v.value) =
      ∑ i : B.Index, ∑ j : Y.Index, (w.coeff i.val * v.coeff j.val) •
        (theory G.odd A r).localClass (bulkCharge G A hc (word_homogeneous w i.val)
          (product _ (v.label j.val) (v.order j.val))) := by
    rw [bulkCharge_value, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bulkCharge_words, map_smul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]
  rw [mixedEta_two hS (fun _ => rfl) (fun _ => rfl), h1, smul_comm, Finset.smul_sum]
  simp only [Finset.smul_sum, sum_tmul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg ((2 : ℂ)⁻¹ • ·) (key i j)).trans (inv_smul_smul₀ two_ne_zero _)

end Charge

section Main

variable [Fintype ι] {F : Alg G.odd (h+r)} {E : Alg (theory G.odd A r).odd h}

/-- Densities `F` in the bulk and `E` on the defect for which only single edges join the defect to
the bulk. A nonzero pairing of bulk fields is between a field of type `b` and a field which is not
of type `b`. The words of `F` have at most one letter of type `b`, and the words of `E` contain no
restriction of a field of type `b`. For a cotangent theory in the bulk, `b` can be the type of the
momenta. -/
structure Charged (F : Alg G.odd (h+r)) (E : Alg (theory G.odd A r).odd h) (b : ι → Prop) :
    Prop where
  ends : ∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j)
  bulk : F ∈ wordSpan G.odd fun n a => ∀ i j : Fin n, b (a i) → b (a j) → i = j
  defect : E ∈ wordSpan (theory G.odd A r).odd fun n a => ∀ (i : Fin n) c, a i = .inl c → ¬b c.1

/-- **The vector field on the defect when the mixed graphs are single edges.** The couplings are
`F ⊗ x` in the bulk and `E ⊗ y` on the defect, which has dimension `p = h+t > 0`. The first term is
the class of the charge `{F, E}`, with the sign `(-1)^d`, where `d` is the dimension of the bulk.
The second one is eta of the theory on the defect, with the loop parameter multiplied by
`loopSign p`. -/
theorem defectEta_tree (P : Parameters R) (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (hE : Homogeneous (theory G.odd A r).odd (h+t) E) (hm : 2 ≤ s ∨ ∃ b, Charged G A F E b)
    {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y) :
    (defectEta hA hd hc (G.coupling P hF hx hx') ((theory G.odd A r).coupling P hE hy hy')).val =
      (-1 : ℂ) ^ (h+r+(t+s)) •
          (theory G.odd A r).localClass (bulkCharge G A hc hF E) ⊗ₜ[ℂ] (x * y) +
        ((theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t)))
          ((theory G.odd A r).coupling (P.withLoop (loopSign (h+t))) hE hy hy')).val := by
  have key {C : (n : ℕ) → (Fin n → ι) → Prop} {C' : (n : ℕ) → (Fin n → Label ι κ r) → Prop}
      (w : Operator.Words G.odd (h+r) (h+r+(t+s)) C) (hw : w.value = F)
      (v : Operator.Words (theory G.odd A r).odd h (h+t) C') (hv : v.value = E)
      (hS : ∀ hF hE, SingleEdges (wordPresentation G P w hF hx hx')
        (wordPresentation (theory G.odd A r) P v hE hy hy') hc) :
      (defectEta hA hd hc (G.coupling P hF hx hx')
        ((theory G.odd A r).coupling P hE hy hy')).val =
      (-1 : ℂ) ^ (h+r+(t+s)) •
          (theory G.odd A r).localClass (bulkCharge G A hc hF E) ⊗ₜ[ℂ] (x * y) +
        ((theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t)))
          ((theory G.odd A r).coupling (P.withLoop (loopSign (h+t))) hE hy hy')).val := by
    subst hw hv
    refine (congrArg Subtype.val (defectEta_eq hA hd hc (wordPresentation G P w hF hx hx')
      (wordPresentation (theory G.odd A r) P v hE hy hy'))).trans (Eq.trans ?_ (add_comm _ _))
    exact congrArg (_ + ·) (mixedEta_charge G A hc P w v hF hE hx hx' hy hy' hG (hS hF hE))
  rcases hm with hs | ⟨b, hb⟩
  · obtain ⟨w, hw⟩ := exists_words G.odd (mem_wordSpan G.odd F) hF
    obtain ⟨v, hv⟩ := exists_words _ (mem_wordSpan (theory G.odd A r).odd E) hE
    exact key w hw v hv fun _ _ => singleEdges_two _ _ hc hs
  · obtain ⟨w, hw⟩ := exists_words G.odd hb.bulk hF
    obtain ⟨v, hv⟩ := exists_words _ hb.defect hE
    exact key w hw v hv fun _ _ => singleEdges_charged _ _ hc b hb.ends
      (fun i a a' => w.good i.val a a') fun j a c => v.good j.val a c

end Main

end HTProof.Pairing.Defect.Intrinsic
end
