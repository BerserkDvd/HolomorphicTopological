module

public import HTProof.Fields.Wall.Restriction
public import HTProof.Fields.DefectCharge
public import HTProof.Fields.Wall.StepRepresentatives

/-!
# The single edge from the letter `e` to the source

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional pair of fields `e` and
`f` take a word `z e w` of the bulk, where `z` is a complex number and `w` a word of the given
theory, and the source `(-1)^(h+t) f` on the wall. The edge from `e` to `f` leaves the restriction
of `w` to the wall, times `z` (`source_term`).

The theorem `single_edge` gives a condition under which only single edges contribute to the vector
field, among the graphs with vertices in the bulk and on the wall. It is similar to the one of
statement D9, but it concerns only the letters which occur in the given words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData JetWord
open Graph.Defect.Intrinsic (laman_single)
open MvPolynomial (C)
open scoped Classical

section SingleEdges

variable {ι κ : Type} {h t r s n : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (χ : Orientation)
  {X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} {b : ι → Prop}

/-- **Only single edges.** Suppose that in every nonzero pairing of two letters of the bulk which
occur in the words `X` one of them is of type `b`. If letters of type `b` occur only at the bulk
vertices, and at most once in each word, then only graphs with two vertices and one edge
contribute. -/
theorem single_edge (h1 : ∀ v u a c i j, (X v).label a = .inl i → (X u).label c = .inl j →
      G.pair i j ≠ 0 → b i ∨ b j) (h2 : ∀ v a i, (X v).label a = .inl i → b i → v ∉ D)
    (h3 : ∀ v a c i j, (X v).label a = .inl i → (X v).label c = .inl j → b i → b j → a = c)
    (p : Matching (JetWord.owner X))
    (hn : pairTerm G A D hd hu hc χ (JetWord.owner X) (JetWord.labels X) (JetWord.jets X) p ≠ 0) :
    n = 1 ∧ p.val.card = 1 := by
  obtain ⟨hg, hl, hp, -⟩ := pairTerm_support G A hd hu hc χ _ _ p hn
  let w := JetWord.owner X
  let y := JetWord.labels X
  have hx (i : Fin (JetWord.size X)) : ∃ a, (X (w i)).label a = y i := by
    obtain ⟨a, ha⟩ := JetWord.place_surj X (rfl : JetWord.owner X i = JetWord.owner X i)
    exact ⟨a, by rw [← JetWord.labels_place X, ha]⟩
  -- the bulk edges
  let q : Matching w := ⟨p.val.filter fun f => ¬internal w D f,
    fun f hf => p.prop.ordered f (Finset.mem_filter.mp hf).1,
    fun f hf => p.prop.separate f (Finset.mem_filter.mp hf).1,
    fun f hf f' hf' => p.prop.unique f (Finset.mem_filter.mp hf).1 f' (Finset.mem_filter.mp hf').1⟩
  have hq : q.val.card = (colors D w y p)ᶜ.card := by
    rw [hl.2.1]
    exact cut_outer_card D p
  have hle : q.val.card ≤ Dᶜ.card := by
    refine card_pairs_le q (fun i => ∃ c, y i = .inl c ∧ b c) Dᶜ (fun f hf => ?_) ?_
    · have k1 := hp f (Finset.mem_filter.mp hf).1
      obtain ⟨i, hi, c, hic, hbc⟩ : ∃ i ∈ ends f, ∃ c, y i = .inl c ∧ b c := by
        unfold pair at k1
        split at k1
        · exact absurd rfl k1
        · obtain ⟨a, ha⟩ := hx (ofLex f).1
          obtain ⟨a', ha'⟩ := hx (ofLex f).2
          rcases k3 : y (ofLex f).1 with i | i <;> rcases k4 : y (ofLex f).2 with j | j <;>
            simp only [y] at k3 k4 <;> simp only [k3, k4] at k1
          · rcases h1 _ _ a a' i j (ha.trans k3) (ha'.trans k4) k1 with k5 | k5
            · exact ⟨_, by simp [ends], i, k3, k5⟩
            · exact ⟨_, by simp [ends], j, k4, k5⟩
          · exact absurd rfl k1
          · exact absurd rfl k1
          · exact absurd (ite_eq_right (Finset.mem_filter.mp hf).2) k1
      obtain ⟨a, ha⟩ := hx i
      exact ⟨i, hi, ⟨c, hic, hbc⟩, Finset.mem_compl.mpr (h2 _ a c (ha.trans hic) hbc)⟩
    · rintro i j hij ⟨c, hic, hbc⟩ ⟨c', hjc, hbc'⟩
      obtain ⟨v, a, a', rfl, rfl⟩ := JetWord.same_owner X hij
      rw [h3 v a a' c c' ((JetWord.labels_place X v a).symm.trans hic)
        ((JetWord.labels_place X v a').symm.trans hjc) hbc hbc']
  obtain ⟨k1, k2⟩ := laman_single hg hd hu hl (hq.symm.trans_le hle)
  exact ⟨by omega, k2⟩

variable {G A} {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (h0 : (0 : Fin 2) ∉ D)

include h0

/-- A single edge between two letters which are not paired gives zero. -/
theorem pairTerm_unpaired {l : ℕ} {w : Fin l → Fin 2} (hw : Monotone w) {i j : Fin l}
    (hi : w i = 0) (hj : w j = 1) (y : Fin l → ι ⊕ κ) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hp : (allFields G A).pair (y i) (y j) = 0) :
    pairTerm G A D hd hu hc (masterOrientation h t r s) w y u (onePair hw hi hj) = 0 := by
  have h1 : wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) (onePair hw hi hj) =
      0 := by
    rw [pair_allFields G A h0 hw hi hj]
    refine mul_eq_zero_of_right _ ((Finset.prod_singleton _ _).trans ?_)
    unfold Fields.coeff
    split
    exacts [rfl, hp]
  unfold pairTerm
  split
  · rw [h1, mul_zero, zero_smul]
  · rfl

/-- If no letter of a word of the bulk is paired with a letter of a word on the defect, a single
edge between them does not contribute. -/
theorem pairSum_zero (x : JetWord ι (h+r)) (v : JetWord (Label ι κ r) h)
    (hx : ∀ a c i, v.label c = .inl i → G.pair (x.label a) i.1 = 0) :
    pairSum G A hd hu hc ![bulkWord κ x, defectWord v] = 0 := by
  rw [pairSum, JetWord.two_words fun {_} w y u => ∑ π : Matching w with π.val.card = 1,
    pairTerm G A D hd hu hc (masterOrientation h t r s) w y u π, sum_onePair (side_mono _ _)]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
    pairTerm_unpaired hc hd hu h0 _ a.prop c.prop _ _ ?_
  obtain ⟨a, ha⟩ := a
  obtain ⟨c, hc⟩ := c
  induction a using Fin.addCases with
  | right a => exact absurd ((side_right a).symm.trans ha) (by decide)
  | left a =>
  induction c using Fin.addCases with
  | left c => exact absurd ((side_left c).symm.trans hc) (by decide)
  | right c =>
    rw [Fin.append_left, Fin.append_right]
    change (allFields G A).pair (.inl (x.label a)) (asJet (v.label c)).1 = 0
    rcases h3 : v.label c with i | i
    · exact hx a c i h3
    · rfl

end SingleEdges

namespace Wall

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} (G : PairingData ι (h+0) (t+1))
  (A : PairingData κ h t)

/-- The value for `e = y` of the restriction of a word without letters `e` to the wall. -/
theorem evaluate_confined (y : ℂ) (w : JetWord ι (h+0)) : (wallLabels G A).evaluate y
    ((theory G.withStep.odd A 0).localClass (confine G.withStep A
      (((allFields G.withStep A).fields.letters fun a => .inl (.inl (w.label a))).realize
        (tensorJets w.jet)))) = restrictClass G A (G.wordClass w) := by
  let L := (theory G.odd A 0).fields.letters fun a => .inl (w.label a, 0)
  have h0 (p : Fin (h+0) → ℕ) : p ∘ Fin.natAdd h = (0 : Fin 0 → ℕ) := Subsingleton.elim _ _
  have h1 : (wallLabels G A).evaluateAlg y (confine G.withStep A
      (((allFields G.withStep A).fields.letters fun a => .inl (.inl (w.label a))).realize
        (tensorJets w.jet))) = L.realize (tensorJets w.jet) := by
    refine Letters.map_realize (H := h) _ L
      (((wallLabels G A).evaluateAlg y).comp (confine G.withStep A)) (fun a p => ?_) _
    refine (congrArg _ (confine_jet G.withStep A (.inl (.inl (w.label a))) p)).trans ?_
    refine ((wallLabels G A).evaluateAlg_jet y _ _).trans ?_
    change jet (theory G.odd A 0).odd (Sum.inl (w.label a, p ∘ Fin.natAdd h)) _ = _
    rw [h0]
    rfl
  have h2 : restrictOp G A (G.operator w) = L.realize (tensorJets w.jet) := by
    refine Letters.map_realize (H := h) (G.fields.letters w.label) L (restrictOp G A)
      (fun a p => ?_) _
    refine (restrictOp_jet G A (w.label a) p).trans ?_
    rw [h0]
    rfl
  refine (descendAlg_class _ _ _).trans (Eq.trans ?_ (restrictClass_class G A _).symm)
  exact congrArg _ (h1.trans h2.symm)

/-- The word `f` on the wall. -/
def sourceWord (ι κ : Type) (h : ℕ) : JetWord (Label (ι ⊕ Bool) κ 0) h :=
  ⟨1, one_pos, fun _ => .inl (.inr true, 0), fun _ => 1⟩

variable {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (h0 : (0 : Fin 2) ∉ D)

include h0

/-- **The single edge from the letter `e` to the source.** Let the letter `z e` stand in front of a
word `w` of the given theory. Joined to the source `f` on the wall it leaves the restriction of `w`
to the wall. -/
theorem pairSum_source (y z : ℂ) (w : JetWord ι (h+0)) :
    (-1 : ℂ)^(h+t) • (wallLabels G A).evaluate y (pairSum G.withStep A hd hu one_pos
      ![bulkWord κ ((oneLetter (C z) w).toWord .inl (.inr false)),
        defectWord (sourceWord ι κ h)]) =
      ((-1 : ℂ)^((h+t) * degree G.odd w) * z) • restrictClass G A (G.wordClass w) := by
  let x : JetWord (ι ⊕ Bool) (h+0) := (oneLetter (C z) w).toWord .inl (.inr false)
  let lab : Fin (x.len + 1) → (ι ⊕ Bool) ⊕ κ :=
    Fin.append (bulkWord κ x).label (defectWord (sourceWord ι κ h)).label
  let u : Fin (x.len + 1) → MvPolynomial (Fin (h+0)) ℂ :=
    Fin.append (bulkWord κ x).jet (defectWord (sourceWord ι κ h)).jet
  let a₀ : Fin (x.len + 1) := Fin.castAdd 1 (Fin.castAdd w.len (0 : Fin 1))
  let g : Fin w.len → Fin (x.len + 1) := fun a => Fin.castAdd 1 (Fin.natAdd 1 a)
  have k1 : side x.len 1 a₀ = 0 := side_left _
  have k2 : side x.len 1 (Fin.natAdd x.len (0 : Fin 1)) = 1 := side_right _
  have hg : StrictMono g := fun a b hab => Nat.add_lt_add_left hab 1
  have hg' (a : Fin (x.len + 1)) : (a ≠ a₀ ∧ a ≠ Fin.natAdd x.len (0 : Fin 1)) ↔ ∃ b, g b = a := by
    have h1 : a₀.val = 0 := rfl
    have h2 : (Fin.natAdd x.len (0 : Fin 1)).val = 1 + w.len := rfl
    have h3 : x.len = 1 + w.len := rfl
    simp only [Ne, Fin.ext_iff, h1, h2]
    constructor
    · intro ⟨h4, h5⟩
      exact ⟨⟨a.val - 1, by omega⟩, show 1 + (a.val - 1) = a.val by omega⟩
    · rintro ⟨b, hb⟩
      have h4 : 1 + b.val = a.val := hb
      omega
  -- the letters and their derivatives
  have x0 : x.label (Fin.castAdd w.len (0 : Fin 1)) = .inr false :=
    Fin.append_left (fun _ : Fin 1 => (Sum.inr false : ι ⊕ Bool)) (Sum.inl ∘ w.label) 0
  have xg (a : Fin w.len) : x.label (Fin.natAdd 1 a) = .inl (w.label a) :=
    Fin.append_right (fun _ : Fin 1 => (Sum.inr false : ι ⊕ Bool)) (Sum.inl ∘ w.label) a
  have lab0 : lab a₀ = .inl (.inr false) :=
    (Fin.append_left _ _ _).trans (congrArg Sum.inl x0)
  have lab1 : lab (Fin.natAdd x.len (0 : Fin 1)) = .inl (.inr true) := Fin.append_right _ _ _
  have labg : lab ∘ g = fun a => .inl (.inl (w.label a)) := funext fun a =>
    (Fin.append_left _ _ _).trans (congrArg Sum.inl (xg a))
  have u0 : u a₀ = C z := (Fin.append_left _ _ _).trans
    (Fin.append_left (fun _ : Fin 1 => C z) w.jet 0)
  have u1 : u (Fin.natAdd x.len (0 : Fin 1)) = 1 := by
    refine (Fin.append_right _ _ _).trans ?_
    change MvPolynomial.rename (Fin.castAdd 0) (1 : MvPolynomial (Fin h) ℂ) *
      ∏ a : Fin 0, MvPolynomial.X (Fin.natAdd h a) ^ (0 : Fin 0 → ℕ) a = 1
    simp
  have ug (a : Fin w.len) : u (g a) = w.jet a := (Fin.append_left _ _ _).trans
    (Fin.append_right (fun _ : Fin 1 => C z) w.jet a)
  have hc' (c : Fin (x.len + 1)) (hc : side x.len 1 c = 1) : c = Fin.natAdd x.len (0 : Fin 1) := by
    induction c using Fin.addCases with
    | left c => exact absurd ((side_left c).symm.trans hc) (by decide)
    | right c => rw [Subsingleton.elim c 0]
  have h1 := pairTerm_onePair G.withStep A hd hu one_pos h0 (side_mono x.len 1) k1 k2 lab u hg hg'
  have h2 : momentumPair 0 (side x.len 1) a₀ (Fin.natAdd x.len (0 : Fin 1)) u g =
      z • tensorJets w.jet := by
    rw [momentumPair, u0, u1, map_one, mul_one, MvPolynomial.aeval_C, ← Algebra.smul_def]
    exact congrArg (z • ·) (Finset.prod_congr rfl fun a _ => by rw [ug])
  -- the sign and the pairing
  have h3 : singleSign h t 0 1 0 * wickFactor (oddPlaces (allFields G.withStep A).odd lab)
      ((allFields G.withStep A).fields.coeff lab) (onePair (side_mono x.len 1) k1 k2) =
        (-1 : ℂ)^((h+t) * degree G.odd w) := by
    let o : Fin (x.len + 1) → Bool := (allFields G.withStep A).odd ∘ lab
    have k3 : o a₀ = false := congrArg (allFields G.withStep A).odd lab0
    have k4 : o (Fin.natAdd x.len (0 : Fin 1)) = (h+t).bodd :=
      congrArg (allFields G.withStep A).odd lab1
    have k5 : (∑ i, if i < Fin.natAdd x.len (0 : Fin 1) ∧ i ≠ a₀ then (o i).toNat else 0) =
        degree G.odd w := by
      have k9 (a : Fin w.len) : o (g a) = G.odd (w.label a) :=
        congrArg (allFields G.withStep A).odd (congrFun labg a)
      refine (Fin.sum_univ_add (a := x.len) (b := 1) _).trans ?_
      rw [Fin.sum_univ_one, ite_eq_right fun h4 => lt_irrefl _ h4.1, add_zero]
      refine (Fin.sum_univ_add (a := 1) (b := w.len) _).trans ?_
      rw [Fin.sum_univ_one, ite_eq_right fun h4 => h4.2 rfl, zero_add, JetWord.degree, oddPlaces,
        Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left ⟨show 1 + a.val < 1 + w.len + 0 by omega, ((hg' (g a)).mpr ⟨a, rfl⟩).1⟩]
      refine (congrArg Bool.toNat (k9 a)).trans ?_
      cases G.odd (w.label a) <;> rfl
    have k6 : (allFields G.withStep A).fields.coeff lab
        (toLex (a₀, Fin.natAdd x.len (0 : Fin 1))) = (-1 : ℂ)^(h+0+(t+1)) := by
      refine (ite_eq_right fun h4 => ?_).trans ?_
      · exact absurd (k1.symm.trans ((congrArg _ h4).trans k2)) (by decide)
      · change (allFields G.withStep A).pair (lab a₀) (lab (Fin.natAdd x.len (0 : Fin 1))) = _
        rw [lab0, lab1]
        rfl
    have k7 := signs_onePair (side_mono x.len 1) k1 k2 o
    rw [k3, k4, k5, Bool.toNat_false, zero_mul, zero_add] at k7
    have k8 : (-1 : ℂ)^((h+t).bodd.toNat * degree G.odd w) = (-1)^((h+t) * degree G.odd w) := by
      rw [pow_mul, pow_mul, ← Nat.mod_two_of_bodd, ← neg_one_pow_eq_pow_mod_two]
    refine (congrArg _ (congrArg₂ (· * ·) k7 ((Finset.prod_singleton _ _).trans k6))).trans ?_
    rw [k8, singleSign, ite_eq_left rfl, mul_left_comm, negOne_sq, mul_one]
  rw [h2, h3, labg, map_smul, map_smul, map_smul, smul_smul] at h1
  rw [pairSum, JetWord.two_words fun {_} w y u => ∑ π : Matching w with π.val.card = 1,
    pairTerm G.withStep A D hd hu one_pos (masterOrientation h t 0 1) w y u π,
    sum_onePair (side_mono _ _), Finset.sum_eq_single ⟨a₀, k1⟩, Finset.sum_eq_single ⟨_, k2⟩,
    ← map_smul]
  · exact (congrArg _ h1).trans ((map_smul _ _ _).trans
      (congrArg _ (evaluate_confined G A y w)))
  · exact fun c _ hn => (hn (Subtype.ext (hc' c.val c.prop))).elim
  · exact fun h4 => (h4 (Finset.mem_univ _)).elim
  · rintro ⟨a, ha⟩ _ hn
    refine Finset.sum_eq_zero fun c _ => pairTerm_unpaired one_pos hd hu h0 _ ha c.prop _ _ ?_
    obtain ⟨b, rfl⟩ := (hg' a).mp ⟨fun h4 => hn (Subtype.ext h4), fun h4 => absurd
      (ha.symm.trans ((congrArg _ h4).trans k2)) (by decide)⟩
    change (allFields G.withStep A).pair (lab (g b)) (lab c.val) = 0
    rw [hc' c.val c.prop, lab1, show lab (g b) = _ from congrFun labg b]
    rfl
  · exact fun h4 => (h4 (Finset.mem_univ _)).elim

omit h0 in
/-- The parity of the source. -/
theorem degree_source : degree (Sum.elim G.withStep.odd A.odd) (defectWord (sourceWord ι κ h)) =
    (h+t).bodd.toNat := by
  unfold JetWord.degree oddPlaces
  rw [Finset.card_filter]
  refine (Fin.sum_univ_one _).trans ?_
  change (if (true && (h+0+(t+1)-1).bodd) = true then 1 else 0) = _
  rw [Bool.true_and, show h+0+(t+1)-1 = h+t by omega]
  cases (h+t).bodd <;> rfl

variable {G A}

/-- **The contribution of a word `z e w` with the coefficient `c` and of the source** to the vector
field is `z c` times the restriction of `w` to the wall, with the sign `(-1)^(h+t)`. The coefficient
can be odd. -/
theorem source_term (y z : ℂ) (w : JetWord ι (h+0)) (u : ℕ) (c : R)
    (hw : (-1 : ℂ)^(degree G.odd w + u) = (-1 : ℂ)^(h+0+(t+1))) :
    (-1 : ℂ)^(h+t) • ((wallLabels G A).evaluate y).rTensor R
      (pairSum G.withStep A hd hu one_pos
        ![bulkWord κ ((oneLetter (C z) w).toWord .inl (.inr false)), defectWord (sourceWord ι κ h)]
          ⊗ₜ[ℂ] (interchange u (degree (Sum.elim G.withStep.odd A.odd)
            (defectWord (sourceWord ι κ h))) • (c * (leafSign h t * 1) • (1 : R)))) =
      (-1 : ℂ)^(h+t) • z • (restrictClass G A (G.wordClass w) ⊗ₜ[ℂ] c) := by
  have h1 : (-1 : ℂ)^((h+t) * degree G.odd w) * interchange u (h+t).bodd.toNat = 1 := by
    rw [interchange, mul_comm u, pow_mul (-1 : ℂ) (h+t).bodd.toNat, ← Nat.mod_two_of_bodd,
      ← neg_one_pow_eq_pow_mod_two, ← pow_mul, ← pow_add, ← mul_add, mul_comm, pow_mul, hw,
      ← pow_mul, show h+0+(t+1) = h+t+1 by omega, mul_comm]
    exact (Nat.even_mul_succ_self (h+t)).neg_one_pow
  rw [LinearMap.rTensor_tmul, smul_tmul', pairSum_source G A hd hu h0, degree_source,
    mul_smul_comm, mul_one, mul_one, smul_smul, tmul_smul, smul_tmul', smul_smul, smul_tmul',
    smul_tmul', smul_smul, leafSign]
  refine congrArg (· ⊗ₜ[ℂ] c) (congrArg (· • _) ?_)
  linear_combination (z * (-1 : ℂ)^(h+t)) * h1

end Wall

end HTProof.Pairing.Defect.Intrinsic
end
