module

public import HTProof.Fields.SinglePair
public import HTProof.Fields.OperatorVacuum

/-!
# One contraction between two words of jets

Layer F of `SPEC.md`, statement F2. Take two words of jets `x_0 ⋯ x_m` and `y_0 ⋯ y_n`. The
contraction of `x_i` with `y_j` gives the pairing of their labels, the sign which moves `x_i`
and then `y_j` to the front, and the product of the remaining letters with the derivatives of
`SinglePair.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Koszul
open scoped Classical

variable {H T k l m n : ℕ}

section Realize

variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

omit [Algebra ℂ A] in
theorem orderedProduct_append (f : Fin (k + l) → A) :
    orderedProduct f = orderedProduct (fun i => f (Fin.castAdd l i)) *
      orderedProduct (fun i => f (Fin.natAdd k i)) := by
  have h {r : ℕ} (g : Fin r → A) : orderedProduct g = (List.ofFn g).prod := by
    induction r with
    | zero => simp [orderedProduct]
    | succ r ih => rw [orderedProduct, ih, List.ofFn_succ, List.prod_cons]
  rw [h, h, h, ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

namespace Letters

/-- The first block of letters. -/
def first (L : Letters d (k + l)) : Letters d k :=
  ⟨fun i => L.jet (Fin.castAdd l i), fun i => L.step (Fin.castAdd l i)⟩

/-- The second block of letters. -/
def second (L : Letters d (k + l)) : Letters d l :=
  ⟨fun i => L.jet (Fin.natAdd k i), fun i => L.step (Fin.natAdd k i)⟩

theorem realize_append (L : Letters d (k + l)) (Q : Jets (Fin k) H) (P : Jets (Fin l) H) :
    L.realize (rename (Prod.map (Fin.castAdd l) id) Q *
      rename (Prod.map (Fin.natAdd k) id) P) = L.first.realize Q * L.second.realize P := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => rw [map_add, add_mul, map_add, h, h', map_add, add_mul]
  | monomial q c =>
    induction P using MvPolynomial.induction_on' with
    | add P P' h h' => rw [map_add, mul_add, map_add, h, h', map_add, mul_add]
    | monomial p c' =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, L.realize_monomial,
        L.first.realize_monomial, L.second.realize_monomial, smul_mul_smul_comm]
      congr 1
      rw [word, orderedProduct_append, word, word]
      have h₁ : Function.Injective (Prod.map (Fin.castAdd l) id : Fin k × Fin H → _) :=
        (Fin.castAdd_injective k l).prodMap Function.injective_id
      have h₂ : Function.Injective (Prod.map (Fin.natAdd k) id : Fin l × Fin H → _) :=
        (Fin.natAdd_injective l k).prodMap Function.injective_id
      congr 1
      · refine congrArg orderedProduct (funext fun i => congrArg (L.jet _) (funext fun a => ?_))
        have h := Finsupp.mapDomain_apply_of_injective h₁ q (i, a)
        have h0 := Finsupp.mapDomain_of_notMem_range (f := Prod.map (Fin.natAdd k) id) p
          (Fin.castAdd l i, a) (by
            rintro ⟨⟨j, b⟩, hj⟩
            have := congrArg (fun x : Fin (k + l) × Fin H => x.1.val) hj
            simp at this
            omega)
        rw [Finsupp.add_apply]
        exact (congrArg₂ (· + ·) h h0).trans (add_zero _)
      · refine congrArg orderedProduct (funext fun i => congrArg (L.jet _) (funext fun a => ?_))
        have h := Finsupp.mapDomain_apply_of_injective h₂ p (i, a)
        have h0 := Finsupp.mapDomain_of_notMem_range (f := Prod.map (Fin.castAdd l) id) q
          (Fin.natAdd k i, a) (by
            rintro ⟨⟨j, b⟩, hj⟩
            have := congrArg (fun x : Fin (k + l) × Fin H => x.1.val) hj
            simp at this
            omega)
        rw [Finsupp.add_apply]
        exact (congrArg₂ (· + ·) h0 h).trans (zero_add _)

end Letters

end Realize

/-- The vertex of a letter when the first word has `m` letters. -/
def side (m n : ℕ) : Fin (m + n) → Fin 2 := Fin.append (fun _ => 0) (fun _ => 1)

theorem side_mono (m n : ℕ) : Monotone (side m n) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [side, Fin.append_left, Fin.append_right] <;> intro h
  · exact le_rfl
  · exact Fin.zero_le _
  · simp [Fin.le_def] at h
    omega
  · exact le_rfl

theorem side_left (i : Fin m) : side m n (Fin.castAdd n i) = 0 := Fin.append_left _ _ i

theorem side_right (j : Fin n) : side m n (Fin.natAdd m j) = 1 := Fin.append_right _ _ j

/-- The letters left by the pair `i, j`. -/
def survivors (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin (m + n) → Fin ((m + 1) + (n + 1)) :=
  Fin.append (Fin.castAdd (n + 1) ∘ i.succAbove) (Fin.natAdd (m + 1) ∘ j.succAbove)

theorem survivors_mono (i : Fin (m + 1)) (j : Fin (n + 1)) : StrictMono (survivors i j) := by
  intro r s
  induction r using Fin.addCases <;> induction s using Fin.addCases <;>
    simp only [survivors, Fin.append_left, Fin.append_right, Function.comp_apply] <;> intro h
  · exact Fin.strictMono_succAbove i h
  · exact Nat.lt_add_right _ (i.succAbove _).isLt
  · have h' := Fin.lt_def.mp h
    rw [Fin.val_natAdd, Fin.val_castAdd] at h'
    omega
  · exact Nat.add_lt_add_left (Fin.strictMono_succAbove j
      (Nat.lt_of_add_lt_add_left (Fin.lt_def.mp h))) (m + 1)

theorem mem_survivors (i : Fin (m + 1)) (j : Fin (n + 1)) (r : Fin ((m + 1) + (n + 1))) :
    (r ≠ Fin.castAdd (n + 1) i ∧ r ≠ Fin.natAdd (m + 1) j) ↔ ∃ s, survivors i j s = r := by
  constructor
  · rintro ⟨h₁, h₂⟩
    induction r using Fin.addCases with
    | left r =>
      obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (show r ≠ i from fun h => h₁ (h ▸ rfl))
      exact ⟨Fin.castAdd n s, by simp [survivors]⟩
    | right r =>
      obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (show r ≠ j from fun h => h₂ (h ▸ rfl))
      exact ⟨Fin.natAdd m s, by simp [survivors]⟩
  · rintro ⟨s, rfl⟩
    induction s using Fin.addCases with
    | left s =>
      simp only [survivors, Fin.append_left, Function.comp_apply]
      refine ⟨fun h => Fin.succAbove_ne i s (Fin.castAdd_injective _ _ h), fun h => ?_⟩
      have := congrArg Fin.val h
      simp at this
      omega
    | right s =>
      simp only [survivors, Fin.append_right, Function.comp_apply]
      refine ⟨fun h => ?_, fun h => Fin.succAbove_ne j s (Fin.natAdd_injective _ _ h)⟩
      have := congrArg Fin.val h
      simp at this
      omega

section Sign

/-- The number of odd letters of a word. -/
def oddTotal (o : Fin n → Bool) : ℕ := ∑ i, (o i).toNat

/-- The number of odd letters before a given place. -/
def oddBefore (o : Fin n → Bool) (i : Fin n) : ℕ := ∑ j, if j < i then (o j).toNat else 0

theorem signs_onePair {w : Fin l → Fin 2} (hw : Monotone w) {s t : Fin l} (hs : w s = 0)
    (ht : w t = 1) (o : Fin l → Bool) :
    signs (Finset.univ.filter fun i => o i = true) (grouped w)
        (grouped (rankOf (onePair hw hs ht))) =
      (-1 : ℂ) ^ ((o s).toNat * oddBefore o s +
        (o t).toNat * ∑ i, if i < t ∧ i ≠ s then (o i).toNat else 0) := by
  let p := onePair hw hs ht
  have hst : s < t := by
    have h := p.prop.ordered (toLex (s, t)) (Finset.mem_singleton_self _)
    exact h
  have hr (i : Fin l) : rankOf p i = Fin.castSucc (⟨0, Nat.one_pos⟩ : Fin 1) ↔ i = s ∨ i = t := by
    refine (rank_fibre p (⟨0, Nat.one_pos⟩ : Fin 1) i).trans ?_
    rw [Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))]
    simp [ends]
  have hv (i : Fin l) : (rankOf p i).val = if i = s ∨ i = t then 0 else 1 := by
    have h2 : (rankOf p i).val < 2 := (rankOf p i).isLt
    split
    · rename_i h
      exact congrArg Fin.val ((hr i).mpr h)
    · rename_i h
      have h0 : (rankOf p i).val ≠ 0 := fun h' => h ((hr i).mp (Fin.ext h'))
      omega
  have hf (i j : Fin l) (h : i < j) : flip (grouped w i j) (grouped (rankOf p) i j) =
      if (j = s ∨ j = t) ∧ ¬(i = s ∨ i = t) then -1 else 1 := by
    have h1 : grouped w i j := (hw h.le).lt_or_eq.imp id (fun he => ⟨he, h⟩)
    have h2 : grouped (rankOf p) i j ↔ ¬((j = s ∨ j = t) ∧ ¬(i = s ∨ i = t)) := by
      unfold grouped
      rw [Fin.lt_def, Fin.ext_iff, hv, hv]
      by_cases hi : i = s ∨ i = t <;> by_cases hj : j = s ∨ j = t <;> simp [hi, hj, h]
    rw [Koszul.flip]
    by_cases hc : (j = s ∨ j = t) ∧ ¬(i = s ∨ i = t)
    · rw [ite_eq_left hc, ite_eq_right fun h' => (h2.mp (h'.mp h1)) hc]
    · rw [ite_eq_right hc, ite_eq_left ⟨fun _ => h2.mpr hc, fun _ => h1⟩]
  have ho (i : Fin l) (c : ℂ) : (if o i = true then c else 1) = c ^ (o i).toNat := by
    cases o i <;> simp
  have hp (P : Fin l → Prop) [DecidablePred P] : ∏ i ∈ Finset.univ.filter (fun i => o i = true),
      (if P i then (-1 : ℂ) else 1) = (-1) ^ ∑ i, if P i then (o i).toNat else 0 := by
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ho]
    split_ifs <;> simp
  rw [signs, Finset.prod_comm]
  have hj (j : Fin l) : (∏ i ∈ Finset.univ.filter (fun i => o i = true),
      if i < j then flip (grouped w i j) (grouped (rankOf p) i j) else 1) =
      (if j = s then (-1 : ℂ) ^ oddBefore o s else 1) *
        if j = t then (-1 : ℂ) ^ (∑ i, if i < t ∧ i ≠ s then (o i).toNat else 0) else 1 := by
    have he (i : Fin l) : (if i < j then flip (grouped w i j) (grouped (rankOf p) i j) else 1) =
        if i < j ∧ (j = s ∨ j = t) ∧ ¬(i = s ∨ i = t) then (-1 : ℂ) else 1 := by
      by_cases h : i < j
      · simp only [h, ↓reduceIte, true_and]
        exact hf i j h
      · simp [h]
    simp only [he]
    rw [hp fun i => i < j ∧ (j = s ∨ j = t) ∧ ¬(i = s ∨ i = t)]
    by_cases h1 : j = s
    · subst h1
      simp only [hst.ne, ↓reduceIte, mul_one, or_false, true_and]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i < j
      · simp [h, h.ne, (h.trans hst).ne]
      · simp [h]
    · by_cases h2 : j = t
      · subst h2
        simp only [h1, ↓reduceIte, one_mul, or_true, true_and]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i < j
        · simp [h, h.ne]
        · simp [h]
      · simp [h1, h2]
  refine (Finset.prod_congr rfl fun j _ => hj j).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ho]
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (o s).toNat, mul_comm (o t).toNat]

/-- The sign of the pair `i, j` of two consecutive words. -/
def pairSign (o : Fin (m + 1) → Bool) (o' : Fin (n + 1) → Bool) (i : Fin (m + 1))
    (j : Fin (n + 1)) : ℂ :=
  (-1) ^ ((o i).toNat * oddBefore o i +
    (o' j).toNat * (oddTotal (o ∘ i.succAbove) + oddBefore o' j))

theorem signs_side (o : Fin (m + 1) → Bool) (o' : Fin (n + 1) → Bool) (i : Fin (m + 1))
    (j : Fin (n + 1)) :
    signs (Finset.univ.filter fun r => (Fin.append o o' : Fin _ → Bool) r = true)
        (grouped (side (m + 1) (n + 1)))
        (grouped (rankOf (onePair (side_mono (m + 1) (n + 1)) (side_left i) (side_right j)))) =
      pairSign o o' i j := by
  rw [signs_onePair, pairSign, Fin.append_left, Fin.append_right]
  congr 3
  · rw [oddBefore, Fin.sum_univ_add, oddBefore]
    simp only [Fin.append_left, Fin.append_right]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
      (Finset.sum_eq_zero fun r _ => ?_)).trans (add_zero _)
    · rfl
    · refine ite_eq_right fun h => ?_
      have := Fin.lt_def.mp h
      rw [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  · rw [Fin.sum_univ_add, oddTotal, oddBefore]
    simp only [Fin.append_left, Fin.append_right]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
    · rw [Fin.sum_univ_succAbove _ i]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun r _ => ite_eq_left ⟨?_, fun h => ?_⟩
      · exact Nat.lt_add_right _ (i.succAbove r).isLt
      · exact Fin.succAbove_ne i r (Fin.castAdd_injective _ _ h)
    · have h1 : (Fin.natAdd (m + 1) r < Fin.natAdd (m + 1) j ∧
          Fin.natAdd (m + 1) r ≠ Fin.castAdd (n + 1) i) ↔ r < j := by
        constructor
        · exact fun h => Nat.lt_of_add_lt_add_left (Fin.lt_def.mp h.1)
        · refine fun h => ⟨Nat.add_lt_add_left h _, fun h' => ?_⟩
          have := congrArg Fin.val h'
          rw [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
      simp only [h1]

end Sign

namespace Operator.PairingData

open JetWord

variable {ι : Type} (G : PairingData ι H T)

/-- The value of one pair, in terms of the enumeration `g` of the remaining letters. -/
theorem output_onePair (hd : 0 < H + T) {w : Fin l → Fin 2} (hw : Monotone w) {s t : Fin l}
    (hs : w s = 0) (ht : w t = 1) (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ)
    {g : Fin k → Fin l} (hg : StrictMono g) (hu : ∀ i, (i ≠ s ∧ i ≠ t) ↔ ∃ r, g r = i) :
    G.realizeClass (a ∘ freeLabel (onePair hw hs ht))
        (G.output a 1 (onePair hw hs ht) (tensorJets u)) =
      (diagonal (H + T) 2 * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) (onePair hw hs ht)) •
        G.localClass ((G.fields.letters (a ∘ g)).realize (pairPolynomial w s t u g)) := by
  let p := onePair hw hs ht
  have hf := freeLabel_unique p hg (fun i => (mem_unused_onePair hw hs ht i).trans (hu i))
    (fun {k} f => G.localClass ((G.fields.letters (a ∘ f)).realize (pairPolynomial w s t u f)))
  rw [← hf, ← wickJet_onePair hw hs ht hd u, output]
  have hL : (graph p).Laman H T := (graph p : Graph 2 1).laman_one_edge H T
  by_cases hn : (unused p).Nonempty
  · rw [ite_eq_left ⟨Finset.singleton_nonempty _, hL, hn⟩, one_pow, one_smul, map_smul,
      realizeClass_apply]
    rfl
  · rw [ite_eq_right (fun h => hn h.2.2), map_zero]
    have h0 : (unused p).card = 0 := by simpa using hn
    symm
    refine smul_eq_zero_of_right _ ?_
    change (totalsOp G.odd H).mkQ (remove G.odd H _) = 0
    rw [remove_empty _ h0, map_zero]

end Operator.PairingData

end HTProof.Pairing
end
