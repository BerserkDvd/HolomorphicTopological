module

public import HTProof.Fields.DefectOneEdge
public import HTProof.Fields.ClassicalBracket

/-!
# One contraction between a word of the bulk and a word on the defect

Layer F, for statement D9 of `SPEC.md`, section 7. Take a word `x_0 ⋯ x_m` of jets of bulk fields,
of the parity of the dimension `d` of the bulk, and a word `y_0 ⋯ y_n` of jets of letters on the
defect, of the parity of the dimension of the defect. The sum over the matchings with one pair, a
letter of each word, with the sign of the vector field, is

  `(-1)^d {x_0 ⋯ x_m, y_0 ⋯ y_n}`,

the charge of the first word on the second (`bulkCharge`), modulo total derivatives and constants.
The bulk vertex may come first (`pairSum_first`) or second (`pairSum_second`).

The charge of a word on a word (`bulkCharge_word`) is the sum over the pairs `x_i, y_j` of the terms

  `± ⟨x_i, y_j⟩ (-∂)^(p_i) ∂^(q_j) (x_0 ⋯ x̂_i ⋯ x_m) · y_0 ⋯ ŷ_j ⋯ y_n`,

restricted to the defect, where `p_i` and `q_j` are the orders of the paired jets. The sign moves
`x_i` to the front of the first word and `y_j` to the front of the second. If the bulk vertex comes
second, the sign of the edge, the graded symmetry of the pairing, the sign of the matching and the
exchange of the remaining factors give the same result (`second_sign`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator Operator.PairingData
open scoped Classical

variable {H T h r m n : ℕ}

section Side

/-- The matchings with one pair of two consecutive words. -/
theorem sum_side {M : Type*} [AddCommMonoid M] (F : Matching (side (m + 1) (n + 1)) → M) :
    ∑ p : Matching (side (m + 1) (n + 1)) with p.val.card = 1, F p =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        F (onePair (side_mono (m + 1) (n + 1)) (side_left i) (side_right j)) := by
  rw [sum_onePair (side_mono (m + 1) (n + 1))]
  let f : Fin (m + 1) → {s // side (m + 1) (n + 1) s = 0} :=
    fun i => ⟨Fin.castAdd (n + 1) i, side_left i⟩
  let g : Fin (n + 1) → {t // side (m + 1) (n + 1) t = 1} :=
    fun j => ⟨Fin.natAdd (m + 1) j, side_right j⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i i' h => Fin.castAdd_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨r, hr⟩
    induction r using Fin.addCases with
    | left r => exact ⟨r, rfl⟩
    | right r => exact absurd ((side_right r).symm.trans hr) (by decide)
  have hg : Function.Bijective g := by
    refine ⟨fun i i' h => Fin.natAdd_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨r, hr⟩
    induction r using Fin.addCases with
    | left r => exact absurd ((side_left r).symm.trans hr) (by decide)
    | right r => exact ⟨r, rfl⟩
  rw [← hf.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (hg.sum_comp _).symm

/-- Two words as inputs, written as consecutive words. -/
theorem Operator.JetWord.two_words {ν : Type} {M : Sort*} (F : ∀ {l : ℕ}, (Fin l → Fin 2) →
    (Fin l → ν) → (Fin l → MvPolynomial (Fin H) ℂ) → M) (x y : JetWord ν H) :
    F (JetWord.owner ![x, y]) (JetWord.labels ![x, y]) (JetWord.jets ![x, y]) =
      F (side x.len y.len) (Fin.append x.label y.label) (Fin.append x.jet y.jet) := by
  refine (JetWord.reads_unique _ _ _ ![x, y] (side_mono x.len y.len) (fun v => ?_)
    fun {_} w a u _ => F w a u).symm
  fin_cases v
  · refine ⟨Fin.castAdd y.len, fun _ _ h => h, side_left, fun _ => Fin.append_left _ _ _,
      fun _ => Fin.append_left _ _ _, fun r hr => ?_⟩
    induction r using Fin.addCases with
    | left r => exact ⟨r, rfl⟩
    | right r => exact absurd ((side_right r).symm.trans hr) (by decide)
  · refine ⟨Fin.natAdd x.len, fun _ _ h => Nat.add_lt_add_left h _, side_right,
      fun _ => Fin.append_right _ _ _, fun _ => Fin.append_right _ _ _, fun r hr => ?_⟩
    induction r using Fin.addCases with
    | left r => exact absurd ((side_left r).symm.trans hr) (by decide)
    | right r => exact ⟨r, rfl⟩

variable {ι : Type} (G : PairingData ι H T)

/-- The sign and the pairing of one pair of two consecutive words. -/
theorem wickFactor_side (a : Fin (m + 1) → ι) (b : Fin (n + 1) → ι) (i : Fin (m + 1))
    (j : Fin (n + 1)) :
    wickFactor (oddPlaces G.odd (Fin.append a b)) (G.fields.coeff (Fin.append a b))
        (onePair (side_mono (m + 1) (n + 1)) (side_left i) (side_right j)) =
      pairSign (G.odd ∘ a) (G.odd ∘ b) i j * G.pair (a i) (b j) := by
  have hs : oddPlaces G.odd (Fin.append a b) = Finset.univ.filter fun r =>
      (Fin.append (G.odd ∘ a) (G.odd ∘ b) : Fin _ → Bool) r = true := by
    ext r
    simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    induction r using Fin.addCases <;> simp
  rw [wickFactor, hs, signs_side]
  change _ * (∏ e ∈ {toLex (Fin.castAdd (n + 1) i, Fin.natAdd (m + 1) j)}, _) = _
  rw [Finset.prod_singleton, G.coeff_append]

variable (a : Fin (m + 1) → ι) (p : Fin (m + 1) → Fin H → ℕ) (b : Fin (n + 1) → ι)
  (q : Fin (n + 1) → Fin H → ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))

/-- The operators left by the pair `i, j`, with the derivatives on the rest of the first word. -/
theorem realize_first : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).realize
    (momentumPair 0 (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i) (Fin.natAdd (m + 1) j)
      (Fin.append (fun i => orders (p i)) fun j => orders (q j)) (survivors i j)) =
    (-1 : ℂ) ^ (∑ c, p i c) •
      (iterD G.odd (p i + q j) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) *
        product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove)) := by
  rw [← G.realize_pair a p b q i j]
  congr 1
  have h (c : Fin H) : jetAt (side (m + 1) (n + 1) ∘ survivors i j) 0 c =
      momentum (side (m + 1) (n + 1) ∘ survivors i j) c := rfl
  simp only [momentumPair, pairPolynomial, ite_true, neg_one_smul, neg_neg, h]

/-- The operators left by the pair `i, j`, with the derivatives on the rest of the second word. -/
theorem realize_second : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).realize
    (momentumPair 1 (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i) (Fin.natAdd (m + 1) j)
      (Fin.append (fun i => orders (p i)) fun j => orders (q j)) (survivors i j)) =
    (-1 : ℂ) ^ (∑ c, q j c) •
      (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove) *
        iterD G.odd (p i + q j) (product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove))) := by
  let u : Fin ((m + 1) + (n + 1)) → MvPolynomial (Fin H) ℂ :=
    Fin.append (fun i => orders (p i)) fun j => orders (q j)
  have hm (c : Fin H) : jetAt (side (m + 1) (n + 1) ∘ survivors i j) 1 c =
      rename (Prod.map (Fin.natAdd m) id) (total c) := by
    rw [jetAt, Fin.sum_univ_add, total, map_sum]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun r _ => ?_)
      (Finset.sum_congr rfl fun r _ => ?_)).trans (zero_add _)
    · simp [survivors, side_left]
    · simp [survivors, side_right, rename_X]
  have hv (ε : ℂ) (v : MvPolynomial (Fin H) ℂ) :
      aeval (fun c => ε • jetAt (side (m + 1) (n + 1) ∘ survivors i j) 1 c) v =
        rename (Prod.map (Fin.natAdd m) id) (aeval (fun c => ε • total c) v) := by
    simp only [hm, ← map_smul]
    exact (DFunLike.congr_fun (comp_aeval (R := ℂ) (fun c => ε • (total c : Jets (Fin n) H))
      (rename (Prod.map (Fin.natAdd m) id))) v).symm
  have hp : momentumPair 1 (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i)
      (Fin.natAdd (m + 1) j) u (survivors i j) =
      rename (Prod.map (Fin.castAdd n) id) (tensorJets fun r => orders (p (i.succAbove r))) *
        rename (Prod.map (Fin.natAdd m) id) (aeval (fun c => -total c) (orders (q j)) *
          (aeval (fun c => total c) (orders (p i)) *
            tensorJets fun r => orders (q (j.succAbove r)))) := by
    have h₁ := hv 1 (orders (p i))
    have h₂ := hv (-1) (orders (q j))
    simp only [neg_one_smul, one_smul] at h₁ h₂
    rw [momentumPair, Fin.prod_univ_add]
    simp only [u, Fin.append_left, Fin.append_right, survivors, Function.comp_apply, one_ne_zero,
      ite_false, one_smul]
    change aeval (fun c => jetAt (side (m + 1) (n + 1) ∘ survivors i j) 1 c) (orders (p i)) *
      aeval (fun c => -jetAt (side (m + 1) (n + 1) ∘ survivors i j) 1 c) (orders (q j)) * _ = _
    rw [h₁, h₂]
    simp only [tensorJets, map_mul, map_prod, rename_rename]
    have hc (x y z z' : Jets (Fin (m + n)) H) : x * y * (z * z') = z * (y * (x * z')) := by ring
    exact hc _ _ _ _
  rw [hp, Letters.realize_append]
  have hf : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).first =
      G.fields.letters (a ∘ i.succAbove) := by
    simp [Letters.first, Fields.letters, survivors]
  have hs : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).second =
      G.fields.letters (b ∘ j.succAbove) := by
    simp [Letters.second, Fields.letters, survivors]
  rw [hf, hs, G.realize_neg_orders, G.realize_orders, iterD_add, mul_smul_comm, add_comm (q j)]
  exact congrArg _ (congrArg₂ (· * ·) (G.realize_product (a ∘ i.succAbove) (p ∘ i.succAbove))
    (congrArg _ (G.realize_product (b ∘ j.succAbove) (q ∘ j.succAbove))))

theorem orders_append (q : Fin h → ℕ) (n : Fin r → ℕ) : orders (Fin.append q n) =
    rename (Fin.castAdd r) (orders q) * ∏ a, X (Fin.natAdd h a) ^ n a := by
  rw [orders, Fin.prod_univ_add, orders, map_prod]
  simp only [Fin.append_left, Fin.append_right, map_pow, rename_X]

end Side

section Signs

theorem even_of_sign {i j : ℕ} (he : (-1 : ℂ) ^ i = (-1) ^ j) : Even i ↔ Even j := by
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj
  · exact iff_of_true hi hj
  · rw [hi.neg_one_pow, hj.neg_one_pow] at he
    norm_num at he
  · rw [hi.neg_one_pow, hj.neg_one_pow] at he
    norm_num at he
  · exact iff_of_false (Nat.not_even_iff_odd.mpr hi) (Nat.not_even_iff_odd.mpr hj)

/-- The signs of a pair if the bulk vertex comes second. Here `α` and `β` are the parities of the
paired letters of the bulk and of the defect, `x` and `y` those of the letters in front of them, and
`x'` and `y'` those of the remaining words. The factors are the sign of the edge, the sign of the
matching, the symmetry of the pairing and the exchange of the remaining words. -/
theorem second_sign {d p α β x y x' y' : ℕ} (hd : 0 < d) (h1 : Even (α + β) ↔ Even (d - 1))
    (h2 : Even (α + x') ↔ Even d) (h3 : Even (β + y') ↔ Even p) :
    (-1 : ℂ) ^ (d * p) * (-1) ^ (β * y + α * (y' + x)) * (-1) ^ (d + α * β) * (-1) ^ (y' * x') =
      (-1) ^ d * ((-1) ^ (α * x) * (-1) ^ (β * y)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one] at h1
  simp only [← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.succ_eq_add_one, Nat.not_even_one, iff_false]
    at h1 h2 h3 ⊢
  grind

end Signs

end HTProof.Pairing

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData MvPolynomial
open scoped Classical

variable {ι κ : Type} {h t r s m n : ℕ}
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

section Confine

/-- An operator of the bulk theory among the operators with all fields. -/
def bulkOp : Alg G.odd (h+r) →ₐ[ℂ] Alg (allFields G A).odd (h+r) :=
  Operator.lift G.odd (fun i p => jet _ (.inl i) p)
    fun i j p q => commute (allFields G A).odd (.inl i) (.inl j) p q

theorem bulkOp_jet (i : ι) (p : Fin (h+r) → ℕ) :
    bulkOp G A (jet G.odd i p) = jet _ (.inl i) p := lift_jet _ _ _ _ _

theorem bulkOp_iterD (p : Fin (h+r) → ℕ) (x : Alg G.odd (h+r)) :
    bulkOp G A (iterD G.odd p x) = iterD _ p (bulkOp G A x) := by
  have hD (c : Fin (h+r)) (x : Alg G.odd (h+r)) : bulkOp G A ((derivatives G.odd (h+r)).D c x) =
      (derivatives (allFields G A).odd (h+r)).D c (bulkOp G A x) := by
    induction x using Operator.induction G.odd with
    | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
    | j i p => rw [Operator.step, bulkOp_jet, bulkOp_jet, Operator.step]
    | mul x y hx hy =>
      rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  induction p using orders_induction with
  | zero => rw [iterD_zero, iterD_zero]
  | step p a ih => rw [iterD_step, hD, ih, iterD_step]

theorem confine_bulkOp (x : Alg G.odd (h+r)) : confine G A (bulkOp G A x) = restrictOp G A x := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [bulkOp_jet, confine_jet, restrictOp_jet]; rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Derivatives of a word of the bulk theory have their restriction as value on the defect. -/
theorem confine_word (P : Fin (h+r) → ℕ) (a : Fin m → ι) (p : Fin m → Fin (h+r) → ℕ) :
    confine G A (iterD _ P (product (allFields G A).odd (Sum.inl ∘ a) p)) =
      restrictOp G A (iterD G.odd P (product G.odd a p)) := by
  have h1 : product (allFields G A).odd (Sum.inl ∘ a) p = bulkOp G A (product G.odd a p) := by
    rw [product, product, map_orderedProduct]
    exact congrArg orderedProduct (funext fun i => (bulkOp_jet G A _ _).symm)
  rw [h1, ← bulkOp_iterD, confine_bulkOp]

/-- The field of a letter on the defect. -/
abbrev letterField (x : Label ι κ r) : ι ⊕ κ := (asJet x).1

/-- The order of a jet of a letter on the defect, as an order in the bulk. -/
abbrev letterOrder (x : Label ι κ r) (q : Fin h → ℕ) : Fin (h+r) → ℕ := Fin.append q (asJet x).2

/-- A letter on the defect is the value of its jet in the bulk. -/
theorem confine_letter (x : Label ι κ r) (q : Fin h → ℕ) :
    confine G A (jet _ (letterField x) (letterOrder x q)) = jet _ x q := by
  have h1 (n : Fin r → ℕ) : (Fin.append q n ∘ Fin.natAdd h : Fin r → ℕ) = n := by
    funext a
    simp
  have h2 (n : Fin r → ℕ) : (Fin.append q n ∘ Fin.castAdd r : Fin h → ℕ) = q := by
    funext a
    simp
  rw [confine_jet]
  rcases x with ⟨i, n⟩ | c
  · change jet (theory G.odd A r).odd (.inl (i, Fin.append q n ∘ Fin.natAdd h))
      (Fin.append q n ∘ Fin.castAdd r) = _
    rw [h1, h2]
  · change (if Fin.append q 0 ∘ Fin.natAdd h = 0 then
      jet (theory G.odd A r).odd (.inr c) (Fin.append q 0 ∘ Fin.castAdd r) else 0) = _
    rw [h1, h2, ite_eq_left rfl]

theorem confine_defect (b : Fin n → Label ι κ r) (q : Fin n → Fin h → ℕ) :
    confine G A (product (allFields G A).odd (letterField ∘ b)
      fun j => letterOrder (b j) (q j)) = product _ b q := by
  rw [product, product, map_orderedProduct]
  exact congrArg orderedProduct (funext fun j => confine_letter G A (b j) (q j))

theorem letter_odd (x : Label ι κ r) :
    (allFields G A).odd (letterField x) = (theory G.odd A r).odd x := by
  rcases x with ⟨i, n⟩ | c <;> rfl

theorem letter_parity {i : ι} {x : Label ι κ r}
    (h0 : (allFields G A).pair (.inl i) (letterField x) ≠ 0) :
    (-1 : ℂ) ^ ((G.odd i).toNat + ((theory G.odd A r).odd x).toNat) =
      (-1) ^ (h+r+(t+s)-1) := by
  have h1 := (allFields G A).parity _ _ h0
  rw [letter_odd] at h1
  exact h1

theorem letter_symm (hG : G.fields.Compatible) (i : ι) (x : Label ι κ r) :
    (allFields G A).pair (letterField x) (.inl i) = (-1 : ℂ) ^ (h+r+(t+s) +
      (G.odd i).toNat * ((theory G.odd A r).odd x).toNat) *
        (allFields G A).pair (.inl i) (letterField x) := by
  rcases x with ⟨j, n⟩ | c
  · have h1 : G.pair j i = (-1 : ℂ) ^ (h+r+(t+s)) * exchange G.odd i j * G.pair i j := hG i j
    rw [exchange_eq, ← pow_add] at h1
    exact h1
  · exact (mul_zero _).symm

end Confine

section Charge

variable (a : Fin (m+1) → ι) (p : Fin (m+1) → Fin (h+r) → ℕ) (b : Fin (n+1) → Label ι κ r)
  (q : Fin (n+1) → Fin h → ℕ)

/-- The word of the bulk without the letter `i`, with derivatives of order `P`, on the defect. -/
def bulkRest (i : Fin (m+1)) (P : Fin (h+r) → ℕ) : Alg (theory G.odd A r).odd h :=
  restrictOp G A (iterD G.odd P (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)))

/-- The word on the defect without the letter `j`. -/
def defectRest (j : Fin (n+1)) : Alg (theory G.odd A r).odd h :=
  product (theory G.odd A r).odd (b ∘ j.succAbove) (q ∘ j.succAbove)

variable [Fintype ι]

/-- The variation of a field generated by a word. -/
theorem fieldVariation_word (e : ι) : G.fieldVariation (product G.odd a p) e =
    ∑ i, (G.pair (a i) e * (-1 : ℂ) ^ ((G.odd (a i)).toNat * oddBefore (G.odd ∘ a) i +
      ∑ c, p i c)) • iterD G.odd (p i) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) := by
  unfold fieldVariation
  simp only [euler_word, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (a i) (fun e' _ he => by
    rw [ite_eq_right fun h => he h.symm, smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left rfl, smul_smul]

/-- The value of the charge of a word on a jet of a letter of the defect. -/
theorem characteristic_word (x : Label ι κ r) (Q : Fin h → ℕ) :
    iterD _ Q (bulkCharacteristic G A (product G.odd a p) x) =
      ∑ i, ((allFields G A).pair (.inl (a i)) (letterField x) *
        (-1 : ℂ) ^ ((G.odd (a i)).toNat * oddBefore (G.odd ∘ a) i + ∑ c, p i c)) •
          bulkRest G A a p i (p i + letterOrder x Q) := by
  rcases x with ⟨e, n⟩ | c
  · refine (restrictOp_iterD G A Q n _).symm.trans ?_
    rw [fieldVariation_word, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, iterD_add, add_comm (Fin.append Q n)]
    rfl
  · refine (map_zero _).trans (Finset.sum_eq_zero fun i _ => ?_).symm
    change ((0 : ℂ) * _) • _ = _
    rw [zero_mul, zero_smul]

variable (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) (product G.odd a p))

/-- **The charge of a word of the bulk on a word of the defect.** -/
theorem bulkCharge_word : bulkCharge G A hc hF (product _ b q) = ∑ i, ∑ j,
    ((-1 : ℂ) ^ ((G.odd (a i)).toNat * oddBefore (G.odd ∘ a) i) *
      (-1) ^ (((theory G.odd A r).odd (b j)).toNat * oddBefore ((theory G.odd A r).odd ∘ b) j) *
      (allFields G A).pair (.inl (a i)) (letterField (b j)) * (-1) ^ (∑ c, p i c)) •
    (bulkRest G A a p i (p i + letterOrder (b j) (q j)) * defectRest G A b q j) := by
  rw [bulkCharge, evolution, derivation_front, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [characteristic_word, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, smul_smul, pow_add]
  refine congrArg₂ (· • ·) ?_ rfl
  ring

variable {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (h+r+(t+s)))
  (hb : (-1 : ℂ) ^ oddTotal ((theory G.odd A r).odd ∘ b) = (-1) ^ (h+t))

include ha in
/-- The matchings with one pair, if the word of the bulk comes first. -/
theorem side_first (h0 : (0 : Fin 2) ∉ D) :
    (-1 : ℂ) ^ (h+t) • ∑ π : Matching (side (m+1) (n+1)) with π.val.card = 1,
      pairTerm G A D hd hu hc (masterOrientation h t r s) (side (m+1) (n+1))
        (Fin.append (Sum.inl ∘ a) (letterField ∘ b))
        (Fin.append (fun i => orders (p i)) fun j => orders (letterOrder (b j) (q j))) π =
    (-1 : ℂ) ^ (h+r+(t+s)) • (theory G.odd A r).localClass
      (bulkCharge G A hc hF (product _ b q)) := by
  have h1 : (allFields G A).odd ∘ letterField ∘ b = (theory G.odd A r).odd ∘ b :=
    funext fun j => letter_odd G A (b j)
  rw [sum_side, bulkCharge_word, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairTerm_onePair G A hd hu hc h0 (side_mono (m+1) (n+1)) (side_left i) (side_right j) _ _
    (survivors_mono i j) (mem_survivors i j), wickFactor_side, realize_first (allFields G A)
      (Sum.inl ∘ a) p (letterField ∘ b) (fun j => letterOrder (b j) (q j)) i j, h1,
    map_smul, map_smul, map_smul, smul_smul, smul_smul, map_mul]
  by_cases h2 : (allFields G A).pair (.inl (a i)) (letterField (b j)) = 0
  · simp only [Function.comp_apply, h2, mul_zero, zero_mul, zero_smul]
  · refine congrArg₂ (fun (z : ℂ) x => z • (theory G.odd A r).localClass x) ?_
      (congrArg₂ (· * ·) (confine_word G A _ (a ∘ i.succAbove) (p ∘ i.succAbove))
        (confine_defect G A (b ∘ j.succAbove) (q ∘ j.succAbove)))
    change singleSign h t r s 0 * (pairSign (G.odd ∘ a) _ i j * _) * _ = _
    rw [pairSign_even ((theory G.odd A r).odd ∘ b) i j (by omega : 0 < h+r+(t+s)) ha
      (letter_parity G A h2), singleSign, ite_eq_left rfl]
    simp only [Function.comp_apply]
    ring

include ha hb in
/-- The matchings with one pair, if the word on the defect comes first. -/
theorem side_second (hG : G.fields.Compatible) (h0 : (1 : Fin 2) ∉ D) :
    (-1 : ℂ) ^ (h+t) • ∑ π : Matching (side (n+1) (m+1)) with π.val.card = 1,
      pairTerm G A D hd hu hc (masterOrientation h t r s) (side (n+1) (m+1))
        (Fin.append (letterField ∘ b) (Sum.inl ∘ a))
        (Fin.append (fun j => orders (letterOrder (b j) (q j))) fun i => orders (p i)) π =
    (-1 : ℂ) ^ (h+r+(t+s)) • (theory G.odd A r).localClass
      (bulkCharge G A hc hF (product _ b q)) := by
  have h1 : (allFields G A).odd ∘ letterField ∘ b = (theory G.odd A r).odd ∘ b :=
    funext fun j => letter_odd G A (b j)
  rw [sum_side, Finset.sum_comm, bulkCharge_word, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : Homogeneous (theory G.odd A r).odd
      (oddTotal (((theory G.odd A r).odd ∘ b) ∘ j.succAbove)) (defectRest G A b q j) :=
    homogeneous_word _ _ _
  have h4 : Homogeneous (theory G.odd A r).odd (oddTotal ((G.odd ∘ a) ∘ i.succAbove))
      (bulkRest G A a p i (p i + letterOrder (b j) (q j))) :=
    restrictOp_homogeneous G A ((homogeneous_word _ _ _).iterD _)
  have h5 : confine G A (product (allFields G A).odd ((letterField ∘ b) ∘ j.succAbove)
      ((fun j => letterOrder (b j) (q j)) ∘ j.succAbove)) *
      confine G A (iterD _ (letterOrder (b j) (q j) + p i)
        (product (allFields G A).odd ((Sum.inl ∘ a) ∘ i.succAbove) (p ∘ i.succAbove))) =
      defectRest G A b q j * bulkRest G A a p i (p i + letterOrder (b j) (q j)) := by
    rw [add_comm (letterOrder (b j) (q j))]
    exact congrArg₂ (· * ·) (confine_defect G A (b ∘ j.succAbove) (q ∘ j.succAbove))
      (confine_word G A _ (a ∘ i.succAbove) (p ∘ i.succAbove))
  rw [pairTerm_onePair G A hd hu hc h0 (side_mono (n+1) (m+1)) (side_left j) (side_right i) _ _
    (survivors_mono j i) (mem_survivors j i), wickFactor_side, realize_second (allFields G A)
      (letterField ∘ b) (fun j => letterOrder (b j) (q j)) (Sum.inl ∘ a) p j i, h1,
    map_smul, map_smul, map_smul, smul_smul, smul_smul, map_mul, h5, homogeneous_commute h3 h4,
    map_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  change singleSign h t r s 1 * (pairSign _ (G.odd ∘ a) j i * (allFields G A).pair
    (letterField (b j)) (.inl (a i))) * _ * _ = _
  rw [letter_symm G A hG]
  by_cases h2 : (allFields G A).pair (.inl (a i)) (letterField (b j)) = 0
  · simp only [h2, mul_zero, zero_mul]
  · have h6 := even_of_sign ha
    have h7 := even_of_sign hb
    rw [oddTotal_succAbove _ i] at h6
    rw [oddTotal_succAbove _ j] at h7
    have h8 := second_sign (x := oddBefore (G.odd ∘ a) i)
      (y := oddBefore ((theory G.odd A r).odd ∘ b) j) (by omega)
      (even_of_sign (letter_parity G A h2)) h6 h7
    rw [singleSign, ite_eq_right one_ne_zero, pairSign]
    simp only [Function.comp_apply] at h8 ⊢
    linear_combination ((allFields G A).pair (.inl (a i)) (letterField (b j)) *
      (-1) ^ (∑ c, p i c)) * h8

end Charge

section Words

variable {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)

/-- The sum over the matchings with one pair of two words, without the coefficients of the
couplings. -/
def pairSum (X : Fin 2 → JetWord (ι ⊕ κ) (h+r)) : Local G.odd A r :=
  ∑ p : Matching (JetWord.owner X) with p.val.card = 1,
    pairTerm G A D hd hu hc (masterOrientation h t r s) (JetWord.owner X) (JetWord.labels X)
      (JetWord.jets X) p

variable [Fintype ι] (hm : 0 < m) (a : Fin m → ι) (p : Fin m → Fin (h+r) → ℕ) (hn : 0 < n)
  (b : Fin n → Label ι κ r) (q : Fin n → Fin h → ℕ)
  (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (h+r+(t+s)))
  (hb : (-1 : ℂ) ^ oddTotal ((theory G.odd A r).odd ∘ b) = (-1) ^ (h+t))
  (hF : Homogeneous G.odd (h+r+(t+s)) (product G.odd a p))

omit [Fintype ι] in
theorem defectWord_jet : (defectWord ⟨n, hn, b, fun j => orders (q j)⟩ :
    JetWord (ι ⊕ κ) (h+r)).jet = fun j => orders (letterOrder (b j) (q j)) :=
  funext fun _ => (orders_append _ _).symm

include ha in
/-- **One contraction, with the bulk vertex first.** -/
theorem pairSum_first (h0 : (0 : Fin 2) ∉ D) :
    (-1 : ℂ) ^ (h+t) • pairSum G A hd hu hc ![bulkWord κ ⟨m, hm, a, fun i => orders (p i)⟩,
      defectWord ⟨n, hn, b, fun j => orders (q j)⟩] =
    (-1 : ℂ) ^ (h+r+(t+s)) •
      (theory G.odd A r).localClass (bulkCharge G A hc hF (product _ b q)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pairSum, JetWord.two_words fun {_} w y u => ∑ π : Matching w with π.val.card = 1,
    pairTerm G A D hd hu hc (masterOrientation h t r s) w y u π, defectWord_jet]
  exact side_first G A a p b q hc hF hd hu ha h0

include ha hb in
/-- **One contraction, with the defect vertex first.** -/
theorem pairSum_second (hG : G.fields.Compatible) (h0 : (1 : Fin 2) ∉ D) :
    (-1 : ℂ) ^ (h+t) • pairSum G A hd hu hc ![defectWord ⟨n, hn, b, fun j => orders (q j)⟩,
      bulkWord κ ⟨m, hm, a, fun i => orders (p i)⟩] =
    (-1 : ℂ) ^ (h+r+(t+s)) •
      (theory G.odd A r).localClass (bulkCharge G A hc hF (product _ b q)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pairSum, JetWord.two_words fun {_} w y u => ∑ π : Matching w with π.val.card = 1,
    pairTerm G A D hd hu hc (masterOrientation h t r s) w y u π, defectWord_jet]
  exact side_second G A a p b q hc hF hd hu ha hb hG h0

end Words

end HTProof.Pairing.Defect.Intrinsic
end
