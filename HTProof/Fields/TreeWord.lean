module

public import HTProof.Fields.TwoWords
public import HTProof.Fields.TreeLevel
public import HTProof.Fields.OperatorDerivations

/-!
# The bracket with one contraction on two words

Layer F of `SPEC.md`, statement F2. For words of jets `x_0 ⋯ x_m` and `y_0 ⋯ y_n` the matchings
with one pair give

  `(-1)^(H+T) ∑ ± ⟨x_i, y_j⟩ (-∂)^{p_i} ∂^{q_j}(x_0 ⋯ x̂_i ⋯ x_m) · y_0 ⋯ ŷ_j ⋯ y_n`

modulo total derivatives and constants, where `p_i` and `q_j` are the derivatives on the paired
letters. For two words of one letter each this is a constant, and the value is zero. The sign moves
`x_i` to the front, then `y_j`. This is the classical bracket of the two local functionals.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul
open scoped Classical

variable {H T k l m n : ℕ}

/-- The derivatives of the given orders, as a monomial. -/
def orders (p : Fin H → ℕ) : MvPolynomial (Fin H) ℂ := ∏ c, X c ^ p c

theorem orders_zero : orders (0 : Fin H → ℕ) = 1 := by simp [orders]

theorem orders_step (p : Fin H → ℕ) (c : Fin H) :
    orders (p + Pi.single c 1) = orders p * X c := by
  simp only [orders, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single c (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
    (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same, pow_one]

namespace Operator

variable {ι : Type}

/-- The product of the jets of a word. -/
def product (odd : ι → Bool) (a : Fin n → ι) (p : Fin n → Fin H → ℕ) : Alg odd H :=
  orderedProduct fun i => jet odd (a i) (p i)

/-- A word of jets as an input of the brackets. -/
def jetWord (a : Fin (n + 1) → ι) (p : Fin (n + 1) → Fin H → ℕ) : JetWord ι H :=
  ⟨n + 1, Nat.succ_pos n, a, fun i => orders (p i)⟩

namespace PairingData

variable (G : PairingData ι H T)

theorem realize_product (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    (G.fields.letters a).realize (tensorJets fun i => orders (p i)) = product G.odd a p := by
  let P : Fin n × Fin H →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => p x.1 x.2
  have h : (tensorJets fun i => orders (p i) : Jets (Fin n) H) = monomial P 1 :=
    tensor_separate P
  rw [h, Letters.realize_monomial, one_smul]
  rfl

theorem realize_orders (a : Fin n → ι) (q : Fin H → ℕ) (Q : Jets (Fin n) H) :
    (G.fields.letters a).realize (aeval (fun c => total c) (orders q) * Q) =
      iterD G.odd q ((G.fields.letters a).realize Q) := by
  induction q using orders_induction with
  | zero => rw [orders_zero, map_one, one_mul, iterD_zero]
  | step q c ih =>
    rw [orders_step, map_mul (aeval _), aeval_X, mul_comm (aeval _ _), mul_assoc,
      Letters.realize_total, ih, iterD_step]

theorem realize_neg_orders (a : Fin n → ι) (q : Fin H → ℕ) (Q : Jets (Fin n) H) :
    (G.fields.letters a).realize (aeval (fun c => -total c) (orders q) * Q) =
      (-1 : ℂ) ^ (∑ c, q c) • iterD G.odd q ((G.fields.letters a).realize Q) := by
  have h : aeval (fun c => -total c) (orders q) =
      (-1 : ℂ) ^ (∑ c, q c) • aeval (fun c => (total c : Jets (Fin n) H)) (orders q) := by
    simp only [orders, map_prod, map_pow, aeval_X]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_smul]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← neg_one_smul ℂ, smul_pow]
  rw [h, smul_mul_assoc, map_smul, G.realize_orders]

/-- The operators left by the pair `i, j`. -/
theorem realize_pair (a : Fin (m + 1) → ι) (p : Fin (m + 1) → Fin H → ℕ)
    (b : Fin (n + 1) → ι) (q : Fin (n + 1) → Fin H → ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).realize
        (pairPolynomial (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i) (Fin.natAdd (m + 1) j)
          (Fin.append (fun i => orders (p i)) fun j => orders (q j)) (survivors i j)) =
      (-1 : ℂ) ^ (∑ c, p i c) •
        (iterD G.odd (p i + q j) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) *
          product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove)) := by
  let u : Fin ((m + 1) + (n + 1)) → MvPolynomial (Fin H) ℂ :=
    Fin.append (fun i => orders (p i)) fun j => orders (q j)
  have hm (c : Fin H) : momentum (side (m + 1) (n + 1) ∘ survivors i j) c =
      rename (Prod.map (Fin.castAdd n) id) (total c) := by
    rw [momentum, Fin.sum_univ_add, total, map_sum]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
      (Finset.sum_eq_zero fun r _ => ?_)).trans (add_zero _)
    · simp [survivors, side_left, rename_X]
    · simp [survivors, side_right]
  have hv (ε : ℂ) (v : MvPolynomial (Fin H) ℂ) :
      aeval (fun c => ε • momentum (side (m + 1) (n + 1) ∘ survivors i j) c) v =
        rename (Prod.map (Fin.castAdd n) id) (aeval (fun c => ε • total c) v) := by
    simp only [hm, ← map_smul]
    have h := DFunLike.congr_fun (comp_aeval (R := ℂ) (fun c => ε • (total c : Jets (Fin m) H))
      (rename (Prod.map (Fin.castAdd n) id))) v
    exact h.symm
  have hp : pairPolynomial (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i)
      (Fin.natAdd (m + 1) j) u (survivors i j) =
      rename (Prod.map (Fin.castAdd n) id) (aeval (fun c => -total c) (orders (p i)) *
          (aeval (fun c => total c) (orders (q j)) * tensorJets fun r => orders (p (i.succAbove r)))) *
        rename (Prod.map (Fin.natAdd m) id) (tensorJets fun r => orders (q (j.succAbove r))) := by
    have h₁ := hv (-1) (orders (p i))
    have h₂ := hv 1 (orders (q j))
    simp only [neg_one_smul, one_smul] at h₁ h₂
    rw [pairPolynomial, Fin.prod_univ_add]
    simp only [u, Fin.append_left, Fin.append_right, survivors, Function.comp_apply]
    change aeval (fun c => -momentum (side (m + 1) (n + 1) ∘ survivors i j) c) (orders (p i)) *
      aeval (fun c => momentum (side (m + 1) (n + 1) ∘ survivors i j) c) (orders (q j)) * _ = _
    rw [h₁, h₂]
    simp only [tensorJets, map_mul, map_prod, rename_rename, mul_assoc]
    rfl
  rw [hp, Letters.realize_append]
  have hf : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).first =
      G.fields.letters (a ∘ i.succAbove) := by
    simp [Letters.first, Fields.letters, survivors]
  have hs : (G.fields.letters ((Fin.append a b : Fin _ → ι) ∘ survivors i j)).second =
      G.fields.letters (b ∘ j.succAbove) := by
    simp [Letters.second, Fields.letters, survivors]
  rw [hf, hs, G.realize_neg_orders, G.realize_orders, iterD_add, smul_mul_assoc]
  exact congrArg _ (congrArg₂ (· * ·)
    (congrArg _ (G.realize_product (a ∘ i.succAbove) (p ∘ i.succAbove)))
    (G.realize_product (b ∘ j.succAbove) (q ∘ j.succAbove)))

theorem coeff_append (a : Fin (m + 1) → ι) (b : Fin (n + 1) → ι) (i : Fin (m + 1))
    (j : Fin (n + 1)) :
    G.fields.coeff (Fin.append a b) (toLex (Fin.castAdd (n + 1) i, Fin.natAdd (m + 1) j)) =
      G.pair (a i) (b j) := by
  have hne : Fin.castAdd (n + 1) i ≠ Fin.natAdd (m + 1) j := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  change (if Fin.castAdd (n + 1) i = Fin.natAdd (m + 1) j then (0 : ℂ) else
    G.pair ((Fin.append a b : Fin _ → ι) (Fin.castAdd (n + 1) i))
      ((Fin.append a b : Fin _ → ι) (Fin.natAdd (m + 1) j))) = _
  rw [ite_eq_right hne, Fin.append_left, Fin.append_right]

/-- **The bracket with one contraction.** -/
theorem single_words (hd : 0 < H + T) (a : Fin (m + 1) → ι) (p : Fin (m + 1) → Fin H → ℕ)
    (b : Fin (n + 1) → ι) (q : Fin (n + 1) → Fin H → ℕ) :
    G.single ![jetWord a p, jetWord b q] = (-1 : ℂ) ^ (H + T) • ∑ i, ∑ j,
      (pairSign (G.odd ∘ a) (G.odd ∘ b) i j * G.pair (a i) (b j) * (-1 : ℂ) ^ (∑ c, p i c)) •
        G.localClass (iterD G.odd (p i + q j) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) *
          product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove)) := by
  let w := side (m + 1) (n + 1)
  let hw : Monotone w := side_mono (m + 1) (n + 1)
  let A : Fin ((m + 1) + (n + 1)) → ι := Fin.append a b
  let u : Fin ((m + 1) + (n + 1)) → MvPolynomial (Fin H) ℂ :=
    Fin.append (fun i => orders (p i)) fun j => orders (q j)
  have hr (v : Fin 2) : JetWord.Reads w A u v ((![jetWord a p, jetWord b q] : Fin 2 → JetWord ι H) v) := by
    fin_cases v
    · refine ⟨Fin.castAdd (n + 1), fun _ _ h => h, side_left, fun _ => Fin.append_left _ _ _,
        fun _ => Fin.append_left _ _ _, fun r hr => ?_⟩
      induction r using Fin.addCases with
      | left r => exact ⟨r, rfl⟩
      | right r => exact absurd ((side_right r).symm.trans hr) (by decide)
    · refine ⟨Fin.natAdd (m + 1), fun _ _ h => Nat.add_lt_add_left h _, side_right,
        fun _ => Fin.append_right _ _ _, fun _ => Fin.append_right _ _ _, fun r hr => ?_⟩
      induction r using Fin.addCases with
      | left r => exact absurd ((side_left r).symm.trans hr) (by decide)
      | right r => exact ⟨r, rfl⟩
  have h := JetWord.reads_unique w A u ![jetWord a p, jetWord b q] hw hr
    (fun {_} w A u _ => ∑ r : Matching w with r.val.card = 1,
      G.realizeClass (A ∘ freeLabel r) (G.output A 1 r (tensorJets u)))
  rw [single, ← h, sum_onePair hw, Finset.smul_sum]
  let f : Fin (m + 1) → {s // w s = 0} := fun i => ⟨Fin.castAdd (n + 1) i, side_left i⟩
  let g : Fin (n + 1) → {t // w t = 1} := fun j => ⟨Fin.natAdd (m + 1) j, side_right j⟩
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
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hg.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G.output_onePair hd hw (side_left i) (side_right j) A u (survivors_mono i j)
    (mem_survivors i j), G.realize_pair a p b q i j, map_smul, smul_smul, smul_smul]
  congr 1
  have hD : diagonal (H + T) 2 = (-1 : ℂ) ^ (H + T) := by
    rw [diagonal, show 2 - 1 = 1 from rfl, mul_one]
    rcases Nat.even_or_odd (H + T) with h | h
    · rw [h.neg_one_pow, (h.mul_right _).neg_one_pow]
    · rw [h.neg_one_pow, (h.mul h).neg_one_pow]
  have hs : oddPlaces G.odd A = Finset.univ.filter fun r =>
      (Fin.append (G.odd ∘ a) (G.odd ∘ b) : Fin _ → Bool) r = true := by
    ext r
    simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    induction r using Fin.addCases <;> simp [A]
  rw [hD, wickFactor, hs, signs_side]
  change _ * (_ * ∏ e ∈ {toLex (Fin.castAdd (n + 1) i, Fin.natAdd (m + 1) j)}, _) * _ = _
  rw [Finset.prod_singleton, G.coeff_append, mul_assoc]

end PairingData

end Operator

end HTProof.Pairing
end
