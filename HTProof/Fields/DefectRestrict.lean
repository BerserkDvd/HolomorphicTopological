module

public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.ClassicalBracket

/-!
# The charge of a bulk density on the operators of a linear defect

Layer F, for statement D9 of `SPEC.md`, section 7. The bulk is `ℂ^(h+r) × ℝ^(t+s)` and the defect is
`ℂ^h × ℝ^t`. The letters on the defect are its own fields `ψ` and the restrictions `(φ^i, n)` of the
normal holomorphic derivatives `∂^n φ^i` of the bulk fields.

The restriction of local operators of the bulk to the defect (`restrictOp`) is an algebra map which
commutes with the derivatives along the defect (`restrictOp_iterD`). A density `F` in the bulk
generates the variation

  `δφ^i = ∑_j ⟨φ^j, φ^i⟩ E_j F`   (`fieldVariation`)

of the bulk fields, where `E_j` is the variational derivative. The **charge** of `F` on the
operators of the defect, `{F, ·}`, is the odd derivation which commutes with the derivatives along
the defect and has the values

  `{F, (φ^i, n)} = (∂^n δφ^i) restricted to the defect`,   `{F, ψ} = 0`

(`bulkCharge`, `bulkCharge_jet`, `bulkCharge_field`). Here `F` has the parity of the dimension of
the bulk, and the bulk has a direction normal to the defect. The charge is linear in `F`
(`bulkCharge_value`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator Operator.PairingData

variable {ι κ : Type} {h t r s k : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

section Restrict

/-- **Restriction of a local operator of the bulk to the defect.** The jet of order `p` of `φ^i`
becomes the jet, of the tangential part of the order, of the letter of `φ^i` with the normal part of
the order. -/
def restrictOp : Alg G.odd (h+r) →ₐ[ℂ] Alg (theory G.odd A r).odd h :=
  Operator.lift G.odd
    (fun i p => jet (theory G.odd A r).odd (.inl (i, p ∘ Fin.natAdd h)) (p ∘ Fin.castAdd r))
    fun i j _ _ => commute (theory G.odd A r).odd (.inl (i, _)) (.inl (j, _)) _ _

theorem restrictOp_jet (i : ι) (p : Fin (h+r) → ℕ) : restrictOp G A (jet G.odd i p) =
    jet (theory G.odd A r).odd (.inl (i, p ∘ Fin.natAdd h)) (p ∘ Fin.castAdd r) :=
  lift_jet _ _ _ _ _

theorem append_add (q q' : Fin h → ℕ) (n n' : Fin r → ℕ) :
    Fin.append (q + q') (n + n') = Fin.append q n + Fin.append q' n' := by
  funext i
  induction i using Fin.addCases <;> simp

theorem single_castAdd (c : Fin h) : (Pi.single (Fin.castAdd r c) 1 : Fin (h+r) → ℕ) =
    Fin.append (Pi.single c 1) 0 := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [Pi.single_apply]
  | right i =>
    have hn : Fin.natAdd h i ≠ Fin.castAdd r c := fun he => by
      have := congrArg Fin.val he
      rw [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Fin.append_right, Pi.single_eq_of_ne hn]
    rfl

/-- One derivative in the direction `z` normal to the defect. -/
theorem single_natAdd (z : Fin r) : (Pi.single (Fin.natAdd h z) 1 : Fin (h+r) → ℕ) =
    Fin.append 0 (Pi.single z 1) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hn : Fin.castAdd r i ≠ Fin.natAdd h z := fun he => by
      have := congrArg Fin.val he
      rw [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Fin.append_left, Pi.single_eq_of_ne hn]
    rfl
  | right i => simp [Pi.single_apply]

/-- The derivative `∂_z` in a normal direction, as an iterated derivative. So a source `∂_z f` gives
the restriction of `∂_z O`. -/
theorem iterD_normal (z : Fin r) (x : Alg G.odd (h+r)) :
    iterD G.odd (Fin.append 0 (Pi.single z 1)) x =
      (derivatives G.odd (h+r)).D (Fin.natAdd h z) x := by
  rw [← single_natAdd, iterD_single]

/-- The restriction of a normal derivative of a field is a letter on the defect. -/
theorem restrictOp_normal (i : ι) (n : Fin r → ℕ) : restrictOp G A (jet G.odd i (Fin.append 0 n)) =
    jet (theory G.odd A r).odd (.inl (i, n)) 0 := by
  rw [restrictOp_jet]
  exact congrArg₂ (fun a b => jet (theory G.odd A r).odd (.inl (i, a)) b)
    (funext fun a => by simp) (funext fun a => by simp)

/-- The restriction commutes with the derivatives along the defect. -/
theorem restrictOp_derivative (c : Fin h) (x : Alg G.odd (h+r)) :
    restrictOp G A ((derivatives G.odd (h+r)).D (Fin.castAdd r c) x) =
      (derivatives (theory G.odd A r).odd h).D c (restrictOp G A x) := by
  induction x using Operator.induction G.odd with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [Operator.step, restrictOp_jet, restrictOp_jet, Operator.step, single_castAdd]
    congr 1
    · congr 2
      funext a
      simp
    · funext a
      simp
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem restrictOp_iterD (q : Fin h → ℕ) (n : Fin r → ℕ) (x : Alg G.odd (h+r)) :
    restrictOp G A (iterD G.odd (Fin.append q n) x) =
      iterD _ q (restrictOp G A (iterD G.odd (Fin.append 0 n) x)) := by
  induction q using orders_induction with
  | zero => rw [iterD_zero]
  | step q c ih =>
    have h1 : Fin.append (q + Pi.single c 1) n =
        Fin.append q n + Pi.single (Fin.castAdd r c) 1 := by
      rw [single_castAdd, ← append_add, add_zero]
    rw [h1, iterD_step, restrictOp_derivative, ih, iterD_step]

theorem reflect_restrictOp (x : Alg G.odd (h+r)) :
    reflectFields (theory G.odd A r).odd h (restrictOp G A x) =
      restrictOp G A (reflectFields G.odd (h+r) x) := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [restrictOp_jet, reflect_jet, reflect_jet, map_smul, restrictOp_jet]
    rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem restrictOp_homogeneous {x : Alg G.odd (h+r)} (hx : Homogeneous G.odd k x) :
    Homogeneous (theory G.odd A r).odd k (restrictOp G A x) := by
  rw [Homogeneous, reflect_restrictOp, hx, map_smul]

end Restrict

variable [Fintype ι] {F : Alg G.odd (h+r)}

/-- The variation of the field `φ^i` generated by the density `F`: `∑_j ⟨φ^j, φ^i⟩ E_j F`. -/
def fieldVariation (F : Alg G.odd (h+r)) (i : ι) : Alg G.odd (h+r) :=
  ∑ j, G.pair j i • Operator.euler G.odd j F

theorem fieldVariation_parity (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F) (i : ι) :
    Homogeneous G.odd ((G.odd i).toNat + 1) (fieldVariation G F i) := by
  refine Homogeneous.sum _ fun j _ => ?_
  by_cases h0 : G.pair j i = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine ((hF.euler j).congr ?_).smul _
    have hp := G.parity j i h0
    obtain ⟨d, hd⟩ : ∃ d, h+r+(t+s) = d+1 := ⟨h+r+(t+s)-1, by omega⟩
    rw [hd, Nat.add_sub_cancel] at hp
    rw [hd, pow_add, pow_succ, ← hp]
    cases G.odd j <;> cases G.odd i <;> norm_num

/-- The values of the charge on the letters of the defect: the restriction of the normal derivatives
of the variation for a letter of a bulk field, zero for a field of the defect. -/
def bulkCharacteristic (F : Alg G.odd (h+r)) : Label ι κ r → Alg (theory G.odd A r).odd h :=
  Sum.elim (fun b => restrictOp G A (iterD G.odd (Fin.append 0 b.2) (fieldVariation G F b.1)))
    fun _ => 0

theorem bulkCharacteristic_parity (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (i : Label ι κ r) : Homogeneous (theory G.odd A r).odd
      (((theory G.odd A r).odd i).toNat + 1) (bulkCharacteristic G A F i) := by
  rcases i with b | c
  · exact restrictOp_homogeneous G A ((fieldVariation_parity G hc hF b.1).iterD _)
  · exact Homogeneous.zero

/-- **The charge of the bulk density on the operators of the defect**: the odd derivation
`{F, ·}`. -/
def bulkCharge (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F) :
    Alg (theory G.odd A r).odd h →ₗ[ℂ] Alg (theory G.odd A r).odd h :=
  (theory G.odd A r).evolution (bulkCharacteristic G A F) (bulkCharacteristic_parity G A hc hF)

section Charge

variable (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)

/-- The charge on a jet of a letter `(φ^i, n)`: the variation of `φ^i`, with the derivatives of the
jet along the defect and the derivatives `n` normal to it, restricted to the defect. -/
theorem bulkCharge_jet (b : Jet ι r) (q : Fin h → ℕ) :
    bulkCharge G A hc hF (jet _ (.inl b) q) =
      restrictOp G A (iterD G.odd (Fin.append q b.2) (fieldVariation G F b.1)) :=
  (evolution_jet _ _ _ _ _).trans (restrictOp_iterD G A q b.2 _).symm

/-- The charge annihilates the fields of the defect. -/
theorem bulkCharge_field (c : κ) (q : Fin h → ℕ) :
    bulkCharge G A hc hF (jet _ (.inr c) q) = 0 :=
  (evolution_jet _ _ _ _ _).trans (map_zero _)

theorem bulkCharge_mul (x y : Alg (theory G.odd A r).odd h) : bulkCharge G A hc hF (x * y) =
    bulkCharge G A hc hF x * y + twist _ 1 x * bulkCharge G A hc hF y := evolution_mul _ _ _ _ _

theorem bulkCharge_scalar (z : ℂ) : bulkCharge G A hc hF (algebraMap ℂ _ z) = 0 :=
  evolution_scalar _ _ _ _

/-- An evolutionary vector field on the operators of the defect, whose values on the restrictions of
the bulk fields are those of the charge of `F`, maps the restriction of a bulk operator to the
restriction of its variation. -/
theorem evolution_restrict (V : Label ι κ r → Alg (theory G.odd A r).odd h)
    (hV : ∀ i, Homogeneous (theory G.odd A r).odd (((theory G.odd A r).odd i).toNat + 1) (V i))
    (h1 : ∀ b, V (.inl b) = bulkCharacteristic G A F (.inl b)) (x : Alg G.odd (h+r)) :
    (theory G.odd A r).evolution V hV (restrictOp G A x) =
      restrictOp G A (G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) x) := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, evolution_scalar, evolution_scalar, map_zero]
  | j i p =>
    rw [restrictOp_jet, evolution_jet, evolution_jet, h1]
    exact (restrictOp_iterD G A _ _ _).symm.trans (congrArg (fun q => restrictOp G A (iterD _ q _))
      Fin.append_castAdd_natAdd)
  | mul x y hx hy =>
    rw [evolution_mul, map_mul, evolution_mul, map_add, map_mul, map_mul, hx, hy,
      twist_odd _ odd_one, twist_odd _ odd_one, reflect_restrictOp]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The charge of the restriction of a bulk operator is the restriction of its variation. -/
theorem bulkCharge_restrict (x : Alg G.odd (h+r)) : bulkCharge G A hc hF (restrictOp G A x) =
    restrictOp G A (G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) x) :=
  evolution_restrict G A hc hF _ _ (fun _ => rfl) x

/-- The charge commutes with the derivatives along the defect. -/
theorem bulkCharge_iterD (q : Fin h → ℕ) (x : Alg (theory G.odd A r).odd h) :
    bulkCharge G A hc hF (iterD _ q x) = iterD _ q (bulkCharge G A hc hF x) :=
  evolution_iterD _ _ _ _ _

end Charge

section Linear

variable (hc : 0 < r+s)

/-- An evolutionary vector field is linear in its characteristics. -/
theorem evolution_combine {ν α : Type} {H T : ℕ} [Fintype α] (F : PairingData ν H T) {j : ℕ}
    (c : α → ℂ) (V : α → ν → Alg F.odd H)
    (hV : ∀ a i, Homogeneous F.odd ((F.odd i).toNat + j) (V a i)) (W : ν → Alg F.odd H)
    (hW : ∀ i, Homogeneous F.odd ((F.odd i).toNat + j) (W i)) (he : ∀ i, W i = ∑ a, c a • V a i)
    (x : Alg F.odd H) : F.evolution W hW x = ∑ a, c a • F.evolution (V a) (hV a) x := by
  induction x using Operator.induction F.odd with
  | c z => simp only [evolution_scalar, smul_zero, Finset.sum_const_zero]
  | j i p => simp only [evolution_jet, he, map_sum, map_smul]
  | mul x y hx hy =>
    simp only [evolution_mul, hx, hy, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]

theorem word_homogeneous {ν : Type} {H k : ℕ} {o : ν → Bool} {C : (n : ℕ) → (Fin n → ν) → Prop}
    (w : Operator.Words o H k C) (i : w.index) :
    Homogeneous o k (product o (w.label i) (w.order i)) :=
  (homogeneous_word _ _ _).congr (w.parity i)

/-- The charge of a sum of words. -/
theorem bulkCharge_value {C : (n : ℕ) → (Fin n → ι) → Prop}
    (w : Operator.Words G.odd (h+r) (h+r+(t+s)) C)
    (hF : Homogeneous G.odd (h+r+(t+s)) w.value) (x : Alg (theory G.odd A r).odd h) :
    bulkCharge G A hc hF x = ∑ i : {i : w.index // 0 < w.len i},
      w.coeff i.val • bulkCharge G A hc (word_homogeneous w i.val) x := by
  have h1 (e : ι) : fieldVariation G w.value e = ∑ i : {i : w.index // 0 < w.len i},
      w.coeff i.val • fieldVariation G (product G.odd (w.label i.val) (w.order i.val)) e := by
    unfold fieldVariation
    simp only [G.euler_value w, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_comm (G.pair _ _)]
  refine evolution_combine _ _ (fun i : {i : w.index // 0 < w.len i} =>
    bulkCharacteristic G A (product G.odd (w.label i.val) (w.order i.val))) _ _ _ (fun b => ?_) x
  rcases b with b | c
  · change restrictOp G A (iterD G.odd _ (fieldVariation G w.value b.1)) = _
    rw [h1, map_sum, map_sum]
    simp only [map_smul]
    rfl
  · exact (Finset.sum_eq_zero fun i _ => smul_zero _).symm

/-- The charge on a sum of words. -/
theorem bulkCharge_words {F : Alg G.odd (h+r)} (hF : Homogeneous G.odd (h+r+(t+s)) F) {k : ℕ}
    {C : (n : ℕ) → (Fin n → Label ι κ r) → Prop}
    (v : Operator.Words (theory G.odd A r).odd h k C) :
    bulkCharge G A hc hF v.value = ∑ j : {j : v.index // 0 < v.len j},
      v.coeff j.val • bulkCharge G A hc hF (product _ (v.label j.val) (v.order j.val)) := by
  rw [(theory G.odd A r).sum_input v (fun j => v.coeff j •
    bulkCharge G A hc hF (product _ (v.label j) (v.order j))), Words.value, map_sum]
  · simp only [map_smul]
  · intro j hj
    have h0 {n : ℕ} (hn : n = 0) (a : Fin n → Label ι κ r) (p : Fin n → Fin h → ℕ) :
        bulkCharge G A hc hF (product _ a p) = 0 := by
      subst hn
      have h := bulkCharge_scalar G A hc hF 1
      rwa [map_one] at h
    rw [h0 hj, smul_zero]

end Linear

section Sums

variable {ι κ' β : Type} [Fintype ι] [Fintype β] {h t r s : ℕ} (G : PairingData ι (h+r) (t+s))
  (A : PairingData κ' h t)

/-- The variation of a field is linear in the density of the bulk. -/
theorem fieldVariation_sum (c : β → ℂ) (f : β → Alg G.odd (h+r)) (e : ι) :
    fieldVariation G (∑ i, c i • f i) e = ∑ i, c i • fieldVariation G (f i) e := by
  simp only [fieldVariation, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The charge is linear in the density of the bulk. -/
theorem bulkCharge_sum (hc : 0 < r+s) (c : β → ℂ) (f : β → Alg G.odd (h+r))
    (hf : ∀ i, Homogeneous G.odd (h+r+(t+s)) (f i))
    (hF : Homogeneous G.odd (h+r+(t+s)) (∑ i, c i • f i)) (x : Alg (theory G.odd A r).odd h) :
    bulkCharge G A hc hF x = ∑ i, c i • bulkCharge G A hc (hf i) x := by
  refine evolution_combine (theory G.odd A r) c (fun i => bulkCharacteristic G A (f i))
    (fun i => bulkCharacteristic_parity G A hc (hf i)) _ _ (fun b => ?_) x
  rcases b with b | b
  · change restrictOp G A (iterD G.odd _ (fieldVariation G _ b.1)) = _
    rw [fieldVariation_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; rfl
  · exact (Finset.sum_eq_zero fun i _ => smul_zero _).symm

end Sums

end HTProof.Pairing.Defect.Intrinsic
end
