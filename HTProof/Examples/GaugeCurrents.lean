module

public import HTProof.Examples.ChiralLoops
public import HTProof.Examples.GhostOperators
public import HTProof.Examples.MomentumWords

/-!
# Currents on a defect coupled to a gauge field of the bulk

Layer D, for statement D9 of `SPEC.md`. On a defect with fields `Y^j` and their momenta `b_j`
consider the density `(-1)^(r+s) ∑ N_a(i, j) b_i c^a Y^j + U` (`ChiralDefect.density`), where the
`c^a` are odd fields of the bulk, restricted to the defect, possibly with derivatives normal to it,
the matrices `N_a` preserve the parity, and `U` contains no momenta.

* A **gauge field** in the bulk, for a basis `b_a` of a Lie algebra `L`, consists of odd fields
  `c^a` with the variation `½ [c, c]` (`ChiralDefect.GaugeField`). Examples are the ghosts of
  `GhostOperators.lean` (`ChiralDefect.gaugeField_ghosts`).
* For a gauge field and `N_a = ρ(b_a)` the total charge of the operators `R^i = ∑ ρ(c)^i_j Y^j` is
  zero for all `i` if and only if `ρ` is a representation of `L`
  (`ChiralDefect.current_closed_iff`).
* For a holomorphic defect the terms with one loop are those of `ChiralLoops.lean`
  (`ChiralDefect.gaugeWords_loops`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct Defect.Intrinsic
open scoped Classical

namespace ChiralDefect

open DefectData (IsMomentum line_ends not_isMomentum paired_fields)
open GaugeTheory (bilin bilin_mem trilin derivation_bilin bilin_smul_left bilin_left bilin_right
  trilin_swap anticommute sum_coord)
open PairingData (loopPart loopPart_degree loopTotal pairs_le wordBracket_loop eta_one_loop)
open Abelian (Place kind site Joined loopSign loopSign_not)

section Density

variable {ι α κ : Type} {h t r s : ℕ} {G : PairingData ι (h + r) (t + s)} {o : κ → Bool}
  {g : α → Jet ι r} {B : Set ι}

theorem ghost_odd {a : α} (hg : G.odd (g a).1 = true) :
    Homogeneous (line G o).odd 1 (ghost G o g a) := by
  have h := homogeneous_jet (line G o).odd (.inl (g a) : Label ι (κ ⊕ κ) r) (0 : Fin h → ℕ)
  rwa [show (line G o).odd (.inl (g a)) = true from hg] at h

theorem matter_homogeneous (j : κ) : Homogeneous (line G o).odd (o j).toNat (matter G o j) :=
  homogeneous_jet _ _ _

variable [Fintype α] [Fintype κ]

variable (G o g) in
/-- The characteristics `R^i = ∑ N_a(i, j) c^a Y^j`. -/
def current (N : α → Matrix κ κ ℂ) (i : κ) : Alg (line G o).odd h :=
  bilin (fun a j => N a i j) (ghost G o g) (matter G o)

variable (G o g) in
/-- **The density on the defect**, `(-1)^(r+s) ∑ N_a(i, j) b_i c^a Y^j + U`. -/
def density (N : α → Matrix κ κ ℂ) (U : Alg (line G o).odd h) : Alg (line G o).odd h :=
  (-1 : ℂ) ^ (r + s) • ∑ i, momentum G o i * ∑ a, ∑ j, N a i j • (ghost G o g a * matter G o j) + U

variable {N : α → Matrix κ κ ℂ} {U : Alg (line G o).odd h} (hg : ∀ a, G.odd (g a).1 = true)
  (hB : ∀ a, (g a).1 ∈ B) (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + t) U)

/-- The density on the defect is linear in the momenta. -/
def data : DefectData G o B where
  R := current G o g N
  U := U
  baseR _ := bilin_mem _ _ fun a j _ => ⟨defectBase_bulk (g a) (hB a) 0, defectBase_field j 0⟩
  baseU := hU
  parityR i := Homogeneous.sum _ fun a _ => Homogeneous.sum _ fun j _ => by
    change Homogeneous _ _ (N a i j • (ghost G o g a * matter G o j))
    by_cases h0 : N a i j = 0
    · rw [h0, zero_smul]
      exact Homogeneous.zero
    · rw [hN a i j h0, add_comm]
      exact ((ghost_odd (hg a)).mul (matter_homogeneous j)).smul _
  parityU := hp

theorem data_density : (data hg hB hN hU hp).density = density G o g N U := rfl

end Density

section GaugeWords

variable {ι α κ : Type} {h r s : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} {B : Set ι} [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ}
  {U : Alg (line G o).odd h} (hg : ∀ a, G.odd (g a).1 = true) (hB : ∀ a, (g a).1 ∈ B)
  (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + 0) U)

/-- The words `b_i c^a Y^j` of the density. -/
def gaugeWords (hh : 0 < h) : MomentumWords (data hg hB hN hU hp) where
  Index := κ × α × κ
  finite := inferInstance
  len _ := 2
  label := letter g
  order _ _ := 0
  coeff w := (-1) ^ (r + s) * N w.2.1 w.1 w.2.2
  one w a a' ha ha' := ((letter_momentum g w a).mp ha).trans ((letter_momentum g w a').mp ha').symm
  parity w hw := by
    have h1 := Abelian.word_parity hh (o w.2.2)
    rw [oddTotal, Fin.sum_univ_three]
    change (-1 : ℂ) ^ ((o w.1 ^^ decide (Odd (h + 0 - 1))).toNat + (G.odd (g w.2.1).1).toNat +
      (o w.2.2).toNat) = _
    rw [hg, hN _ _ _ (right_ne_zero_of_mul hw)]
    exact h1
  value := by
    have h1 (w : κ × α × κ) : product (line G o).odd (letter g w) (fun _ => 0) =
        momentum G o w.1 * (ghost G o g w.2.1 * matter G o w.2.2) := by
      change momentum G o w.1 * (ghost G o g w.2.1 * (matter G o w.2.2 * 1)) = _
      rw [mul_one]
    change _ = (-1 : ℂ) ^ (r + s) • ∑ i, momentum G o i * ∑ a, ∑ j, N a i j •
      (ghost G o g a * matter G o j)
    simp only [h1, Fintype.sum_prod_type, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul]

theorem gaugeWords_loops (hh : 0 < h) : (gaugeWords hg hB hN hU hp hh).loops =
    ((-1 : ℂ) ^ (r + s)) ^ (h + 1) • loopClass G o g N := by
  have h1 (w : Fin (h + 1) → κ × α × κ) : ∏ v, (-1 : ℂ) ^ (r + s) * N (w v).2.1 (w v).1 (w v).2.2 =
      ((-1 : ℂ) ^ (r + s)) ^ (h + 1) * ∏ v, N (w v).2.1 (w v).1 (w v).2.2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [MomentumWords.loops, loopTotal, loopClass, loopTotal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]
  exact congrArg₂ (· • ·) (h1 w) rfl

end GaugeWords

section GaugeField

/-- The derivatives of a product of two odd letters and a third letter, in the third one and then in
the odd ones. -/
theorem partial_word {ν : Type} (odd : ν → Bool) {H : ℕ} {i j k i' j' k' : ν} (hi : odd i = true)
    (hj : odd j = true) (hi' : odd i' = true) (h1 : i ≠ k') (h2 : j ≠ k') :
    constant odd H (Operator.partialJet odd j' 0 (Operator.partialJet odd i' 0
      (Operator.partialJet odd k' 0 (jet odd i 0 * jet odd j 0 * jet odd k 0)))) =
        if k = k' then (if i = i' ∧ j = j' then 1 else 0) - (if i = j' ∧ j = i' then 1 else 0)
          else 0 := by
  have ht (k : ℕ) {i : ν} (hi : odd i = true) :
      twist odd k (jet odd i (0 : Fin H → ℕ)) = (-1 : ℂ) ^ k • jet odd i 0 := by
    rw [twist_homogeneous k (homogeneous_jet odd i 0), hi, Bool.toNat_true, mul_one]
  have h0 (a b : ν) : Operator.partialJet odd a 0 (jet odd b (0 : Fin H → ℕ)) =
      if b = a then 1 else 0 := by simp [partialJet_jet]
  have h3 : Operator.partialJet odd k' 0 (jet odd i 0 * jet odd j 0 * jet odd k (0 : Fin H → ℕ)) =
      if k = k' then jet odd i 0 * jet odd j 0 else 0 := by
    rw [partialJet_mul, partialJet_mul, h0, h0, h0, map_mul, ht _ hi, ht _ hj, ite_eq_right h1,
      ite_eq_right h2, smul_mul_smul_comm, negOne_sq, one_smul]
    simp
  by_cases hk : k = k'
  · have h4 : Operator.partialJet odd i' 0 (jet odd i 0 * jet odd j (0 : Fin H → ℕ)) =
        (if i = i' then jet odd j 0 else 0) - if j = i' then jet odd i 0 else 0 := by
      rw [partialJet_mul, h0, h0, ht _ hi, hi']
      by_cases h5 : i = i' <;> by_cases h6 : j = i' <;> simp [h5, h6, sub_eq_add_neg]
    have h5 (P : Prop) (a b : ν) : constant odd H (Operator.partialJet odd b 0
        (if P then jet odd a 0 else 0)) = if P ∧ a = b then 1 else 0 := by
      by_cases hP : P <;> by_cases hb : a = b <;> simp [h0, hP, hb]
    rw [h3, ite_eq_left hk, ite_eq_left hk, h4, map_sub, map_sub, h5, h5]
    simp only [and_comm]
  · rw [h3, ite_eq_right hk, ite_eq_right hk, map_zero, map_zero, map_zero]

variable {ι α κ : Type} {h t r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] {G : PairingData ι (h + r) (t + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}

/-- **A gauge field in the bulk.** Let `b_a` be a basis of the Lie algebra `L`. For each `a` let
`c^a` be the field `(g a).1` with the normal derivatives `(g a).2`. These jets are different and
odd, and their variation generated by the density `F` is `½ [c, c]`. -/
structure GaugeField (G : PairingData ι (h + r) (t + s)) (F : Alg G.odd (h + r))
    (b : Module.Basis α ℂ L) (g : α → Jet ι r) : Prop where
  injective : Function.Injective g
  odd : ∀ a, G.odd (g a).1 = true
  variation : ∀ a, iterD G.odd (Fin.append 0 (g a).2) (G.fieldVariation F (g a).1) =
    (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (fun p => jet G.odd (g p).1 (Fin.append 0 (g p).2))
      (fun p => jet G.odd (g p).1 (Fin.append 0 (g p).2)) a

/-- The case of fields without derivatives. -/
theorem gaugeField_ghosts {c : α → ι} (hg : LocalOperator.Ghosts G F b c) :
    GaugeField G F b fun a => (c a, 0) where
  injective _ _ h := hg.injective (congrArg Prod.fst h)
  odd := hg.odd
  variation a := by
    have h0 : (Fin.append 0 0 : Fin (h + r) → ℕ) = 0 := Defect.Oriented.append_parts 0
    simp only [h0]
    rw [iterD_zero, hg.variation]

variable {g : α → Jet ι r} {o : κ → Bool} {B : Set ι}

/-- The total charge acts on the restricted gauge field as in the bulk, `𝒬 c = ½ [c, c]`. -/
theorem charge_ghost (hg : GaugeField G F b g) (D : DefectData G o B) (hc : 0 < r + s)
    (hF : Homogeneous G.odd (h + r + (t + s)) F) (a : α) : D.charge hc hF (ghost G o g a) =
      (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (ghost G o g) (ghost G o g) a := by
  have h1 (p : α) : restrictOp G (cotangent h t o) (jet G.odd (g p).1 (Fin.append 0 (g p).2)) =
      ghost G o g p := by
    have h2 : (Fin.append 0 (g p).2 : Fin (h + r) → ℕ) ∘ Fin.natAdd h = (g p).2 :=
      funext fun i => Fin.append_right _ _ i
    have h3 : (Fin.append 0 (g p).2 : Fin (h + r) → ℕ) ∘ Fin.castAdd r = 0 :=
      funext fun i => Fin.append_left _ _ i
    rw [restrictOp_jet, h2, h3]
    rfl
  rw [ghost, D.charge_bulk hc hF, hg.variation, map_smul]
  simp only [GaugeTheory.bracket, bilin, map_sum, map_smul, map_mul, h1]

omit [Fintype ι] in
/-- The products `c^p c^q Y^k` are linearly independent, up to the antisymmetry in `p` and `q`. -/
theorem trilin_eq_zero_iff [Fintype κ] (hg : Function.Injective g) (ho : ∀ a, G.odd (g a).1 = true)
    (T : α → α → κ → ℂ) : trilin T (ghost G o g) (ghost G o g) (matter G o) = 0 ↔
      ∀ p q k, T p q k = T q p k := by
  constructor
  · intro h0 p' q' k'
    have h1 := congrArg (fun x => constant (line G o).odd h (Operator.partialJet _ (.inl (g q')) 0
      (Operator.partialJet _ (.inl (g p')) 0 (Operator.partialJet _ (.inr (.inl k')) 0 x)))) h0
    have h2 (p q : α) (k : κ) : constant (line G o).odd h (Operator.partialJet _ (.inl (g q')) 0
        (Operator.partialJet _ (.inl (g p')) 0 (Operator.partialJet _ (.inr (.inl k')) 0
          (ghost G o g p * ghost G o g q * matter G o k)))) = if k = k' then
            (if p = p' ∧ q = q' then 1 else 0) - (if p = q' ∧ q = p' then 1 else 0) else 0 := by
      have ho' (a : α) : (line G o).odd (.inl (g a)) = true := ho a
      refine (partial_word (line G o).odd (ho' p) (ho' q) (ho' p') Sum.inl_ne_inr
        Sum.inl_ne_inr).trans ?_
      simp only [Sum.inr.injEq, Sum.inl.injEq, hg.eq_iff]
    simp only [trilin, map_sum, map_smul, h2, map_zero, smul_eq_mul, mul_ite, mul_zero, mul_sub,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at h1
    exact sub_eq_zero.mp h1
  · intro hT
    have h1 := trilin_swap T (ε := -1) (matter G o) fun p q =>
      anticommute (ghost_odd (o := o) (h := h) (ho p)) (ghost_odd (ho q))
    rw [show (fun q p r => T p q r) = T from funext fun p => funext fun q => funext fun k =>
      hT q p k] at h1
    linear_combination (norm := module) (2 : ℂ)⁻¹ • h1

variable [Fintype κ] (hg : GaugeField G F b g) (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hB : ∀ a, (g a).1 ∈ B)
  (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) {U : Alg (line G o).odd h}
  (hU : U ∈ defectBase G o B) (hp : Homogeneous (line G o).odd (h + t) U)

/-- The charge of the characteristics, `𝒬 R = ½ ρ([c, c]) Y - ρ(c) ρ(c) Y`. -/
theorem charge_current (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (t + s)) F) (i : κ) :
    (data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hF (current G o g (fun a => ρ (b a)) i) =
      trilin (fun p q k => (2 : ℂ)⁻¹ * ρ ⁅b p, b q⁆ i k - (ρ (b p) * ρ (b q)) i k)
        (ghost G o g) (ghost G o g) (matter G o) := by
  let D := data hg.odd hB (fun a => hρ (b a)) hU hp
  have hY (j : κ) : D.charge hc hF (matter G o j) = current G o g (fun a => ρ (b a)) j :=
    (D.charge_field hc hF j 0).trans (iterD_zero _ _)
  change D.charge hc hF (bilin _ _ _) = _
  rw [derivation_bilin _ _ (D.charge_mul hc hF) _ (ε := -1) fun p => by
    simpa using twist_homogeneous 1 (ghost_odd (hg.odd p))]
  simp only [charge_ghost hg D hc hF, hY, bilin_smul_left]
  have h1 : bilin (fun a j => ρ (b a) i j) (GaugeTheory.bracket b b (ghost G o g) (ghost G o g))
      (matter G o) = trilin (fun p q k => ρ ⁅b p, b q⁆ i k) (ghost G o g) (ghost G o g)
        (matter G o) := by
    refine (bilin_left _ _ _ _ _).trans (congrArg (fun k => trilin k _ _ _) ?_)
    funext p q k
    exact sum_coord b ((Matrix.entryLinearMap ℂ ℂ i k).comp ρ) ⁅b p, b q⁆
  have h2 : bilin (fun a j => ρ (b a) i j) (ghost G o g) (current G o g fun a => ρ (b a)) =
      trilin (fun p q k => (ρ (b p) * ρ (b q)) i k) (ghost G o g) (ghost G o g) (matter G o) :=
    (bilin_right _ _ _ _ _).trans (congrArg (fun k => trilin k _ _ _)
      (funext fun p => funext fun q => funext fun k => (Matrix.mul_apply ..).symm))
  rw [h1, h2, neg_one_smul, ← sub_eq_add_neg]
  simp only [trilin, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]

omit [Fintype α] in
/-- A linear map to matrices is a representation if it is one on a basis. -/
theorem representation_iff {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (b : Module.Basis α ℂ L) :
    (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ↔
      ∀ p q, ρ ⁅b p, b q⁆ = ρ (b p) * ρ (b q) - ρ (b q) * ρ (b p) := by
  refine ⟨fun h p q => h _ _, fun h => ?_⟩
  have h1 (p : α) (y : L) : ρ ⁅b p, y⁆ = ρ (b p) * ρ y - ρ y * ρ (b p) :=
    LinearMap.congr_fun (f := ρ ∘ₗ (LieAlgebra.ad ℂ L (b p) : L →ₗ[ℂ] L))
      (g := (LinearMap.mulLeft ℂ (ρ (b p)) - LinearMap.mulRight ℂ (ρ (b p))) ∘ₗ ρ) (b.ext (h p)) y
  intro x y
  have h2 : ρ ⁅y, x⁆ = ρ y * ρ x - ρ x * ρ y :=
    LinearMap.congr_fun (f := ρ ∘ₗ (LieAlgebra.ad ℂ L y : L →ₗ[ℂ] L))
      (g := (LinearMap.mulLeft ℂ (ρ y) - LinearMap.mulRight ℂ (ρ y)) ∘ₗ ρ) (b.ext fun p => by
        change ρ ⁅y, b p⁆ = ρ y * ρ (b p) - ρ (b p) * ρ y
        rw [← lie_skew, map_neg, h1, neg_sub]) x
  rw [← lie_skew, map_neg, h2, neg_sub]

/-- The characteristics are closed if and only if `ρ` is a representation. -/
theorem current_closed_iff (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (t + s)) F) :
    (∀ i, (data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hF
      (current G o g (fun a => ρ (b a)) i) = 0) ↔ ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := by
  rw [representation_iff b]
  simp only [charge_current hg, trilin_eq_zero_iff hg.injective hg.odd]
  constructor
  · intro h1 p q
    ext i k
    have h2 := h1 i p q k
    rw [← lie_skew (b q), map_neg, Matrix.neg_apply] at h2
    rw [Matrix.sub_apply]
    linear_combination h2
  · intro h1 i p q k
    rw [h1 p q, h1 q p, Matrix.sub_apply, Matrix.sub_apply]
    ring

end GaugeField

end ChiralDefect

end HTProof.Pairing.Examples
end
