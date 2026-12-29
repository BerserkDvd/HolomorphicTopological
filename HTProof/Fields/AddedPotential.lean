module

public import HTProof.Examples.Consistency
public import HTProof.Fields.TreeDensities

/-!
# Adding a density without momenta to a theory

Layer D, for statements D6, D21 and D22 of `SPEC.md`. Let `F = ∑ b_a Q^a + W` be a density which is
linear in the momenta (`MomentumData`), `𝒬` its charge, and `O` a density without momenta.

* `MomentumData.eta_add_base`: for independent small even parameters `x` and `k`

    `η(F ⊗ x + O ⊗ k) = η(F ⊗ x) + (-1)^(H+T) [𝒬 O] ⊗ x k`.

  `MomentumData.eta_add_family` is the same formula for finitely many densities without momenta.

* `MomentumData.consistent_add_iff`: if `F` defines a theory, then `F + O` defines a theory if and
  only if `𝒬 O` is a total derivative, up to a constant.

* `MomentumData.closed_of_consistent`: `F` defines a theory only if `𝒬 Q^a = 0` for all `a` and
  `𝒬 W` is a total derivative, up to a constant.

The first two hold in every dimension, also without topological directions, where there are terms
with loops. In a term with a loop there are at least as many pairs as words, and every pair contains
one momentum. So every word has a momentum, and the words of `O` do not occur
(`PairingData.finiteEta_loops`). For `T ≥ 1` there are no terms with loops, and the formula is
`MomentumData.eta_add_potential`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

variable {ν R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

namespace PairingData

variable (G : PairingData ν H T)

section Words

variable {A B : Type} (hd : 0 < H + T) {β : ν → Prop}
  (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j)) {X : A → JetWord ν H}
  (hX : ∀ i (a b : Fin (X i).len), β ((X i).label a) → β ((X i).label b) → a = b)

include hβ hX

/-- Let every nonzero pairing be between a letter of type `β` and a letter which is not of type `β`,
and let every word have at most one letter of type `β`. If one of the words has none, the bracket of
these words does not contain the loop parameter. -/
theorem wordBracket_loopFree {n : ℕ} (u : Fin (n + 1) → A) (v : Fin (n + 1))
    (hv : ∀ a, ¬β ((X (u v)).label a)) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → R) (h : R) :
    G.wordBracket hd (X ∘ u) t c h = G.wordBracket hd (X ∘ u) t c 0 := by
  rw [G.wordBracket_sum, G.wordBracket_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : G.output (JetWord.labels (X ∘ u)) 1 p (tensorJets (JetWord.jets (X ∘ u))) = 0
  · simp only [h0, map_zero, zero_tmul]
  have hp := card_pairs_le p (β ∘ JetWord.labels (X ∘ u)) (Finset.univ.erase v) (fun f hf => by
    obtain ⟨i, hi, _, _, hb, _⟩ := G.output_ends _ _ p _ β hβ h0 f hf
    refine ⟨i, hi, hb, Finset.mem_erase.mpr ⟨fun hiv => ?_, Finset.mem_univ _⟩⟩
    obtain ⟨a, rfl⟩ := JetWord.place_surj (X ∘ u) hiv
    rw [JetWord.labels_place] at hb
    exact hv a hb) (PairingData.charge_unique X β hX u)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hp
  rw [show loops (n + 1) p.val.card = 0 by unfold loops; omega, pow_zero, pow_zero]

/-- **Words which do not occur in the terms with loops.** Let the words `X` have at most one letter
of type `β`, and the words `Y` none. Then the terms of eta which contain the loop parameter are the
same for the words `X` and `Y` together as for the words `X` alone. -/
theorem finiteEta_loops [Fintype A] [Fintype B] {Y : B → JetWord ν H}
    (hY : ∀ i a, ¬β ((Y i).label a)) (h : R) (t : A ⊕ B → ℕ) (c : A ⊕ B → R) (m : ℕ) :
    G.finiteEta hd h (Sum.elim X Y) t c m - G.finiteEta hd 0 (Sum.elim X Y) t c m =
      G.finiteEta hd h X (t ∘ Sum.inl) (c ∘ Sum.inl) m -
        G.finiteEta hd 0 X (t ∘ Sum.inl) (c ∘ Sum.inl) m := by
  have hZ : ∀ i (a b : Fin (Sum.elim X Y i).len), β ((Sum.elim X Y i).label a) →
      β ((Sum.elim X Y i).label b) → a = b :=
    Sum.forall.mpr ⟨hX, fun i a _ ha => absurd ha (hY i a)⟩
  simp only [finiteEta, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let f (h : R) (u : Fin (k + 2) → A ⊕ B) :=
    G.wordBracket hd (Sum.elim X Y ∘ u) (t ∘ u) (c ∘ u) h
  suffices h1 : ∑ u, f h u - ∑ u, f 0 u = ∑ w, f h (Sum.inl ∘ w) - ∑ w, f 0 (Sum.inl ∘ w) from
    (smul_sub _ _ _).symm.trans ((congrArg _ h1).trans (smul_sub _ _ _))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Fintype.sum_of_injective (fun w : Fin (k + 2) → A => Sum.inl ∘ w)
    Sum.inl_injective.comp_left _ _ (fun u hu => sub_eq_zero.mpr ?_) fun _ => rfl).symm
  -- one of the words is a word `Y`
  obtain ⟨v, b, hv⟩ : ∃ v b, u v = Sum.inr b := by
    by_contra h0
    push Not at h0
    choose w hw using fun v => (Sum.exists.mp ⟨u v, rfl⟩ : (∃ a, u v = .inl a) ∨ ∃ b, u v = .inr b)
      |>.resolve_right fun ⟨b, hb⟩ => h0 v b hb
    exact hu ⟨w, funext fun v => (hw v).symm⟩
  refine G.wordBracket_loopFree hd hβ hZ u v ?_ _ _ h
  rw [hv]
  exact hY b

end Words

/-- For the loop parameter zero eta is one half of the sum over the ordered pairs of words. -/
theorem finiteEta_pairs {A : Type} [Fintype A] (hd : 0 < H + T) (X : A → JetWord ν H) (c : A → R)
    {m : ℕ} (hm : 3 ≤ m) : G.finiteEta hd 0 X (fun _ => 0) c m =
      (2 : ℂ)⁻¹ • ∑ i, ∑ j, G.single ![X i, X j] ⊗ₜ[ℂ] (c i * c j) := by
  rw [G.finiteEta_classical X hd _ c m hm, ← (finTwoArrowEquiv A).symm.sum_comp,
    Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (congrArg _ (funext fun v => by fin_cases v <;> rfl)) ?_
  exact collect_two _ _

/-- The contractions of the words of two densities give their classical bracket. -/
theorem sum_single_value [Fintype ν] (hd : 0 < H + T) {l : ℕ}
    {C C' : (n : ℕ) → (Fin n → ν) → Prop} (w : Words G.odd H (H + T) C) (w' : Words G.odd H l C')
    (x k : R) : ∑ i, ∑ j, G.single ![w.input i, w'.input j] ⊗ₜ[ℂ]
        ((w.coeff i.val • x) * (w'.coeff j.val • k)) =
      (-1 : ℂ) ^ (H + T) • G.classicalBracket w.value w'.value ⊗ₜ[ℂ] (x * k) := by
  rw [G.classicalBracket_value, sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show G.single ![w.input i, w'.input j] = _ from
    G.single_product hd i.prop j.prop _ _ _ _ (w.parity i.val), smul_mul_smul_comm, tmul_smul,
    smul_tmul', smul_comm, smul_tmul']

end PairingData

namespace MomentumData

variable {κ : Type} [Fintype κ] {o : κ → Bool} (D : MomentumData H T o)

/-- **The equations of a theory which is linear in the momenta.** If `F = ∑ b_a Q^a + W` defines a
theory, then `𝒬 Q^a = 0` for all `a`, and `𝒬 W` is a total derivative, up to a constant. -/
theorem closed_of_consistent (hF : (cotangent H T o).Consistent D.density) :
    (∀ a, D.charge (D.Q a) = 0) ∧ (cotangent H T o).localClass (D.charge D.W) = 0 := by
  have h0 := D.classical hF
  let ε (a : κ) : ℂ := (-1) ^ (1 * ((cotangentOdd H T o) (.inr a)).toNat)
  have h1 : D.charge D.density =
      ∑ a, jet (cotangentOdd H T o) (.inr a) 0 * (ε a • D.charge (D.Q a)) + D.charge D.W := by
    rw [density, map_add, map_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [charge_mul, charge_momentum, zero_mul, zero_add,
      twist_homogeneous 1 (homogeneous_jet _ _ _), smul_mul_assoc, mul_smul_comm]
  have hQ (a : κ) : D.charge (D.Q a) = 0 := by
    have h2 := (cotangent H T o).euler_class (.inr a) h0
    have h3 (p : Fin H → ℕ) : partialJet (cotangentOdd H T o) (.inr a) p (D.charge D.density) =
        if p = 0 then ε a • D.charge (D.Q a) else 0 := by
      rw [h1, map_add, map_sum, partialJet_base a p (D.charge_base D.baseW), add_zero]
      refine (Finset.sum_eq_single a (fun c _ hc => ?_) fun h =>
        absurd (Finset.mem_univ a) h).trans ?_
      · rw [partialJet_mul, partialJet_jet, ite_eq_right fun h => hc (Sum.inr_injective h.1),
          zero_mul, zero_add, map_smul, partialJet_base a p (D.charge_base (D.baseQ c)), smul_zero,
          mul_zero]
      · rw [partialJet_mul, partialJet_jet, map_smul,
          partialJet_base a p (D.charge_base (D.baseQ a)), smul_zero, mul_zero, add_zero]
        by_cases hp : p = 0
        · subst hp
          simp
        · rw [ite_eq_right fun h => hp h.2.symm, zero_mul, ite_eq_right hp]
    have h4 : Operator.euler (cotangentOdd H T o) (.inr a) (D.charge D.density) =
        ε a • D.charge (D.Q a) := by
      rw [euler_partial _ _ _ fun p hp => by rw [h3, ite_eq_right hp], h3, ite_eq_left rfl]
    exact (smul_eq_zero.mp (h4.symm.trans h2)).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨hQ, ?_⟩
  rw [h1, Finset.sum_eq_zero fun a _ => by rw [hQ a, smul_zero, mul_zero], zero_add] at h0
  exact h0

section Family

variable {ι : Type} [Fintype ι] {O : ι → Alg (cotangentOdd H T o) H}
  (hO : ∀ i, O i ∈ baseJets H T o) (hp : ∀ i, Homogeneous (cotangentOdd H T o) (H + T) (O i))

include hO in
/-- **Adding densities without momenta, with their own coefficients**, in any dimension. Let `F` be
the density `∑ b_a Q^a + W`, which is linear in the momenta. For finitely many densities `O_i`
without momenta and independent small even parameters `x` and `k_i`

  `η(F ⊗ x + ∑_i O_i ⊗ k_i) = η(F ⊗ x) + (-1)^(H+T) ∑_i [𝒬 O_i] ⊗ x k_i`.

So the `O_i` do not occur in the terms with loops. For `T ≥ 1` see also `eta_add_potential`. -/
theorem eta_add_family (hd : 0 < H + T) (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) {k : ι → R} (hk : ∀ i, k i ∈ P.ideal) (hk' : ∀ i, P.parity (k i) = k i) :
    ((cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hx hx' +
        ∑ i, (cotangent H T o).coupling P (hp i) (hk i) (hk' i))).val =
      ((cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hx hx')).val +
        (-1 : ℂ) ^ (H + T) •
          ∑ i, (cotangent H T o).localClass (D.charge (O i)) ⊗ₜ[ℂ] (x * k i) := by
  let G := cotangent H T o
  obtain ⟨w, hw⟩ := exists_words G.odd D.density_word (D.density_parity hd)
  choose w' hw' using fun i =>
    exists_words G.odd (adjoin_wordSpan _ (Set.range Sum.inl) (hO i)) (hp i)
  let Y : (Σ i, {j // 0 < (w' i).len j}) → JetWord (κ ⊕ κ) H := fun a => (w' a.1).input a.2
  let X := Sum.elim w.input Y
  let c : _ ⊕ (Σ i, {j // 0 < (w' i).len j}) → R :=
    Sum.elim (fun i : {i // 0 < w.len i} => w.coeff i.val • x)
      fun a => (w' a.1).coeff a.2.val • k a.1
  let m := max P.bound 3
  have hm : P.ideal ^ m = ⊥ := P.nil_of_le (le_max_left _ _)
  have h1 : (G.eta hd (cotangent_compatible H T o) P
      (D.interaction hd P hx hx' + ∑ i, G.coupling P (hp i) (hk i) (hk' i))).val =
        G.finiteEta hd P.hbar X (fun _ => 0) c m := by
    refine G.eta_eq hd _ P _ X _ c hm
      (Sum.forall.mpr ⟨G.degree_input w, fun a => G.degree_input (w' a.1) a.2⟩)
      (Sum.forall.mpr ⟨fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hx,
        fun a => (P.ideal.restrictScalars ℂ).smul_mem _ (hk a.1)⟩)
      (Sum.forall.mpr ⟨fun i => ?_, fun a => ?_⟩) ?_
    · change P.parity (_ • x) = _ • _ • x
      rw [map_smul, hx', pow_zero, one_smul]
    · change P.parity (_ • k a.1) = _ • _ • k a.1
      rw [map_smul, hk', pow_zero, one_smul]
    · refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·)
        ((G.present_input w x).trans ?_) ((Fintype.sum_sigma _).trans ?_)).trans
          (Submodule.coe_add _ _).symm)
      · rw [hw]
        rfl
      · refine Eq.trans ?_ (Submodule.coe_sum _ _ _).symm
        refine Finset.sum_congr rfl fun i _ => (G.present_input (w' i) (k i)).trans ?_
        rw [hw']
        rfl
  have h2 : (G.eta hd (cotangent_compatible H T o) P (D.interaction hd P hx hx')).val =
      G.finiteEta hd P.hbar w.input (fun _ => 0) (c ∘ Sum.inl) m :=
    G.eta_eq hd _ P _ w.input _ _ hm (G.degree_input w)
      (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hx)
      (fun i => (map_smul _ _ _).trans (by rw [hx', pow_zero, one_smul]; rfl))
      ((G.present_input w x).trans (by rw [hw]; rfl))
  have hY (a) (l : Fin (Y a).len) : ¬((Y a).label l).isRight = true := by
    obtain ⟨b, hb⟩ := (w' a.1).good a.2.val l
    change ¬((w' a.1).label a.2.val l).isRight = true
    rw [← hb]
    simp
  have h3 : G.finiteEta hd P.hbar X (fun _ => 0) c m - G.finiteEta hd 0 X (fun _ => 0) c m =
      G.finiteEta hd P.hbar w.input (fun _ => 0) (c ∘ Sum.inl) m -
        G.finiteEta hd 0 w.input (fun _ => 0) (c ∘ Sum.inl) m :=
    G.finiteEta_loops hd (β := fun i => i.isRight = true) cotangent_ends (X := w.input)
      (fun i => w.good i.val) (Y := Y) hY P.hbar (fun _ => 0) c m
  let v := (-1 : ℂ) ^ (H + T) • ∑ i, G.localClass (D.charge (O i)) ⊗ₜ[ℂ] (x * k i)
  let S := ∑ i, ∑ j, G.single ![w.input i, w.input j] ⊗ₜ[ℂ]
    ((w.coeff i.val • x) * (w.coeff j.val • x))
  have h4 : G.finiteEta hd 0 w.input (fun _ => 0) (c ∘ Sum.inl) m = (2 : ℂ)⁻¹ • S :=
    G.finiteEta_pairs hd w.input _ (le_max_right _ _)
  have h5 : G.finiteEta hd 0 X (fun _ => 0) c m = (2 : ℂ)⁻¹ • ((S + v) + (v + 0)) := by
    rw [G.finiteEta_pairs hd X c (le_max_right _ _), Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    refine congrArg _ (congrArg₂ _ (congrArg _ ?_) (congrArg₂ _ ?_ ?_))
    · -- a word of `F` and a word of `O i`
      refine (Finset.sum_congr rfl fun a _ => Fintype.sum_sigma _).trans (Finset.sum_comm.trans ?_)
      refine Eq.trans ?_ Finset.smul_sum.symm
      refine Finset.sum_congr rfl fun i _ => (G.sum_single_value hd w (w' i) x (k i)).trans ?_
      rw [hw, hw', D.bracket_add_potential (hO i) (hp i) hd]
    · refine (Fintype.sum_sigma _).trans (Eq.trans ?_ Finset.smul_sum.symm)
      refine Finset.sum_congr rfl fun i _ => (G.sum_single_value hd (w' i) w (k i) x).trans ?_
      rw [hw, hw', G.classicalBracket_symm hd (cotangent_compatible H T o) (hp i)
        (D.density_parity hd), D.bracket_add_potential (hO i) (hp i) hd, P.commute_even (hk' i) x]
    · refine (Fintype.sum_sigma _).trans (Finset.sum_eq_zero fun i _ => ?_)
      refine (Finset.sum_congr rfl fun a _ => Fintype.sum_sigma _).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_eq_zero fun j _ =>
        (G.sum_single_value hd (w' i) (w' j) (k i) (k j)).trans ?_
      rw [hw', hw', bracket_base (hO i) (hO j), zero_tmul, smul_zero]
  rw [h1, h2, eq_add_of_sub_eq h3, h4, h5]
  module

end Family

variable {O : Alg (cotangentOdd H T o) H} (hO : O ∈ baseJets H T o)
  (hp : Homogeneous (cotangentOdd H T o) (H + T) O)

include hO in
/-- **One density `O` without momenta**, with its own coefficient:

  `η(F ⊗ x + O ⊗ k) = η(F ⊗ x) + (-1)^(H+T) [𝒬 O] ⊗ x k`. -/
theorem eta_add_base (hd : 0 < H + T) (P : Parameters R) {x k : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k) :
    ((cotangent H T o).eta hd (cotangent_compatible H T o) P
        (D.interaction hd P hx hx' + (cotangent H T o).coupling P hp hk hk')).val =
      ((cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hx hx')).val +
        (-1 : ℂ) ^ (H + T) • (cotangent H T o).localClass (D.charge O) ⊗ₜ[ℂ] (x * k) := by
  have h := D.eta_add_family (fun _ : Unit => hO) (fun _ => hp) hd P hx hx' (fun _ => hk)
    fun _ => hk'
  rwa [Fintype.sum_unique, Fintype.sum_unique] at h

/-- **Adding a density without momenta to a theory.** Let the density `F`, which is linear in the
momenta, define a theory, in any dimension. For a density `O` without momenta the sum `F + O`
defines a theory if and only if `𝒬 O` is a total derivative, up to a constant. -/
theorem consistent_add_iff (h : (cotangent H T o).Consistent D.density) (hO : O ∈ baseJets H T o)
    (hp : Homogeneous (cotangentOdd H T o) (H + T) O) :
    (cotangent H T o).Consistent (D.density + O) ↔
      (cotangent H T o).localClass (D.charge O) = 0 := by
  constructor
  · intro h1
    rw [← D.addPotential_density hO hp] at h1
    have h2 := (D.addPotential hO hp).classical h1
    rw [addPotential_density, map_add, map_add] at h2
    exact (add_eq_right.mpr (D.classical h)).symm.trans h2
  · refine fun h0 => ⟨h.pos, h.compatible, h.homogeneous.add hp, fun R _ _ P r hr he => ?_⟩
    have h1 : (cotangent H T o).coupling P (h.homogeneous.add hp) hr he =
        D.interaction h.pos P hr he + (cotangent H T o).coupling P hp hr he :=
      Subtype.ext ((congrArg (· ⊗ₜ[ℂ] r) (map_add _ _ _)).trans (add_tmul _ _ _))
    refine Subtype.ext ((congrArg (fun g => ((cotangent H T o).eta h.pos _ P g).val) h1).trans
      ((D.eta_add_base hO hp h.pos P hr he hr he).trans ?_))
    rw [h0, zero_tmul, smul_zero, add_zero]
    exact congrArg Subtype.val (h.eta P hr he)

end MomentumData

end HTProof.Pairing.Operator
end
