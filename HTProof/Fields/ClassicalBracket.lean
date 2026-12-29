module

public import HTProof.Fields.WordSums

/-!
# Eta at tree level is the classical bracket

Layers F and D of `SPEC.md`, section 4.3. A coupling `F ⊗ r` is given by a density `F` in the
operator algebra, homogeneous of the parity of `H+T`, and an even parameter `r` of the ideal
(`coupling`). If the words of `F` are at tree level, then

  `η(F ⊗ r) = ½ (-1)^(H+T) ∑_(a,b) ⟨φ^a, φ^b⟩ [E_a F · E_b F] ⊗ r²`,

where `E_a` is the variational derivative and `[ ]` the class modulo total derivatives and constants
(`eta_classical`). So if `r²` is not zero, the Maurer–Cartan equation for `F ⊗ r` is the classical
master equation for `F`. With two topological directions every density is at tree level
(`eta_classical_two`). For the loop parameter `ħ = 0` the formula holds for every density in every
dimension (`eta_classical_limit`).

The classical bracket of two densities, `{F, F'} = ∑ ⟨φ^a, φ^b⟩ [E_a F · E_b F']`, is a bilinear map
(`classicalBracket`). It is symmetric for densities of the parity of `H+T`
(`classicalBracket_symm`).

The density `F` generates the BRST variation `𝒬 φ^j = ∑_i ⟨φ^i, φ^j⟩ E_i F` of the fields
(`fieldVariation`). The class of an evolutionary vector field applied to `F` is the sum of the
products of its characteristics with the variational derivatives (`localClass_vary`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

namespace Words

variable {odd : ι → Bool} {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words odd H k C)

/-- The words of positive length, as inputs of the brackets. -/
def input (i : {i : w.index // 0 < w.len i}) : JetWord ι H :=
  ⟨w.len i, i.prop, w.label i, fun r => orders (w.order i r)⟩

end Words

namespace PairingData

variable {m n : ℕ} (G : PairingData ι H T)

theorem localClass_word {n : ℕ} (hn : 0 < n) (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    G.wordClass ⟨n, hn, a, fun i => orders (p i)⟩ = G.localClass (product G.odd a p) := by
  rw [wordClass, realizeClass_apply, G.realize_product]
  rfl

theorem coupling_mem (P : Parameters R) {k : ℕ} {F : Alg G.odd H} (hF : Homogeneous G.odd k F)
    {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    G.localClass F ⊗ₜ[ℂ] r ∈ couplings P.parity G.odd H P.ideal k := by
  rw [couplings, Submodule.mem_inf]
  refine ⟨⟨G.localClass F ⊗ₜ[ℂ] (⟨r, hr⟩ : P.ideal.restrictScalars ℂ), ?_⟩, ?_⟩
  · rw [LinearMap.lTensor_tmul]
    rfl
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.map_tmul, reflect_localClass, hF, AlgHom.toLinearMap_apply, he, map_smul,
      ← TensorProduct.smul_tmul', sub_self]

/-- The coupling with density `F` and parameter `r`. -/
def coupling (P : Parameters R) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) : G.SpaceAt P (H + T) :=
  ⟨G.localClass F ⊗ₜ[ℂ] r, G.coupling_mem P hF hr he⟩

section Words

variable {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words G.odd H k C)

/-- A sum over the words, when the words of length zero do not contribute. -/
theorem sum_input {M : Type*} [AddCommMonoid M] (f : w.index → M)
    (h0 : ∀ i, w.len i = 0 → f i = 0) : ∑ i : {i : w.index // 0 < w.len i}, f i.val = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < w.len i)
    (fun i => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]) f]
  refine Finset.sum_filter_of_ne fun i _ hi => Nat.pos_of_ne_zero fun h => hi (h0 i h)

theorem localClass_empty {n : ℕ} (hn : n = 0) (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    G.localClass (product G.odd a p) = 0 := by
  subst hn
  have h := G.localClass_scalar 1
  rwa [map_one] at h

theorem present_input (r : R) :
    G.present w.input (fun i => w.coeff i.val • r) = G.localClass w.value ⊗ₜ[ℂ] r := by
  have h (i : {i : w.index // 0 < w.len i}) :
      G.wordClass (w.input i) ⊗ₜ[ℂ] (w.coeff i.val • r) =
        (w.coeff i.val • G.localClass (product G.odd (w.label i.val) (w.order i.val))) ⊗ₜ[ℂ] r := by
    rw [Words.input, G.localClass_word, tmul_smul, smul_tmul']
  change ∑ i, G.wordClass (w.input i) ⊗ₜ[ℂ] (w.coeff i.val • r) = _
  simp only [h]
  rw [← sum_tmul, G.sum_input w (fun i =>
    w.coeff i • G.localClass (product G.odd (w.label i) (w.order i)))
    (fun i hi => by rw [G.localClass_empty hi, smul_zero]), Words.value, map_sum]
  simp only [map_smul]

theorem degree_input (i : {i : w.index // 0 < w.len i}) :
    (-1 : ℂ) ^ (JetWord.degree G.odd (w.input i) + 0) = (-1) ^ k := by
  rw [add_zero, ← w.parity i.val]
  congr 1
  rw [JetWord.degree, oddPlaces, Finset.card_filter, oddTotal]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (if G.odd (w.label i.val r) = true then 1 else 0) = (G.odd (w.label i.val r)).toNat
  cases G.odd (w.label i.val r) <;> rfl

end Words

/-- Two coefficients of parity zero. -/
theorem collect_pair (f : Fin 2 → ℕ) (c : Fin 2 → ℂ) (r : R) :
    collect f (fun _ => 0) (fun i => c i • r) Finset.univ = (c 0 * c 1) • (r * r) := by
  have h (b : Fin 2 → Fin 2 → ℂ) (hb : ∀ i j, b i j = 1) (L : List (Fin 2)) :
      koszulPairs b L = 1 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [koszulPairs, ih, mul_one]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact hb i j
  rw [collect, h _ (fun i j => by simp [interchange]), one_smul]
  have hi : indices (Finset.univ : Finset (Fin 2)) = [0, 1] := by
    have hs : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl : Fin 2 → Fin 2) = id :=
      (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _) strictMono_id).symm
    rw [indices, hs]
    rfl
  rw [hi, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, smul_mul_smul_comm]

/-- The sum over the ordered pairs of words, for coefficients which are multiples of `r`. -/
theorem single_pairs {β : Type} [Fintype β] (X : β → JetWord ι H) (c : β → ℂ) (r : R) :
    (2 : ℂ)⁻¹ • ∑ e : Fin 2 → β, G.single (X ∘ e) ⊗ₜ[ℂ]
        collect (JetWord.degree G.odd ∘ X ∘ e) ((fun _ => 0) ∘ e) ((fun i => c i • r) ∘ e)
          Finset.univ =
      ((2 : ℂ)⁻¹ • ∑ i, ∑ j, (c i * c j) • G.single ![X i, X j]) ⊗ₜ[ℂ] (r * r) := by
  rw [← smul_tmul', sum_tmul]
  congr 1
  rw [← (finTwoArrowEquiv β).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : X ∘ (finTwoArrowEquiv β).symm (i, j) = ![X i, X j] := by
    funext v
    fin_cases v <;> rfl
  have hc := collect_pair (JetWord.degree G.odd ∘ X ∘ (finTwoArrowEquiv β).symm (i, j))
    (c ∘ (finTwoArrowEquiv β).symm (i, j)) r
  rw [h] at hc ⊢
  exact (congrArg _ hc).trans (by rw [tmul_smul, smul_tmul']; rfl)

/-- Every family of words with labels of a given kind is at tree level. -/
def TreeKind (C : (n : ℕ) → (Fin n → ι) → Prop) : Prop :=
  ∀ (β : Type) (X : β → JetWord ι H), (∀ i, C (X i).len (X i).label) → G.TreeLevel X

theorem treeKind_two (hT : 2 ≤ T) (C : (n : ℕ) → (Fin n → ι) → Prop) : G.TreeKind C :=
  fun _ X _ => G.treeLevel_of_two X hT

/-- The signs in the pairing of two words, when the first has the parity of `H+T`. -/
theorem pairSign_even {o : Fin (m + 1) → Bool} (o' : Fin (n + 1) → Bool) (i : Fin (m + 1))
    (j : Fin (n + 1)) {d : ℕ} (hd : 0 < d) (ho : (-1 : ℂ) ^ oddTotal o = (-1) ^ d)
    (hp : (-1 : ℂ) ^ ((o i).toNat + (o' j).toNat) = (-1) ^ (d - 1)) :
    pairSign o o' i j =
      (-1) ^ ((o i).toNat * oddBefore o i) * (-1) ^ ((o' j).toNat * oddBefore o' j) := by
  rw [oddTotal_succAbove o i] at ho
  have h : (-1 : ℂ) ^ ((o' j).toNat * oddTotal (o ∘ i.succAbove)) = 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.succ_sub_one] at hp
    rw [mul_comm, pow_mul]
    cases h1 : o i <;> cases h2 : o' j <;>
      simp only [h1, h2, Bool.toNat_true, Bool.toNat_false, pow_zero, zero_add, add_zero, pow_succ,
        one_mul] at ho hp ⊢
    · rw [ho, ← hp]
      norm_num
    · rw [← hp, pow_add, pow_one] at ho
      linear_combination -ho
  rw [pairSign, mul_add, pow_add, pow_add, h, one_mul]

section Bracket

variable [Fintype ι]

/-- A double sum over the values of two maps. -/
theorem sum_values {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] (a : α → ι)
    (b : β → ι) (X : α → β → M) : (∑ e, ∑ f, ∑ i, ∑ j,
      if a i = e then (if b j = f then X i j else 0) else 0) = ∑ i, ∑ j, X i j := by
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The bracket with one contraction of two words is the classical bracket. -/
theorem single_euler (hd : 0 < H + T) (a : Fin (m + 1) → ι) (p : Fin (m + 1) → Fin H → ℕ)
    (b : Fin (n + 1) → ι) (q : Fin (n + 1) → Fin H → ℕ)
    (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (H + T)) :
    G.single ![jetWord a p, jetWord b q] = (-1 : ℂ) ^ (H + T) • ∑ e, ∑ f,
      G.pair e f • G.localClass (euler G.odd e (product G.odd a p) *
        euler G.odd f (product G.odd b q)) := by
  rw [G.single_words hd]
  congr 1
  have h (e f : ι) : G.pair e f • G.localClass (euler G.odd e (product G.odd a p) *
      euler G.odd f (product G.odd b q)) = ∑ i, ∑ j, if a i = e then (if b j = f then
        (G.pair (a i) (b j) * ((-1 : ℂ) ^ ((G.odd (a i)).toNat * oddBefore (G.odd ∘ a) i +
          ∑ c, p i c) * (-1) ^ ((G.odd (b j)).toNat * oddBefore (G.odd ∘ b) j + ∑ c, q j c))) •
        G.localClass (iterD G.odd (p i) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) *
          iterD G.odd (q j) (product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove))) else 0) else 0 := by
    rw [euler_word, euler_word, Finset.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : a i = e
    · by_cases h2 : b j = f
      · subst h1 h2
        simp only [↓reduceIte]
        rw [smul_mul_smul_comm, map_smul, smul_smul]
      · simp only [h1, h2, ↓reduceIte, mul_zero, map_zero, smul_zero]
    · simp only [h1, ↓reduceIte, zero_mul, map_zero, smul_zero]
  simp only [h]
  rw [sum_values a b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (p i), ← iterD_add, G.localClass_parts, smul_smul]
  by_cases h0 : G.pair (a i) (b j) = 0
  · simp only [h0, zero_mul, mul_zero, zero_smul]
  · congr 1
    rw [pairSign_even (G.odd ∘ b) i j hd ha (G.parity _ _ h0), pow_add, pow_add]
    simp only [Function.comp_apply]
    ring

/-- The classical bracket of a density with itself, `∑ ⟨φ^a, φ^b⟩ [E_a F · E_b F]`. -/
def selfBracket (F : Alg G.odd H) : In G.odd H :=
  ∑ e, ∑ f, G.pair e f • G.localClass (euler G.odd e F * euler G.odd f F)

theorem single_input {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words G.odd H k C)
    (hd : 0 < H + T) (hk : (-1 : ℂ) ^ k = (-1) ^ (H + T)) (i j : {i : w.index // 0 < w.len i}) :
    G.single ![w.input i, w.input j] = (-1 : ℂ) ^ (H + T) • ∑ e, ∑ f, G.pair e f •
      G.localClass (euler G.odd e (product G.odd (w.label i.val) (w.order i.val)) *
        euler G.odd f (product G.odd (w.label j.val) (w.order j.val))) := by
  have h {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : Fin m → ι) (p : Fin m → Fin H → ℕ)
      (b : Fin n → ι) (q : Fin n → Fin H → ℕ)
      (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (H + T)) :
      G.single ![⟨m, hm, a, fun r => orders (p r)⟩, ⟨n, hn, b, fun r => orders (q r)⟩] =
        (-1 : ℂ) ^ (H + T) • ∑ e, ∑ f, G.pair e f •
          G.localClass (euler G.odd e (product G.odd a p) *
            euler G.odd f (product G.odd b q)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact G.single_euler hd a p b q ha
  exact h i.prop j.prop _ _ _ _ ((w.parity i.val).trans hk)

omit [Fintype ι] in
/-- The variational derivative of a sum of words. Words of length zero do not contribute. -/
theorem euler_value {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words G.odd H k C) (e : ι) :
    euler G.odd e w.value = ∑ i : {i : w.index // 0 < w.len i},
      w.coeff i.val • euler G.odd e (product G.odd (w.label i.val) (w.order i.val)) := by
  have h0 {n : ℕ} (hn : n = 0) (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
      euler G.odd e (product G.odd a p) = 0 := by
    subst hn
    have h := euler_scalar (H := H) G.odd e 1
    rwa [map_one] at h
  rw [G.sum_input w (fun i => w.coeff i • euler G.odd e (product G.odd (w.label i) (w.order i)))
    (fun i hi => by rw [h0 hi, smul_zero]), Words.value, map_sum]
  simp only [map_smul]

/-- The sum over the pairs of words of a density is its classical bracket with itself. -/
theorem single_value {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words G.odd H k C)
    (hd : 0 < H + T) (hk : (-1 : ℂ) ^ k = (-1) ^ (H + T)) :
    (∑ i : {i : w.index // 0 < w.len i}, ∑ j : {i : w.index // 0 < w.len i},
      (w.coeff i.val * w.coeff j.val) • G.single ![w.input i, w.input j]) =
        (-1 : ℂ) ^ (H + T) • G.selfBracket w.value := by
  simp only [G.single_input w hd hk]
  have h (e f : ι) : G.pair e f • G.localClass (euler G.odd e w.value * euler G.odd f w.value) =
      ∑ i : {i : w.index // 0 < w.len i}, ∑ j : {i : w.index // 0 < w.len i},
        (w.coeff i.val * w.coeff j.val) • G.pair e f •
          G.localClass (euler G.odd e (product G.odd (w.label i.val) (w.order i.val)) *
            euler G.odd f (product G.odd (w.label j.val) (w.order j.val))) := by
    rw [G.euler_value, G.euler_value, Finset.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_comm]
  simp only [selfBracket, h, smul_comm _ ((-1 : ℂ) ^ (H + T)), ← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]

/-- **At tree level eta is the classical bracket.** For a density `F` whose words are at tree level
the Maurer–Cartan equation for `F ⊗ r` is the classical master equation for `F`, if `r²` is not
zero. -/
theorem eta_classical (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R)
    {C : (n : ℕ) → (Fin n → ι) → Prop} (hC : G.TreeKind C) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (hw : F ∈ wordSpan G.odd C) {r : R} (hr : r ∈ P.ideal)
    (he : P.parity r = r) :
    (G.eta hd hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.selfBracket F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd hw hF
  rw [G.eta_tree w.input hd hG P _ (fun _ => 0) (fun i => w.coeff i.val • r) (G.degree_input w)
    (fun i => (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (G.present_input w r)
    (hC _ _ fun i => w.good i.val), G.single_pairs, G.single_value w hd rfl, mul_smul, smul_tmul',
    smul_tmul']

/-- **The classical limit of eta.** For the loop parameter `ħ = 0` eta of `F ⊗ r` is the classical
bracket of `F` with itself, for every density in every dimension. -/
theorem eta_classical_limit (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R)
    (h0 : P.hbar = 0) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) :
    (G.eta hd hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.selfBracket F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd (mem_wordSpan G.odd F) hF
  rw [G.eta_eq hd hG P _ w.input (fun _ => 0) (fun i => w.coeff i.val • r)
      (P.nil_of_le (le_max_left P.bound 3))
      (G.degree_input w) (fun i => (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hr)
      (fun i => by rw [map_smul, he, pow_zero, one_smul]) (G.present_input w r), h0,
    G.finiteEta_classical w.input hd _ _ _ (le_max_right P.bound 3), G.single_pairs,
    G.single_value w hd rfl, mul_smul, smul_tmul', smul_tmul']

/-- With two topological directions the Maurer–Cartan equation for `F ⊗ r` is the classical master
equation for `F`, for every density, if `r²` is not zero. -/
theorem eta_classical_two (hT : 2 ≤ T) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (P : Parameters R) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) :
    (G.eta hd hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.selfBracket F ⊗ₜ[ℂ] (r * r) :=
  G.eta_classical hd hG P (G.treeKind_two hT _) hF (mem_wordSpan G.odd F) hr he

/-- The coupling is a zero of eta if the density solves the classical master equation. -/
theorem eta_zero_of_classical (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R)
    {C : (n : ℕ) → (Fin n → ι) → Prop} (hC : G.TreeKind C) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (hw : F ∈ wordSpan G.odd C)
    (h : G.selfBracket F = 0) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    G.eta hd hG P (G.coupling P hF hr he) = 0 := by
  apply Subtype.ext
  rw [G.eta_classical hd hG P hC hF hw hr he, h, zero_tmul, smul_zero]
  rfl

/-- **The classical bracket** `{F, F'} = ∑ ⟨φ^e, φ^f⟩ [E_e F · E_f F']` of two densities, with the
variational derivatives `E`, as a bilinear map. -/
def classicalBracket : Alg G.odd H →ₗ[ℂ] Alg G.odd H →ₗ[ℂ] In G.odd H :=
  ∑ e, ∑ f, G.pair e f •
    ((LinearMap.mul ℂ (Alg G.odd H)).compr₂ G.localClass).compl₁₂ (euler G.odd e) (euler G.odd f)

theorem classicalBracket_apply (F F' : Alg G.odd H) : G.classicalBracket F F' =
    ∑ e, ∑ f, G.pair e f • G.localClass (euler G.odd e F * euler G.odd f F') := by
  simp only [classicalBracket, LinearMap.sum_apply]
  rfl

theorem classicalBracket_self (F : Alg G.odd H) : G.classicalBracket F F = G.selfBracket F :=
  G.classicalBracket_apply F F

/-- **The classical bracket is symmetric** for densities of the parity of `H+T`. -/
theorem classicalBracket_symm (hd : 0 < H + T) (hG : G.fields.Compatible) {F F' : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (hF' : Homogeneous G.odd (H + T) F') :
    G.classicalBracket F F' = G.classicalBracket F' F := by
  have hs {d e f : ℕ} (h : (-1 : ℂ) ^ (e + f) = (-1) ^ d) :
      (-1 : ℂ) ^ ((d + 1 + e) * (d + 1 + f)) = (-1) ^ (d + 1) * (-1) ^ (e * f) :=
    calc (-1 : ℂ) ^ ((d + 1 + e) * (d + 1 + f)) =
          (-1) ^ (d * (d + 1)) * (-1) ^ (d + 1) * ((-1) ^ (e + f)) ^ (d + 1) * (-1) ^ (e * f) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
      _ = _ := by rw [h, ← pow_mul, (Nat.even_mul_succ_self d).neg_one_pow, one_mul, mul_one]
  rw [classicalBracket_apply, classicalBracket_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  have hc : G.pair f e = (-1 : ℂ) ^ (H + T) * exchange G.odd e f * G.pair e f := hG e f
  by_cases h0 : G.pair e f = 0
  · rw [hc, h0, mul_zero, zero_smul, zero_smul]
  -- the pairing has the parity of `H+T-1`
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  have hp := G.parity e f h0
  rw [hd', Nat.add_sub_cancel] at hp
  rw [homogeneous_commute (hF.euler e) (hF'.euler f), map_smul, smul_smul, hc, exchange_eq, hd',
    hs hp, mul_comm (G.pair e f)]

end Bracket

section Variation

variable [Fintype ι]

/-- **The BRST variation** `𝒬 φ^j = ∑_i ⟨φ^i, φ^j⟩ E_i F` of the field `φ^j`, generated by the
density `F`. Here `E_i` is the variational derivative. -/
def fieldVariation (F : Alg G.odd H) (j : ι) : Alg G.odd H := ∑ i, G.pair i j • euler G.odd i F

/-- The variation of a field has the opposite parity. -/
theorem fieldVariation_parity (hd : 0 < H + T) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)
    (j : ι) : Homogeneous G.odd ((G.odd j).toNat + 1) (G.fieldVariation F j) := by
  refine Homogeneous.sum _ fun i _ => ?_
  by_cases h0 : G.pair i j = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine ((hF.euler i).congr ?_).smul _
    have hp := G.parity i j h0
    obtain ⟨d, hd⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel] at hp
    rw [hd, pow_add, pow_succ, ← hp]
    cases G.odd i <;> cases G.odd j <;> norm_num

end Variation

section Evolution

variable {k : ℕ} (P : ι → Alg G.odd H) (hP : ∀ i, Homogeneous G.odd ((G.odd i).toNat + k) (P i))

/-- The class of an evolutionary vector field applied to a density is the sum of the products of
the characteristics with the variational derivatives. -/
theorem localClass_vary [Fintype ι] (F : Alg G.odd H) :
    G.localClass (G.evolution P hP F) = ∑ e, G.localClass (P e * euler G.odd e F) := by
  induction mem_wordSpan G.odd F using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, a, p, -, rfl⟩ := hx
    cases n with
    | zero =>
      have h1 : product G.odd a p = algebraMap ℂ (Alg G.odd H) 1 := (map_one _).symm
      simp only [h1, evolution_scalar, euler_scalar, mul_zero, map_zero, Finset.sum_const_zero]
    | succ n =>
      rw [evolution, derivation_front, map_sum]
      simp only [euler_word, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (a j) (fun e _ he => by
        rw [ite_eq_right fun h => he h.symm, mul_zero, map_zero])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, map_smul, G.localClass_parts,
        smul_smul, ← pow_add, mul_smul_comm, map_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp only [map_smul, mul_smul_comm, Finset.smul_sum, hx]

end Evolution

end PairingData

end HTProof.Pairing.Operator
end
