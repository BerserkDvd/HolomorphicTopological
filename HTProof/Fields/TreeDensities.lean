module

public import HTProof.Fields.Cotangent
public import HTProof.Fields.EvenParameter

/-!
# Eta of a sum of densities at tree level

Layer F, for section 4.3 of `SPEC.md`. Let `F_j` be densities of the parity of `H+T` whose words are
at tree level (`PairingData.TreeKind`), for example because `T ≥ 2`, or because `T ≥ 1` and each
word has at most one momentum. For even parameters `ρ_j` in the ideal, which are independent of each
other,

  `η(∑ F_j ⊗ ρ_j) = ½ (-1)^(H+T) ∑_(i,j) {F_i, F_j} ⊗ ρ_i ρ_j`

with the classical brackets (`PairingData.eta_tree_densities`). In particular let `T ≥ 1`, and let
`F = ∑ b_a Q^a + W` be linear in the momenta, with the odd vector field `𝒬 X^a = Q^a`. For any
density `O` in the fields `X^a`, without momenta,

  `η(F ⊗ x + O ⊗ k) = (-1)^(H+T) ([𝒬 F] ⊗ x² + [𝒬 O] ⊗ x k)`

(`MomentumData.eta_add_potential`). So if `F` defines a theory, `O ⊗ k` can be added to it if and
only if `[𝒬 O] ⊗ x k = 0` (`MomentumData.eta_add_potential_zero`). For example `O` can be a
superpotential or a Chern–Simons term with a coefficient `k` of higher order in the gauge coupling
`x` and in `ħ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

namespace PairingData

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

/-- Two coefficients of parity zero. -/
theorem collect_two {R : Type} [Ring R] [Algebra ℂ R] (f : Fin 2 → ℕ) (c : Fin 2 → R) :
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
  rw [collect, h _ (fun i j => by simp [interchange]), one_smul, indices_univ]
  simp [List.ofFn_succ]

variable [Fintype ι]

/-- The contraction of two words is the classical bracket of their operators, up to the sign of the
parity of `H+T`. -/
theorem single_product (hd : 0 < H + T) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : Fin m → ι)
    (p : Fin m → Fin H → ℕ) (b : Fin n → ι) (q : Fin n → Fin H → ℕ)
    (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (H + T)) :
    G.single ![⟨m, hm, a, fun r => orders (p r)⟩, ⟨n, hn, b, fun r => orders (q r)⟩] =
      (-1 : ℂ) ^ (H + T) • G.classicalBracket (product G.odd a p) (product G.odd b q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [classicalBracket_apply]
  exact G.single_euler hd a p b q ha

/-- The classical bracket with an operator of length zero vanishes. -/
theorem classicalBracket_empty {n : ℕ} (hn : n = 0) (a : Fin n → ι) (p : Fin n → Fin H → ℕ)
    (Y : Alg G.odd H) : G.classicalBracket (product G.odd a p) Y = 0 ∧
      G.classicalBracket Y (product G.odd a p) = 0 := by
  have h0 (e : ι) : euler G.odd e (product G.odd a p) = 0 := by
    subst hn
    have h := euler_scalar (H := H) G.odd e 1
    rwa [map_one] at h
  simp only [classicalBracket_apply, h0, zero_mul, mul_zero, map_zero, smul_zero,
    Finset.sum_const_zero, and_self]

/-- The classical bracket of two sums of words. -/
theorem classicalBracket_value {k l : ℕ} {C C' : (n : ℕ) → (Fin n → ι) → Prop}
    (w : Words G.odd H k C) (w' : Words G.odd H l C') : G.classicalBracket w.value w'.value =
      ∑ i : {i : w.index // 0 < w.len i}, ∑ j : {i : w'.index // 0 < w'.len i},
        (w.coeff i.val * w'.coeff j.val) • G.classicalBracket
          (product G.odd (w.label i.val) (w.order i.val))
            (product G.odd (w'.label j.val) (w'.order j.val)) := by
  have h1 (Y : Alg G.odd H) : G.classicalBracket w.value Y =
      ∑ i : {i : w.index // 0 < w.len i}, w.coeff i.val •
        G.classicalBracket (product G.odd (w.label i.val) (w.order i.val)) Y := by
    rw [G.sum_input w (fun i => w.coeff i •
      G.classicalBracket (product G.odd (w.label i) (w.order i)) Y)
        (fun i hi => by rw [(G.classicalBracket_empty hi _ _ _).1, smul_zero]), Words.value,
      map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  have h2 (Y : Alg G.odd H) : G.classicalBracket Y w'.value =
      ∑ j : {i : w'.index // 0 < w'.len i}, w'.coeff j.val •
        G.classicalBracket Y (product G.odd (w'.label j.val) (w'.order j.val)) := by
    rw [G.sum_input w' (fun j => w'.coeff j •
      G.classicalBracket Y (product G.odd (w'.label j) (w'.order j)))
        (fun j hj => by rw [(G.classicalBracket_empty hj _ _ _).2, smul_zero]), Words.value,
      map_sum]
    simp only [map_smul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

variable {R J : Type} [Ring R] [Algebra ℂ R] [Fintype J]

/-- **Eta of a finite sum of densities at tree level**, with independent even parameters. -/
theorem eta_tree_densities (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R)
    {C : (n : ℕ) → (Fin n → ι) → Prop} (hC : G.TreeKind C) {F : J → Alg G.odd H} {ρ : J → R}
    (hF : ∀ j, Homogeneous G.odd (H + T) (F j)) (hw : ∀ j, F j ∈ wordSpan G.odd C)
    (hρ : ∀ j, ρ j ∈ P.ideal) (he : ∀ j, P.parity (ρ j) = ρ j) (g : G.SpaceAt P (H + T))
    (hg : g.val = ∑ j, G.localClass (F j) ⊗ₜ[ℂ] ρ j) : (G.eta hd hG P g).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) •
        ∑ i, ∑ j, G.classicalBracket (F i) (F j) ⊗ₜ[ℂ] (ρ i * ρ j) := by
  choose w hv using fun j => exists_words G.odd (hw j) (hF j)
  let β := Σ j, {i : (w j).index // 0 < (w j).len i}
  let X : β → JetWord ι H := fun b => (w b.1).input b.2
  let c : β → R := fun b => (w b.1).coeff b.2.val • ρ b.1
  have h1 : G.present X c = g.val := by
    rw [hg]
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← hv]
    exact G.present_input (w j) (ρ j)
  rw [G.eta_tree X hd hG P g (fun _ => 0) c (fun b => G.degree_input (w b.1) b.2)
    (fun b => (P.ideal.restrictScalars ℂ).smul_mem _ (hρ b.1))
    (fun b => by rw [map_smul, he, pow_zero, one_smul]) h1 (hC _ _ fun b => (w b.1).good b.2.val),
    mul_smul]
  congr 1
  have h2 (b b' : β) : G.single (X ∘ (finTwoArrowEquiv β).symm (b, b')) ⊗ₜ[ℂ]
      collect (JetWord.degree G.odd ∘ X ∘ (finTwoArrowEquiv β).symm (b, b'))
        ((fun _ => 0) ∘ (finTwoArrowEquiv β).symm (b, b')) (c ∘ (finTwoArrowEquiv β).symm (b, b'))
          Finset.univ = (-1 : ℂ) ^ (H + T) • (((w b.1).coeff b.2.val * (w b'.1).coeff b'.2.val) •
            G.classicalBracket (product G.odd ((w b.1).label b.2.val) ((w b.1).order b.2.val))
              (product G.odd ((w b'.1).label b'.2.val) ((w b'.1).order b'.2.val))) ⊗ₜ[ℂ]
                (ρ b.1 * ρ b'.1) := by
    have h3 : X ∘ (finTwoArrowEquiv β).symm (b, b') = ![X b, X b'] := by
      funext v
      fin_cases v <;> rfl
    have h4 : collect (JetWord.degree G.odd ∘ X ∘ (finTwoArrowEquiv β).symm (b, b'))
        ((fun _ => 0) ∘ (finTwoArrowEquiv β).symm (b, b')) (c ∘ (finTwoArrowEquiv β).symm (b, b'))
          Finset.univ = c b * c b' := collect_two _ _
    rw [h4, h3, show G.single ![X b, X b'] = _ from G.single_product hd b.2.prop b'.2.prop _ _ _ _
      ((w b.1).parity b.2.val)]
    simp only [c, smul_mul_smul_comm, tmul_smul, smul_tmul', smul_smul]
    rw [mul_comm]
  rw [← (finTwoArrowEquiv β).symm.sum_comp, Fintype.sum_prod_type]
  simp only [h2, ← Finset.smul_sum]
  congr 1
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_congr rfl fun a _ => Fintype.sum_sigma _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hv i, ← hv j, G.classicalBracket_value, sum_tmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_tmul]

end PairingData

namespace MomentumData

variable {κ R : Type} {H T : ℕ} {o : κ → Bool} [Fintype κ] (D : MomentumData H T o)
  {O : Alg (cotangentOdd H T o) H} (hO : O ∈ baseJets H T o)
  (hp : Homogeneous (cotangentOdd H T o) (H + T) O)

/-- The data of the density `F + O`. The vector field `𝒬` does not depend on `O`. -/
def addPotential : MomentumData H T o where
  Q := D.Q
  W := D.W + O
  baseQ := D.baseQ
  baseW := add_mem D.baseW hO
  parityQ := D.parityQ
  parityW := D.parityW.add hp

theorem addPotential_density : (D.addPotential hO hp).density = D.density + O :=
  (add_assoc _ _ _).symm

include hO in
/-- The classical bracket of a density without momenta with itself vanishes. -/
theorem bracket_potential : (cotangent H T o).classicalBracket O O = 0 := by
  rw [PairingData.classicalBracket_apply]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => ?_
  have h0 (a : κ) : euler (cotangentOdd H T o) (.inr a) O = 0 := by
    rw [euler_partial _ _ _ fun p _ => partialJet_base a p hO]
    exact partialJet_base a 0 hO
  rcases e with a | a <;> rcases f with c | c
  · exact zero_smul _ _
  · rw [show euler (cotangent H T o).odd (.inr c) O = 0 from h0 c, mul_zero, map_zero, smul_zero]
  · rw [show euler (cotangent H T o).odd (.inr a) O = 0 from h0 a, zero_mul, map_zero, smul_zero]
  · exact zero_smul _ _

include hO hp in
/-- **The classical bracket of a density which is linear in the momenta with one without momenta**
is `[𝒬 O]`. -/
theorem bracket_add_potential (hd : 0 < H + T) :
    (cotangent H T o).classicalBracket D.density O = (cotangent H T o).localClass (D.charge O) := by
  have h1 := (D.addPotential hO hp).selfBracket_density hd
  have h2 := D.selfBracket_density hd
  have h3 : (D.addPotential hO hp).charge = D.charge := rfl
  rw [h3, addPotential_density, ← PairingData.classicalBracket_self] at h1
  rw [← PairingData.classicalBracket_self] at h2
  simp only [map_add, LinearMap.add_apply, bracket_potential hO,
    (cotangent H T o).classicalBracket_symm hd (cotangent_compatible H T o) hp
      (D.density_parity hd), h2, smul_add] at h1
  linear_combination (norm := module) (2 : ℂ)⁻¹ • h1

variable [Ring R] [Algebra ℂ R] (hT : 1 ≤ T) (P : Parameters R) {x k : R} (hx : x ∈ P.ideal)
  (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k)

include hO in
/-- **Adding a density without momenta, with its own coefficient.** Let `T ≥ 1`, and let `F` be the
density `∑ b_a Q^a + W`, which is linear in the momenta. For a density `O` without momenta and
independent small even parameters `x` and `k` the vector field at `F ⊗ x + O ⊗ k` is
`(-1)^(H+T) ([𝒬 F] ⊗ x² + [𝒬 O] ⊗ x k)`. -/
theorem eta_add_potential : ((cotangent H T o).eta (Nat.add_pos_right H hT)
    (cotangent_compatible H T o) P (D.interaction (Nat.add_pos_right H hT) P hx hx' +
      (cotangent H T o).coupling P hp hk hk')).val = (-1 : ℂ) ^ (H + T) •
        ((cotangent H T o).localClass (D.charge D.density) ⊗ₜ[ℂ] (x * x) +
          (cotangent H T o).localClass (D.charge O) ⊗ₜ[ℂ] (x * k)) := by
  have hd : 0 < H + T := Nat.add_pos_right H hT
  have h1 := (cotangent H T o).eta_tree_densities hd (cotangent_compatible H T o) P
    (treeKind_momentum hT) (F := fun i : Fin 2 => ![D.density, O] i) (ρ := ![x, k])
    (Fin.forall_fin_two.mpr ⟨D.density_parity hd, hp⟩)
    (Fin.forall_fin_two.mpr ⟨D.density_word,
      wordSpan_mono _ oneMomentum_base (adjoin_wordSpan _ _ hO)⟩)
    (Fin.forall_fin_two.mpr ⟨hx, hk⟩) (Fin.forall_fin_two.mpr ⟨hx', hk'⟩)
    (D.interaction hd P hx hx' + (cotangent H T o).coupling P hp hk hk')
    (Fin.sum_univ_two (fun i : Fin 2 => (cotangent H T o).localClass
      ((![D.density, O] : Fin 2 → Alg (cotangentOdd H T o) H) i) ⊗ₜ[ℂ]
        (![x, k] : Fin 2 → R) i)).symm
  rw [h1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [bracket_potential hO, (cotangent H T o).classicalBracket_symm hd (cotangent_compatible H T o)
    hp (D.density_parity hd), D.bracket_add_potential hO hp hd,
    PairingData.classicalBracket_self, D.selfBracket_density hd, P.commute_even hk' x, zero_tmul,
    ← smul_tmul']
  module

include hO in
/-- If `F` defines a theory, the coupling `F ⊗ x + O ⊗ k` is a zero of the vector field if and only
if `[𝒬 O] ⊗ x k = 0`. -/
theorem eta_add_potential_zero (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).eta (Nat.add_pos_right H hT) (cotangent_compatible H T o) P
        (D.interaction (Nat.add_pos_right H hT) P hx hx' +
          (cotangent H T o).coupling P hp hk hk') = 0 ↔
      (cotangent H T o).localClass (D.charge O) ⊗ₜ[ℂ] (x * k) = 0 := by
  rw [Subtype.ext_iff, D.eta_add_potential hO hp hT P hx hx' hk hk', D.charge_density hQ, hW,
    zero_tmul, zero_add]
  exact smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))

end MomentumData

end HTProof.Pairing.Operator
end
