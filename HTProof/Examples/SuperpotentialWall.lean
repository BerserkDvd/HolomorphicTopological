module

public import HTProof.Fields.DefectMomentum
public import HTProof.Fields.OneLoop
public import HTProof.Fields.Wall.Difference

/-!
# Walls between two superpotentials

Layer D, for statement D13 of `SPEC.md`. The bulk `ℂ^h × ℝ^(t+1)` has fields `X^i` of any parities,
with momenta. A superpotential is a density in the jets of the fields `X^i`, without momenta. Let
the coupling of the bulk be `W₀ ⊗ x` for `u < 0` and `W₁ ⊗ x` for `u > 0`, with two superpotentials
`W₀` and `W₁`. On the wall `ℂ^h × ℝ^t` there are fields `Y^a` of any parities and their momenta
`b_a`, and the coupling `E ⊗ y` with

  `E = -∑ b_a R^a + U`.

Here `R^a` and `U` contain the fields `Y` and the restrictions of the fields `X`, with derivatives
along the wall, but no momenta (`DefectData`). Let `𝒬` be the odd derivation which commutes with
the derivatives and has the values `𝒬 X^i = 0`, `𝒬 Y^a = R^a` and `𝒬 b_a = 0` (`wallCharge`). Let
`t ≥ 1`, or let the `R^a` lower a height of the fields `Y` (`DefectData.Lowering`), for example let
them contain only fields of the bulk.

* The vector field on the coupling of the wall is
  `(-1)^(h+t) ([(W₁ - W₀)|_Y] ⊗ x - [𝒬 E] ⊗ y²)`, with the classes modulo total derivatives along
  the wall and constants (`eta_potential`).
* So the couplings define a theory if and only if `[(W₁ - W₀)|_Y] ⊗ x = [𝒬 E] ⊗ y²`
  (`isTheory_iff`). For `x = y²` this means that `y² = 0`, or `𝒬² Y^a = 0` for all `a` and `𝒬 U` is
  `W₁ - W₀` on the wall, up to a total derivative and a constant (`isTheory_square_iff`).
* For any coupling `δ` on the wall without momenta of the bulk the condition is the Maurer–Cartan
  equation `(-1)^(h+t) [(W₁ - W₀)|_Y] ⊗ x + η_Y(0, δ) = 0` of the theory on the wall, with a
  curvature given by `W₁ - W₀` (`isTheory_potential_iff`).
* The coupling of the bulk can have a further term `F ⊗ y`, the same on both sides, for example the
  one of a gauge theory, where every term of `F` has at most one momentum. Then `𝒬` acts on the
  restrictions of the fields of the bulk as the vector field of `F`. The formulas are the same, and
  the couplings on the two sides have to define theories (`eta_wall`, `isTheory_wall_iff`).

**In physics** a theory with a superpotential is a Landau–Ginzburg theory (`Superpotential.lean`),
and the wall is an interface between two such theories. The free fields are the same on both sides.
For `W₀ = 0` the theory for `u < 0` is free. The condition on the coupling of the wall is then the
algebraic condition for a boundary condition of the theory with the superpotential `W₁`. But a
theory on a half space is not considered here. The background in two dimensions, `(h,t) = (0,1)`, is
the work of Kapustin–Li (hep-th/0210296, section 7), Brunner–Herbst–Lerche–Scheuner (hep-th/0305133,
section 2) and Lazaroiu (hep-th/0312286, section 3) on boundary conditions, after a proposal of
Kontsevich, and of Khovanov–Rozansky (hep-th/0404189, section 3.3) and Brunner–Roggenkamp
(arXiv:0707.0922, section 3.3) on interfaces of Landau–Ginzburg theories in terms of matrix
factorizations. For factorizations of `W₁ - W₀` see
`SuperpotentialFactorization.lean` and `LandauGinzburgWall.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.SuperpotentialWall

open Operator TensorProduct Koszul
open Defect.Intrinsic Defect.Intrinsic.Wall
open scoped Classical

variable {β δ : Type} [Fintype β] [Fintype δ] {h t : ℕ} {q : β → Bool} {o : δ → Bool}

section Couplings

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x y : R} (hx : x ∈ P.ideal)
  (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

variable (h t q) in
/-- The free theory of the bulk `ℂ^h × ℝ^(t+1)`: the fields `X^i` with the parities `q i`, and their
momenta. -/
abbrev bulkFields : PairingData (β ⊕ β) (h+0) (t+1) := cotangent (h+0) (t+1) q

variable (h t q o) in
/-- The letters on the wall: the restrictions of the fields of the bulk, the fields `Y^a` with the
parities `o a`, and their momenta. -/
abbrev wallFields : PairingData (Label (β ⊕ β) (δ ⊕ δ) 0) h t := line (bulkFields h t q) o

/-- The coupling `W ⊗ x` of the bulk. -/
abbrev bulkCoupling {W : Alg (bulkFields h t q).odd (h+0)}
    (p : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W) :
    (bulkFields h t q).SpaceAt P (h+0+(t+1)) :=
  (bulkFields h t q).coupling P p hx hx'

/-- The coupling `W ⊗ y²` of the bulk. -/
abbrev squareCoupling {W : Alg (bulkFields h t q).odd (h+0)}
    (p : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W) :
    (bulkFields h t q).SpaceAt P (h+0+(t+1)) :=
  bulkCoupling (x := y * y) (P.ideal.mul_mem_left y hy) (by rw [map_mul, hy']) p

/-- The coupling `E ⊗ y` on the wall. -/
abbrev wallCoupling {E : Alg (wallFields h t q o).odd h}
    (p : Homogeneous (wallFields h t q o).odd (h+t) E) :
    FiniteCoupling (bulkFields h t q) (cotangent h t o) P :=
  .ofSmall ((wallFields h t q o).coupling P p hy hy')

omit [Fintype β] in
/-- The fields `X^i` are not paired with each other. -/
theorem fields_unpaired : ∀ i ∈ Set.range (Sum.inl : β → β ⊕ β),
    ∀ j ∈ Set.range (Sum.inl : β → β ⊕ β), (bulkFields h t q).pair i j = 0 := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rfl

omit [Fintype β] in
theorem bulk_compatible : (bulkFields h t q).fields.Compatible :=
  cotangent_compatible (h+0) (t+1) q

omit [Fintype β] in
/-- For a superpotential the vector field in the bulk is zero. -/
theorem bulkEta_potential {W : Alg (bulkFields h t q).odd (h+0)} (hW : W ∈ baseJets (h+0) (t+1) q)
    (p : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W) :
    bulkEta bulk_compatible (Defect.dim_pos one_pos) (bulkCoupling hx hx' p) = 0 :=
  bulkEta_unpaired bulk_compatible fields_unpaired
    (density_mem (bulkFields h t q) p (adjoin_wordSpan _ _ hW) hx)

end Couplings

section Common

variable (D : DefectData (bulkFields h t q) o (Set.range Sum.inl))
  {W₀ W₁ F : Alg (bulkFields h t q).odd (h+0)} (hW₀ : W₀ ∈ baseJets (h+0) (t+1) q)
  (hW₁ : W₁ ∈ baseJets (h+0) (t+1) q) (p₀ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₀)
  (p₁ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₁)
  (hF : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) F)
  (hF' : F ∈ wordSpan (bulkFields h t q).odd fun n a => ∀ i j : Fin n, (a i).isRight = true →
    (a j).isRight = true → i = j) (hd : 0 < h+t) (ht : 1 ≤ t ∨ D.Lowering)
  {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x y : R} (hx : x ∈ P.ideal)
  (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

include hW₀ hW₁ hF' ht

/-- **The vector field on the coupling of the wall**, for the couplings `F ⊗ y + W₀ ⊗ x` for `u < 0`
and `F ⊗ y + W₁ ⊗ x` for `u > 0` of the bulk and `E ⊗ y` on the wall. Every term of `F` has at most
one momentum. The vector field is `(-1)^(h+t) ([(W₁ - W₀)|_Y] ⊗ x - [𝒬 E] ⊗ y²)`, where `𝒬` acts on
the restrictions of the fields of the bulk as the vector field of `F`, and `𝒬 Y^a = R^a`. -/
theorem eta_wall : (Wall.eta hd (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₀)
    (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₁)
      (wallCoupling hy hy' (D.density_parity hd))).val = (-1 : ℂ)^(h+t) •
      ((wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) ⊗ₜ[ℂ] x -
        (wallFields h t q o).localClass (D.charge one_pos hF D.density) ⊗ₜ[ℂ] (y * y)) := by
  have hA : (cotangent h t o).fields.Compatible := cotangent_compatible h t o
  have hS (i : β ⊕ β) (hi : i ∉ Set.range Sum.inl) : i.isRight = true := by
    rcases i with i | i
    exacts [absurd ⟨i, rfl⟩ hi, rfl]
  have hE' : D.density ∈ wordSpan (wallFields h t q o).odd fun n a =>
      ∀ (i : Fin n) c, a i = .inl c → c.1 ∈ Set.range Sum.inl :=
    wordSpan_mono _ (fun _ _ h => h.2) D.density_word
  have hE : ((wallFields h t q o).coupling P (D.density_parity hd) hy hy').val ∈
      smallSpan (wallFields h t q o) P {x | ∀ a c, x.label a = .inl c → c.1 ∈ Set.range Sum.inl} :=
    density_mem (wallFields h t q o) (D.density_parity hd) hE' hy
  have e1 := eta_density bulk_compatible hA hd fields_unpaired hF
    (wordSpan_mono _ (fun _ a h i j hi hj => h i j (hS _ hi) (hS _ hj)) hF') p₀
      (adjoin_wordSpan _ _ hW₀) p₁ (adjoin_wordSpan _ _ hW₁) hx hx' hy hy' (lettersFrom_small hE)
  have hm : TreeCoupled (bulkFields h t q) F (Set.range Sum.inl) :=
    .inr ⟨fun i => i.isRight = true, cotangent_ends, hF', fun i ⟨a, ha⟩ => ha ▸ Bool.false_ne_true⟩
  have e2 := D.eta_momentum P hy hy' hd one_pos hF bulk_compatible hm ht
  rw [FiniteCoupling.eta_ofSmall hA hd one_pos, e2] at e1
  rw [e1, show h+0+(t+1) = h+t+1 by omega, pow_succ]
  module

/-- **Walls between two superpotentials, with a further term `F` in the bulk.** The couplings
`F ⊗ y + W₀ ⊗ x` for `u < 0`, `F ⊗ y + W₁ ⊗ x` for `u > 0` and `E ⊗ y` on the wall define a theory
if and only if the two couplings of the bulk do and `[(W₁ - W₀)|_Y] ⊗ x = [𝒬 E] ⊗ y²`. -/
theorem isTheory_wall_iff : Wall.IsTheory (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₀)
    (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₁)
      (wallCoupling hy hy' (D.density_parity hd)) ↔
    bulkEta bulk_compatible (Defect.dim_pos one_pos)
        (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₀) = 0 ∧
      bulkEta bulk_compatible (Defect.dim_pos one_pos)
        (bulkCoupling hy hy' hF + bulkCoupling hx hx' p₁) = 0 ∧
      (wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) ⊗ₜ[ℂ] x =
        (wallFields h t q o).localClass (D.charge one_pos hF D.density) ⊗ₜ[ℂ] (y * y) := by
  rw [Wall.isTheory_iff bulk_compatible (cotangent_compatible h t o) hd,
    ← sub_eq_zero (a := _ ⊗ₜ[ℂ] x)]
  have h1 := eta_wall D hW₀ hW₁ p₀ p₁ hF hF' hd ht hx hx' hy hy'
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h2 => ?_, fun h2 =>
    Subtype.ext (h1.trans ?_)⟩
  · rw [h2] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · rw [h2, smul_zero]
    rfl

end Common

section Charge

variable (D : DefectData (bulkFields h t q) o (Set.range Sum.inl))
  {V : Alg (bulkFields h t q).odd (h+0)}

/-- **The charge of the coupling on the wall**: the odd derivation which commutes with the
derivatives along the wall and has the values `𝒬 X^i = 0`, `𝒬 Y^a = R^a` and `𝒬 b_a = 0`. -/
def wallCharge : Alg (wallFields h t q o).odd h →ₗ[ℂ] Alg (wallFields h t q o).odd h :=
  D.charge (F := 0) one_pos Homogeneous.zero

omit [Fintype δ] in
theorem wallCharge_mul (x y : Alg (wallFields h t q o).odd h) :
    wallCharge D (x * y) = wallCharge D x * y + twist _ 1 x * wallCharge D y :=
  D.charge_mul _ _ _ _

omit [Fintype δ] in
theorem wallCharge_field (a : δ) : wallCharge D (jet _ (.inr (.inl a)) 0) = D.R a :=
  (D.charge_field _ _ a 0).trans (iterD_zero _ _)

omit [Fintype δ] in
/-- The charge of the restriction of an operator of the bulk is zero. -/
theorem wallCharge_restrict (x : Alg (bulkFields h t q).odd (h+0)) :
    wallCharge D (restrictOp _ (cotangent h t o) x) = 0 := by
  induction x using Operator.induction with
  | c z =>
    rw [AlgHom.commutes]
    exact D.charge_scalar _ _ z
  | j i p =>
    rw [restrictOp_jet]
    have h1 : (bulkFields h t q).fieldVariation 0 i = 0 := by simp [PairingData.fieldVariation]
    exact (D.charge_bulk _ _ _ _).trans
      ((congrArg _ ((congrArg _ h1).trans (map_zero _))).trans (map_zero _))
  | mul x y hx hy =>
    rw [map_mul, wallCharge_mul, hx, hy, zero_mul, mul_zero]
    exact add_zero _
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact add_zero _

/-- If `𝒬² Y^a = 0` for all `a`, the charge of the density is the one of `U`. -/
theorem wallCharge_density (h0 : ∀ a, wallCharge D (D.R a) = 0) :
    wallCharge D D.density = wallCharge D D.U := by
  refine (D.charge_density (F := 0) one_pos Homogeneous.zero).trans ?_
  rw [Finset.sum_eq_zero fun a _ => ?_]
  · exact zero_add _
  · rw [show D.charge _ _ (D.R a) = _ from h0 a, smul_zero, mul_zero]

/-- Let `V` be a superpotential. `𝒬 E = V` on the wall, up to a total derivative and a constant, if
and only if `𝒬² Y^a = 0` for all `a` and `𝒬 U = V` on the wall, up to a total derivative and a
constant. -/
theorem charge_class_iff (hV : V ∈ baseJets (h+0) (t+1) q) :
    (wallFields h t q o).localClass (wallCharge D D.density) =
        (wallFields h t q o).localClass (restrictOp _ _ V) ↔
      (∀ a, wallCharge D (D.R a) = 0) ∧ (wallFields h t q o).localClass (wallCharge D D.U) =
        (wallFields h t q o).localClass (restrictOp _ _ V) := by
  have h1 := D.charge_density (F := 0) one_pos Homogeneous.zero
  refine ⟨fun h2 => ?_, fun h2 => by rw [wallCharge_density D h2.1, h2.2]⟩
  have h0 (a : δ) : wallCharge D (D.R a) = 0 := by
    have h3 : (wallFields h t q o).localClass (wallCharge D D.density - restrictOp _ _ V) = 0 := by
      rw [map_sub, h2, sub_self]
    have h4 := (wallFields h t q o).euler_class (.inr (.inr a)) h3
    rw [show wallCharge D D.density = _ from h1, add_sub_assoc] at h4
    have h5 := (euler_linear (fun a => Subalgebra.smul_mem _
      (D.charge_base (F := 0) one_pos Homogeneous.zero (D.baseR a)) _)
        (sub_mem (D.charge_base (F := 0) one_pos Homogeneous.zero D.baseU)
          (defectBase_mono (Set.subset_univ _) (restrictOp_mem hV))) a).symm.trans h4
    exact (smul_eq_zero.mp h5).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  exact ⟨h0, by rwa [wallCharge_density D h0] at h2⟩

end Charge

section Theory

variable (D : DefectData (bulkFields h t q) o (Set.range Sum.inl))
  {W₀ W₁ : Alg (bulkFields h t q).odd (h+0)} (hW₀ : W₀ ∈ baseJets (h+0) (t+1) q)
  (hW₁ : W₁ ∈ baseJets (h+0) (t+1) q) (p₀ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₀)
  (p₁ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₁) (hd : 0 < h+t)
  (ht : 1 ≤ t ∨ D.Lowering) {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x y : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

omit [Fintype β] in
/-- The coupling of the bulk with the density zero. -/
theorem bulkCoupling_zero :
    bulkCoupling (h := h) (t := t) (q := q) hy hy' Homogeneous.zero = 0 :=
  Subtype.ext ((congrArg (· ⊗ₜ[ℂ] y) (map_zero _)).trans (zero_tmul _ _))

include hW₀ hW₁

omit [Fintype β] [Fintype δ] in
/-- **Any coupling on a wall between two superpotentials.** Let `δ` be a coupling on the wall
without momenta of the bulk. It can have a finite part as in statement D12. The couplings `W₀ ⊗ x`
for `u < 0`, `W₁ ⊗ x` for `u > 0` and `δ` define a theory if and only if
`(-1)^(h+t) [(W₁ - W₀)|_Y] ⊗ x + η_Y(0, δ) = 0`, where `η_Y(0, δ)` is the vector field of the theory
on the wall alone. -/
theorem isTheory_potential_iff {δ' : FiniteCoupling (bulkFields h t q) (cotangent h t o) P}
    (hδ : LettersFrom (Set.range Sum.inl) δ') :
    Wall.IsTheory (bulkCoupling hx hx' p₀) (bulkCoupling hx hx' p₁) δ' ↔
      (-1 : ℂ)^(h+t) • (wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) ⊗ₜ[ℂ] x +
        (FiniteCoupling.eta hd one_pos 0 δ').val = 0 :=
  isTheory_density bulk_compatible (cotangent_compatible h t o) hd fields_unpaired p₀
    (adjoin_wordSpan _ _ hW₀) p₁ (adjoin_wordSpan _ _ hW₁) hx hx' hδ

include ht

/-- **The vector field on the coupling of a wall between two superpotentials**, for the couplings
`W₀ ⊗ x` for `u < 0`, `W₁ ⊗ x` for `u > 0` and `E ⊗ y` on the wall. It is
`(-1)^(h+t) ([(W₁ - W₀)|_Y] ⊗ x - [𝒬 E] ⊗ y²)`. -/
theorem eta_potential : (Wall.eta hd (bulkCoupling hx hx' p₀) (bulkCoupling hx hx' p₁)
    (wallCoupling hy hy' (D.density_parity hd))).val = (-1 : ℂ)^(h+t) •
      ((wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) ⊗ₜ[ℂ] x -
        (wallFields h t q o).localClass (wallCharge D D.density) ⊗ₜ[ℂ] (y * y)) := by
  have h2 := eta_wall D hW₀ hW₁ p₀ p₁ Homogeneous.zero (zero_mem _) hd ht hx hx' hy hy'
  rwa [bulkCoupling_zero, zero_add, zero_add] at h2

/-- **Walls between two superpotentials.** The couplings `W₀ ⊗ x` for `u < 0`, `W₁ ⊗ x` for `u > 0`
and `E ⊗ y` on the wall define a theory if and only if `[(W₁ - W₀)|_Y] ⊗ x = [𝒬 E] ⊗ y²`, with the
classes modulo total derivatives along the wall and constants. -/
theorem isTheory_iff : Wall.IsTheory (bulkCoupling hx hx' p₀) (bulkCoupling hx hx' p₁)
    (wallCoupling hy hy' (D.density_parity hd)) ↔
      (wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) ⊗ₜ[ℂ] x =
        (wallFields h t q o).localClass (wallCharge D D.density) ⊗ₜ[ℂ] (y * y) := by
  have h2 := isTheory_wall_iff D hW₀ hW₁ p₀ p₁ Homogeneous.zero (zero_mem _) hd ht hx hx' hy hy'
  rw [bulkCoupling_zero, zero_add, zero_add] at h2
  exact h2.trans ((and_iff_right (bulkEta_potential hx hx' hW₀ p₀)).trans
    (and_iff_right (bulkEta_potential hx hx' hW₁ p₁)))

/-- **Walls between two superpotentials, with one parameter.** The couplings `W₀ ⊗ y²` for `u < 0`,
`W₁ ⊗ y²` for `u > 0` and `E ⊗ y` on the wall define a theory if and only if `y² = 0`, or
`𝒬² Y^a = 0` for all `a` and `𝒬 U = W₁ - W₀` on the wall, up to a total derivative and a
constant. -/
theorem isTheory_square_iff : Wall.IsTheory (squareCoupling hy hy' p₀) (squareCoupling hy hy' p₁)
    (wallCoupling hy hy' (D.density_parity hd)) ↔ y * y = 0 ∨
      (∀ a, wallCharge D (D.R a) = 0) ∧ (wallFields h t q o).localClass (wallCharge D D.U) =
        (wallFields h t q o).localClass (restrictOp _ _ (W₁ - W₀)) := by
  rw [isTheory_iff D hW₀ hW₁ p₀ p₁ hd ht _ _ hy hy', ← charge_class_iff D (sub_mem hW₁ hW₀)]
  constructor
  · refine fun h1 => or_iff_not_imp_left.mpr fun h2 => ?_
    refine (sub_eq_zero.mp (Operator.PairingData.zero_of_tmul h2 ?_)).symm
    rw [sub_tmul, h1, sub_self]
  · rintro (h1 | h1)
    · rw [h1, tmul_zero, tmul_zero]
    · rw [h1]

end Theory

end HTProof.Pairing.Examples.SuperpotentialWall
end
