module

public import HTProof.Fields.Cotangent
public import HTProof.Fields.ScaledPairing
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Densities which define theories

Layer D, statement D6 of `SPEC.md`. A density `F` defines a theory (`PairingData.Consistent`) if
for every parameter algebra and every even parameter `r` of its ideal the coupling `F ⊗ r` is a
zero of eta. Then it is a zero of eta for every multiple of the loop parameter as well
(`Consistent.eta_loop`). The heat-kernel consequences are in
`HTProof.Bulk`. The algebras
`ℂ[r, ħ]/(r, ħ)^N` are examples of parameter algebras (`Parameters.truncated`).

So a theory here is a perturbative theory on flat `ℝ^T × ℂ^H` around zero fields, formal in `r` and
`ħ`, with complex fields which have a parity but no integer degree. Constants in eta are dropped.
Levels and charges are arbitrary complex numbers. The quantization of levels and global anomalies,
such as the parity anomaly in three dimensions (Aharony–Hanany–Intriligator–Seiberg–Strassler,
hep-th/9703110, section 2.4), are not visible, and on curved spaces there can be further conditions.

A density which defines a theory solves the classical master equation, in every dimension
(`Consistent.classical`). With at least two topological directions this is also sufficient
(`consistent_iff_classical`), by the non-renormalization theorem of Gaiotto–Kulp–Wu (see
`Universal/GraphLoopVanish.lean`). In Costello's formalism this is Theorem 3.27 of Wang–Williams,
arXiv:2407.08667v3.

The rest of the file has the algebra used by all examples: sums of products of anticommuting
elements with symmetric coefficients or with the Jacobi identity vanish, and derivations of
polynomials in central elements.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct
open scoped Classical

namespace Parameters

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- A commutative algebra with a nilpotent ideal and any loop parameter, without odd elements. -/
def commutative (I : Ideal R) (b : ℕ) (hI : I ^ b = ⊥) (h : R) : Parameters R where
  parity := AlgHom.id ℂ R
  invol _ := rfl
  graded {p q x y} hx hy := by
    have hx' : x = (-1 : ℂ) ^ p • x := hx
    rcases Nat.even_or_odd p with hp | hp
    · rw [interchange, (hp.mul_right q).neg_one_pow, one_smul, mul_comm]
    · rw [hp.neg_one_pow, neg_one_smul] at hx'
      have h0 : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hx']
        exact neg_add_cancel x
      rw [(smul_eq_zero.mp h0).resolve_left (by norm_num), zero_mul, mul_zero, smul_zero]
  ideal := I
  stable _ hx := hx
  bound := b
  nil := hI
  hbar := h
  central x := mul_comm h x
  even := rfl

/-- The algebra `ℂ[r, ħ]/(r, ħ)^N`. -/
abbrev Truncated (N : ℕ) : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ (MvPolynomial.idealOfVars (Fin 2) ℂ) ^ N

/-- The parameter algebra `ℂ[r, ħ]/(r, ħ)^N`. For all `N` together these are the formal power
series in `r` and `ħ`. -/
def truncated (N : ℕ) : Parameters (Truncated N) :=
  commutative ((MvPolynomial.idealOfVars (Fin 2) ℂ).map (Ideal.Quotient.mk _)) N
    (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) (Ideal.Quotient.mk _ (MvPolynomial.X 1))

/-- The parameter `r` of `ℂ[r, ħ]/(r, ħ)^N`. -/
def coupling (N : ℕ) : Truncated N := Ideal.Quotient.mk _ (MvPolynomial.X 0)

theorem coupling_mem (N : ℕ) : coupling N ∈ (truncated N).ideal :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)

/-- For `N ≥ 3` the square of `r` is not zero, so the terms of order two in eta are visible. -/
theorem coupling_sq (N : ℕ) (hN : 3 ≤ N) : coupling N * coupling N ≠ 0 := by
  rw [coupling, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, ← sq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, Finsupp.degree_single]
  omega

end Parameters

namespace Operator.PairingData

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

/-- The density `F` defines a perturbative theory: over every parameter algebra the coupling
`F ⊗ r` is a zero of eta, for every even `r` in the ideal. -/
def Consistent (F : Alg G.odd H) : Prop :=
  ∃ (hd : 0 < H + T) (hG : G.fields.Compatible) (hF : Homogeneous G.odd (H + T) F),
    ∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (r : R) (hr : r ∈ P.ideal)
      (he : P.parity r = r), G.eta hd hG P (G.coupling P hF hr he) = 0

namespace Consistent

variable {G} {F : Alg G.odd H} (h : G.Consistent F)

include h

theorem pos : 0 < H + T := h.choose
theorem compatible : G.fields.Compatible := h.choose_spec.choose
theorem homogeneous : Homogeneous G.odd (H + T) F := h.choose_spec.choose_spec.choose

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal)
  (he : P.parity r = r)

theorem eta : G.eta h.pos h.compatible P (G.coupling P h.homogeneous hr he) = 0 :=
  h.choose_spec.choose_spec.choose_spec R P r hr he

/-- The hypothesis of `PairingData.existence`, for any multiple of the loop parameter. -/
theorem eta_loop (s : ℂ) :
    G.eta h.pos h.compatible (P.withLoop s) (G.coupling P h.homogeneous hr he) = 0 :=
  h.eta (P.withLoop s) hr he

end Consistent

/-- A solution of the classical master equation defines a theory, if there are at least two
topological directions. -/
theorem consistent_of_classical [Fintype ι] (hT : 2 ≤ T) (hG : G.fields.Compatible)
    {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) (h : G.selfBracket F = 0) :
    G.Consistent F :=
  ⟨by omega, hG, hF, fun _ _ _ P _ hr he => G.eta_zero_of_classical _ hG P (G.treeKind_two hT _) hF
    (mem_wordSpan G.odd F) h hr he⟩

/-- An interaction vanishes if its product with `r²` vanishes over `ℂ[r, ħ]/(r, ħ)^3`. -/
theorem class_zero_of_tmul {c : ℂ} (hc : c ≠ 0) {x : In G.odd H}
    (h : c • x ⊗ₜ[ℂ] (Parameters.coupling 3 * Parameters.coupling 3) = 0) : x = 0 := by
  have h1 := (smul_eq_zero.mp h).resolve_left hc
  have h2 : ¬∀ f : Module.Dual ℂ (Parameters.Truncated 3),
      f (Parameters.coupling 3 * Parameters.coupling 3) = 0 := fun h' =>
    Parameters.coupling_sq 3 le_rfl ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp h')
  push Not at h2
  obtain ⟨f, hf⟩ := h2
  have h3 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h1
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h3
  exact (smul_eq_zero.mp h3).resolve_left hf

/-- **Every density which defines a theory solves the classical master equation**, in every
dimension. This is the case of the loop parameter zero. -/
theorem Consistent.classical [Fintype ι] {G : PairingData ι H T} {F : Alg G.odd H}
    (h : G.Consistent F) : G.selfBracket F = 0 := by
  let P := (Parameters.truncated 3).withLoop 0
  have h1 := congrArg Subtype.val (h.eta P (Parameters.coupling_mem 3) rfl)
  exact G.class_zero_of_tmul (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    ((G.eta_classical_limit h.pos h.compatible P (zero_smul _ _) h.homogeneous
      (Parameters.coupling_mem 3) rfl).symm.trans h1)

/-- With at least two topological directions a density defines a theory if and only if it solves
the classical master equation. -/
theorem consistent_iff_classical [Fintype ι] (hT : 2 ≤ T) (hG : G.fields.Compatible)
    {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) :
    G.Consistent F ↔ G.selfBracket F = 0 :=
  ⟨fun h => h.classical, G.consistent_of_classical hT hG hF⟩

end Operator.PairingData

namespace Operator.MomentumData

variable {κ : Type} [Fintype κ] {H T : ℕ} {o : κ → Bool} (D : MomentumData H T o)

/-- `𝒬² = 0` and `𝒬 W` a total derivative give a theory if there is a topological direction. -/
theorem consistent (hT : 1 ≤ T) (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).Consistent D.density :=
  ⟨Nat.add_pos_right H hT, cotangent_compatible H T o,
    D.density_parity (Nat.add_pos_right H hT),
    fun _ _ _ P _ hr he => D.eta_momentum_zero hT P hr he hQ hW⟩

/-- For a theory which is linear in the momenta `𝒬 F` is a total derivative, up to a constant, in
every dimension. -/
theorem classical (h : (cotangent H T o).Consistent D.density) :
    (cotangent H T o).localClass (D.charge D.density) = 0 :=
  (smul_eq_zero.mp ((D.selfBracket_density h.pos).symm.trans h.classical)).resolve_left
    two_ne_zero

/-- With a topological direction a density which is linear in the momenta defines a theory if and
only if `𝒬 F` is a total derivative, up to a constant. -/
theorem consistent_iff (hT : 1 ≤ T) : (cotangent H T o).Consistent D.density ↔
    (cotangent H T o).localClass (D.charge D.density) = 0 := by
  refine ⟨D.classical, ?_⟩
  refine fun h => ⟨Nat.add_pos_right H hT, cotangent_compatible H T o,
    D.density_parity (Nat.add_pos_right H hT), fun _ _ _ P _ hr he => Subtype.ext ?_⟩
  refine (D.eta_momentum hT P hr he).trans ?_
  rw [h, zero_tmul, smul_zero]
  rfl

/-- The same in any dimension, if the characteristics lower a height. -/
theorem consistent_lowering (hd : 0 < H + T) (ht : κ → ℕ) (h : D.Lowering ht)
    (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).Consistent D.density :=
  ⟨hd, cotangent_compatible H T o, D.density_parity hd,
    fun _ _ _ P _ hr he => D.eta_lowering_zero ht hd P hr he h hQ hW⟩

end Operator.MomentumData

section Anticommuting

variable {A α : Type*} [Ring A] [Algebra ℂ A] [Fintype α] (c : α → A)
  (hc : ∀ a b, c a * c b = -(c b * c a))

include hc

/-- Two anticommuting elements with symmetric coefficients. -/
theorem sum_symmetric (y : α → α → A) (hy : ∀ a b, y a b = y b a) :
    ∑ a, ∑ b, c a * c b * y a b = 0 := by
  have h : ∑ a, ∑ b, c a * c b * y a b = -∑ a, ∑ b, c a * c b * y a b := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hc b a, hy b a, neg_mul]
  have h2 : (2 : ℂ) • ∑ a, ∑ b, c a * c b * y a b = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Three anticommuting elements with coefficients which satisfy the Jacobi identity. -/
theorem sum_jacobi (y : α → α → α → A) (hy : ∀ a b d, y a b d + y b d a + y d a b = 0) :
    ∑ a, ∑ b, ∑ d, c a * c b * c d * y a b d = 0 := by
  have hcyc (a b d : α) : c b * c d * c a = c a * c b * c d := by
    rw [mul_assoc, hc d a, mul_neg, ← mul_assoc, hc b a, neg_mul, neg_neg]
  have h1 : ∑ a, ∑ b, ∑ d, c a * c b * c d * y b d a = ∑ a, ∑ b, ∑ d, c a * c b * c d * y a b d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← hcyc a b d, ← hcyc b d a]
  have h2 : ∑ a, ∑ b, ∑ d, c a * c b * c d * y d a b = ∑ a, ∑ b, ∑ d, c a * c b * c d * y a b d := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [hcyc d a b]
  have h : (3 : ℂ) • ∑ a, ∑ b, ∑ d, c a * c b * c d * y a b d = 0 := by
    have h3 : ∑ a, ∑ b, ∑ d, c a * c b * c d * (y a b d + y b d a + y d a b) = 0 := by
      simp only [hy, mul_zero, Finset.sum_const_zero]
    simp only [mul_add, Finset.sum_add_distrib, h1, h2] at h3
    rw [← h3, show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end Anticommuting

section CentralPolynomials

open MvPolynomial

variable {A β : Type*} [Ring A] [Algebra ℂ A] (x : β → A)
  (hx : ∀ i j, x i * x j = x j * x i)

include hx in
theorem adjoin_commute (a b : Algebra.adjoin ℂ (Set.range x)) : a * b = b * a := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := Set.range x)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hx i j)
  exact mul_comm' a b

/-- The value of a polynomial at commuting elements of a noncommutative algebra. -/
def centralEval : MvPolynomial β ℂ →ₐ[ℂ] A :=
  letI : CommRing (Algebra.adjoin ℂ (Set.range x)) :=
    { (Algebra.adjoin ℂ (Set.range x)).toRing with mul_comm := adjoin_commute x hx }
  (Algebra.adjoin ℂ (Set.range x)).val.comp
    (aeval fun i => (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range x)))

theorem centralEval_X (i : β) : centralEval x hx (X i) = x i := by
  let _ : CommRing (Algebra.adjoin ℂ (Set.range x)) :=
    { (Algebra.adjoin ℂ (Set.range x)).toRing with mul_comm := adjoin_commute x hx }
  change ((aeval fun i => (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
    Algebra.adjoin ℂ (Set.range x))) (X i) : Algebra.adjoin ℂ (Set.range x)).val = x i
  rw [aeval_X]

theorem centralEval_mem (P : MvPolynomial β ℂ) :
    centralEval x hx P ∈ Algebra.adjoin ℂ (Set.range x) := Subtype.prop _

variable (δ : A →ₗ[ℂ] A) (σ : A →ₐ[ℂ] A) (hδ : ∀ a b, δ (a * b) = δ a * b + σ a * δ b)
  (h1 : ∀ z : ℂ, δ (algebraMap ℂ A z) = 0) (hσ : ∀ i, σ (x i) = x i)

include hσ in
theorem fixed_centralEval (P : MvPolynomial β ℂ) : σ (centralEval x hx P) = centralEval x hx P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, hP, centralEval_X, hσ]

include hδ h1 hσ in
/-- A twisted derivation which fixes the letters differentiates polynomials, if its values commute
with the letters. -/
theorem derivation_centralEval [Fintype β] (hc : ∀ i j, x i * δ (x j) = δ (x j) * x i)
    (P : MvPolynomial β ℂ) :
    δ (centralEval x hx P) = ∑ i, δ (x i) * centralEval x hx (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, h1]
    simp [algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
    have hc' (Q : MvPolynomial β ℂ) (j : β) :
        centralEval x hx Q * δ (x j) = δ (x j) * centralEval x hx Q := by
      induction Q using MvPolynomial.induction_on with
      | C a => rw [← algebraMap_eq, AlgHom.commutes, Algebra.commutes]
      | add Q Q' h h' => rw [map_add, add_mul, mul_add, h, h']
      | mul_X Q k h => rw [map_mul, centralEval_X, mul_assoc, hc, ← mul_assoc, h, mul_assoc]
    have hd (j : β) : centralEval x hx (pderiv j (P * X i)) =
        centralEval x hx (pderiv j P) * x i + if i = j then centralEval x hx P else 0 := by
      rw [pderiv_mul, map_add, map_mul, centralEval_X, pderiv_X]
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [map_mul, hδ, hP, centralEval_X, fixed_centralEval x hx σ hσ, hc' P i, Finset.sum_mul]
    simp only [hd, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_assoc]

end CentralPolynomials

end HTProof.Pairing
end
