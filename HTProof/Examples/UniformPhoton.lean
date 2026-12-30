module

public import HTProof.Examples.Quivers.Curve
public import HTProof.Uniform.MesonWords
public import HTProof.Uniform.SingletEta

/-!
# An abelian gauge field and matrices on `ℂ`, for all `N` at once

Layer D, an example for M8 of `SPEC.md`, section 8. Let `H = 1` and `T = 0`. The ghost `s` of a gauge field of `𝔲(1)`
is an odd field without indices. The matter field `X` is an even `N × N` matrix of the charge one. There are also the
momenta `b_s` and `b_X`. With an even parameter `x` in the ideal the uniform coupling is

  `[s] [b_X X] ⊗ x`   (`coupling`),

a product of two words. Its value is `κ x s tr (b_X X)`, the density of the gauge theory of `𝔲(1)` with `N²` fields of
the charge one (`value_coupling`). The vector field at this coupling is

  `η^o_∞ = -½ [∂s] [s] ⊗ ν² x²`   (`photon_uniform`).

It comes from one loop of the matter field. The matter field has two index lines, and `s` has none. So the loop has two
closed index lines, and the value is `-½ κ⁴ N² ∂s s x²` (`value_photon`). This is the first order in `ħ = κ²` for the
coupling `κ x`. If `x² ≠ 0`, the vector field is not zero (`photon_uniform_ne_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Photon

open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Examples.GaugeTheory (parity ghost matter antighost antimatter density even_central matter_even)
open Pairing.Examples.HolomorphicGauge (loopClass traceDifference loopClass_det ghostDet anomalySign)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (sizes)
open Quiver (free free_compatible ghostLetter gradientLetter fieldLetter fieldMomentumLetter wordsClass units_repr)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The gauge theory of `𝔲(1)` with fields of the charge one -/

/-- **The charge one.** The complex numbers act on the matrices by multiples. -/
@[reducible] def charge (K : Type) : LieRingModule ℂ (Matrix K K ℂ) := LieRingModule.ofAssociativeModule

attribute [local instance] charge

theorem charge_module (K : Type) : LieModule ℂ ℂ (Matrix K K ℂ) := LieModule.ofAssociativeModule

attribute [local instance] charge_module

section Charge

variable (K : Type) [Fintype K]

/-- The matrix units. -/
abbrev units : Module.Basis (K × K) ℂ (Matrix K K ℂ) := Matrix.stdBasis ℂ K K

/-- **The trace form.** The complex numbers act on the matrices by multiples. So the trace form is `N² x y`, and there
is no trace of the adjoint representation. -/
theorem trace_charge (x : Fin 2 → ℂ) : traceDifference (Matrix K K ℂ) x = (Fintype.card K : ℂ) ^ 2 * (x 0 * x 1) := by
  have h : (List.ofFn fun k => LieModule.toEnd ℂ ℂ (Matrix K K ℂ) (x k)).prod = (x 0 * x 1) • LinearMap.id := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    refine LinearMap.ext fun v => ?_
    change x 0 • x 1 • v = (x 0 * x 1) • v
    rw [mul_smul]
  have h' : (List.ofFn fun k => LieAlgebra.ad ℂ ℂ (x k)).prod = 0 := by
    rw [List.ofFn_succ, List.prod_cons]
    refine LinearMap.ext fun v => ?_
    change x 0 * _ - _ * x 0 = 0
    rw [mul_comm, sub_self]
  rw [traceDifference, h, h', map_zero, sub_zero, map_smul, LinearMap.trace_id, Module.finrank_matrix,
    Module.finrank_self, smul_eq_mul]
  push_cast
  ring

/-- The free theory of the entries: the ghost `s`, the matter fields `X^(p, p')` and their momenta. -/
abbrev freeEntries : PairingData ((Unit ⊕ K × K) ⊕ (Unit ⊕ K × K)) 1 0 := cotangent 1 0 (parity Unit (K × K))

/-- The matrix of the matter field. -/
def fieldMatrix : Matrix K K (Alg (freeEntries K).odd 1) := .of fun p p' => matter (p, p')

/-- The matrix of the momenta of the matter field. The entry `(p, p')` is the momentum of `X^(p', p)`. -/
def momentumMatrix : Matrix K K (Alg (freeEntries K).odd 1) := .of fun p p' => antimatter (p', p)

/-- **The density of the gauge theory** is `s tr (b_X X)`. -/
theorem density_eq : density (H := 1) (T := 0) (Module.Basis.singleton Unit ℂ) (units K) 0 =
    ghost () * (momentumMatrix K * fieldMatrix K).trace := by
  let Y := Alg (freeEntries K).odd 1
  have h1 (p q : Unit) : (Module.Basis.singleton Unit ℂ).repr ⁅Module.Basis.singleton Unit ℂ p,
      Module.Basis.singleton Unit ℂ q⁆ () = 0 := by
    rw [Module.Basis.singleton_repr, Ring.lie_def, mul_comm, sub_self]
  have h2 (i j : K × K) : (units K).repr ⁅Module.Basis.singleton Unit ℂ (), units K j⁆ i = if j = i then 1 else 0 := by
    rw [Module.Basis.singleton_apply]
    change (units K).repr ((1 : ℂ) • units K j) i = _
    rw [one_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have h3 (i : K × K) : (antimatter i * (ghost () * matter i) : Y) = ghost () * (antimatter i * matter i) := by
    have h4 : (ghost () * antimatter i : Y) = antimatter i * ghost () :=
      (even_central (k := 0) ⟨0, rfl⟩ (homogeneous_jet (freeEntries K).odd (.inr (.inr i)) 0) (ghost () : Y)).trans
        (one_smul ℂ _)
    rw [← mul_assoc, ← h4, mul_assoc]
  have h5 : (momentumMatrix K * fieldMatrix K).trace = ∑ i : K × K, (antimatter i * matter i : Y) := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun p _ => Matrix.mul_apply ..
  rw [density, h5, Finset.mul_sum, add_zero, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  refine (congrArg₂ (· + ·) (?_ : _ = (0 : Y)) (Finset.sum_congr rfl fun i _ => ?_)).trans (zero_add _)
  · exact (congrArg (fun y : Y => antighost () * (2 : ℂ)⁻¹ • y) ((congrArg (· • _) (h1 _ _)).trans
      (zero_smul ℂ _))).trans (by rw [smul_zero, mul_zero])
  · rw [← h3, Fintype.sum_unique]
    refine congrArg (antimatter i * ·) ?_
    refine (Finset.sum_congr rfl fun j _ => congrArg (· • _) (h2 i j)).trans ?_
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The anomaly at one loop** for the entries of the matrices. -/
theorem loopClass_eq : loopClass 1 (Module.Basis.singleton Unit ℂ) (units K) = -((Fintype.card K : ℂ) ^ 2 •
    (freeEntries K).localClass ((derivatives (freeEntries K).odd 1).D 0 (ghost ()) * ghost ())) := by
  have h1 (a : Fin 2 → Unit) : (ghostDet a : In (freeEntries K).odd 1) =
      (freeEntries K).localClass ((derivatives (freeEntries K).odd 1).D 0 (ghost ()) * ghost ()) := by
    refine congrArg (freeEntries K).localClass ?_
    rw [gradientDet, Fintype.sum_unique]
    simp [orderedProduct]
    rfl
  have h2 (a : Fin 2 → Unit) : traceDifference (Matrix K K ℂ) (Module.Basis.singleton Unit ℂ ∘ a) =
      (Fintype.card K : ℂ) ^ 2 := by
    rw [trace_charge, Function.comp_apply, Function.comp_apply, Module.Basis.singleton_apply, mul_one, mul_one]
  rw [loopClass_det _ _ one_pos, show anomalySign 1 = 1 by simp [anomalySign], one_smul, Fintype.sum_unique, h1, h2,
    neg_smul]

end Charge

/-! ## The uniform theory -/

/-- The two types of indices. -/
inductive Kind
  /-- The type `o` with one index. -/
  | single
  /-- The indices of the matrices. -/
  | matrix

open Kind (single matrix)

/-- The types of the ghost, which has no indices, and of the matter field. -/
def fieldTypes : Types (Unit ⊕ Unit) Kind :=
  ⟨Sum.elim (fun _ => single) fun _ => matrix, Sum.elim (fun _ => single) fun _ => matrix⟩

/-- The types of all fields. The free theory is `Quiver.free Unit Unit 1 0`. -/
abbrev types : Types ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) Kind := cotangentTypes fieldTypes

theorem types_opposite : Opposite types (free Unit Unit 1 0) := cotangentTypes_opposite _ _ _ _

theorem types_single : SingletType types single := by rintro ((_ | _) | (_ | _)) <;> exact Iff.rfl

section Theory

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **The uniform coupling** `[s] [b_X X] ⊗ x`. -/
def coupling : SingletSpace types single (free Unit Unit 1 0) P (1 + 0) :=
  ⟨wordsClass Unit Unit 0 [[ghostLetter () 0], [fieldMomentumLetter (), fieldLetter ()]] ⊗ₜ[ℂ]
      ((1 : MvPolynomial (Option Kind) ℂ) ⊗ₜ[ℂ] x), by
    refine Submodule.subset_span ⟨_, 0, _, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, .inl (Coeff.tmul_mem_ideal P _ hx), ?_,
      ?_, rfl⟩
    · simpa using (⟨⟨List.cons_ne_nil _ _, single, rfl, rfl⟩, ⟨List.cons_ne_nil _ _, matrix, rfl, rfl, rfl⟩⟩ :
        (letterTypes types 1).IsClosed [ghostLetter () 0] ∧
          (letterTypes types 1).IsClosed [fieldMomentumLetter (), fieldLetter ()])
    · simp [cotangentTypes, fieldTypes]
    · rw [Coeff.atOne_tmul, map_one]
    · intro j hj
      simp at hj
    · rw [Coeff.parity_tmul, he, pow_zero, one_smul]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, add_zero]
      rw [add_comm]
      exact Quiver.sign_fieldMomentum (Γ := Unit) (μ := Unit) (H := 1) (T := 0) one_pos ()⟩

section Values

variable {I : Type} {τ : I → Kind}

/-- The labels of the entries. -/
def entryName : Entry fieldTypes τ → Unit ⊕ Indices τ matrix × Indices τ matrix
  | ⟨(.inl _, _, _), _⟩ => .inl ()
  | ⟨(.inr _, p, p'), h⟩ => .inr (⟨p, h.1⟩, ⟨p', h.2⟩)

variable [Fintype I] (hτ : sizes τ single = 1)
include hτ

/-- Different entries have different labels, because there is only one index of the type `single`. -/
theorem entryName_injective : Function.Injective (entryName (τ := τ)) := by
  rintro ⟨⟨_ | _, p, p'⟩, h⟩ ⟨⟨_ | _, r, r'⟩, h'⟩ hxy <;>
    simp only [entryName, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at hxy
  · obtain rfl : p = r := index_unique hτ h.1 h'.1
    obtain rfl : p' = r' := index_unique hτ h.2 h'.2
    rfl
  · obtain rfl : p = r := congrArg Subtype.val hxy.1
    obtain rfl : p' = r' := congrArg Subtype.val hxy.2
    rfl

/-- **The names of the entries** in the theory `freeEntries`. -/
def names : Names types τ (free Unit Unit 1 0).odd (freeEntries (Indices τ matrix)).odd :=
  cotangentNames (entryName_injective hτ) (by rintro ⟨⟨_ | _, p, p'⟩, h⟩ <;> rfl)

theorem names_respects : (names hτ).Respects := cotangentNames_respects _ _

theorem block_field : typed (τ := τ) matrix matrix (block (names hτ) (fieldLetter ())) = fieldMatrix _ :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

theorem block_fieldMomentum :
    typed (τ := τ) matrix matrix (block (names hτ) (fieldMomentumLetter ())) = momentumMatrix _ :=
  funext fun p => funext fun p' => block_typed (p := p.1) (p' := p'.1) _ ⟨p.2, p'.2⟩

/-- The matrix of a field without indices has one entry. -/
theorem trace_single {j : Jet ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) 1} (h1 : types.src j.1 = single)
    {y : Alg (freeEntries (Indices τ matrix)).odd 1}
    (h : ∀ p : Indices τ single, block (names hτ) j p.1 p.1 = y) : (block (names hτ) j).trace = y := by
  have h2 := trace_one (τ := τ) (names hτ) j h1
  rw [product_cons, product_nil, mul_one] at h2
  have h3 : Fintype.card (Indices τ single) = 1 := by rw [← Nat.card_eq_fintype_card]; exact hτ
  rw [h2]
  exact (Finset.sum_congr rfl fun p _ => h p).trans (by rw [Finset.sum_const, Finset.card_univ, h3, one_smul])

theorem trace_ghost : (block (names hτ) (ghostLetter () 0)).trace = ghost () :=
  trace_single hτ rfl fun p => block_typed (p := p.1) (p' := p.1) _ ⟨p.2, p.2⟩

theorem trace_gradient : (block (names hτ) (gradientLetter ())).trace =
    (derivatives (freeEntries (Indices τ matrix)).odd 1).D 0 (ghost ()) :=
  trace_single hτ rfl fun p => (block_typed (p := p.1) (p' := p.1) _ ⟨p.2, p.2⟩).trans (by
    change _ = (derivatives (freeEntries (Indices τ matrix)).odd 1).D 0 (jet _ _ 0)
    rw [Operator.step, zero_add]
    rfl)

variable {κ : R} (hκ : P.parity κ = κ)

/-- **The value of the coupling** is `κ x` times the density of the gauge theory. -/
theorem value_coupling : singletValue single (freeEntries (Indices τ matrix)) (names hτ) (P.evenCentral κ hκ) (sizes τ)
    (coupling P hx he).val = (freeEntries (Indices τ matrix)).localClass
      (density (Module.Basis.singleton Unit ℂ) (units (Indices τ matrix)) 0) ⊗ₜ[ℂ] (κ * x) := by
  have h := singletValue_product (o := single) (freeEntries (Indices τ matrix)) (names hτ) (P.evenCentral κ hκ)
    (sizes τ) [ghostLetter () 0] (by simp [cotangentTypes, fieldTypes]) [[fieldMomentumLetter (), fieldLetter ()]]
      (by simp [cotangentTypes, fieldTypes]) 0 0 rfl x (by simp)
  simp only [pow_zero, one_mul, Finsupp.prod_zero_index, Finsupp.sum_zero_index, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil, Nat.cast_one] at h
  refine h.trans ?_
  rw [density_eq, trace_ghost, trace_two (τ := τ) _ _ _ (a := matrix) (b := matrix) rfl rfl, block_fieldMomentum,
    block_field]
  refine congrArg (_ ⊗ₜ[ℂ] ·) (congrArg (· * x) ?_)
  exact pow_one κ

/-- **The value of the vector field**, `-½ N² ∂s s ⊗ κ⁴ x²`. -/
theorem value_photon : singletValue single (freeEntries (Indices τ matrix)) (names hτ) (P.evenCentral κ hκ) (sizes τ)
    (singletEta one_pos (free_compatible 1 0) types_opposite types_single (coupling P hx he)).val =
      -((Fintype.card (Indices τ matrix) : ℂ) ^ 2 / 2) • (freeEntries (Indices τ matrix)).localClass
        ((derivatives (freeEntries (Indices τ matrix)).odd 1).D 0 (ghost ()) * ghost ()) ⊗ₜ[ℂ] (κ ^ 4 * (x * x)) := by
  let K := Indices τ matrix
  let Q := P.atLoop (κ ^ 2) (P.parity_sq hκ)
  have hp := Pairing.Examples.HolomorphicGauge.density_parity (Module.Basis.singleton Unit ℂ) (units K) one_pos
    (zero_mem _) Homogeneous.zero
  have hx' : κ * x ∈ Q.ideal := P.ideal.mul_mem_left _ hx
  have he' : Q.parity (κ * x) = κ * x := by
    change P.parity (κ * x) = κ * x
    rw [map_mul, hκ, he]
  refine (singletEta_value one_pos (free_compatible 1 0) types_opposite types_single (coupling P hx he) hτ
    (cotangent_compatible 1 0 _) (names hτ) (names_respects hτ) hκ ((freeEntries K).coupling Q hp hx' he')
      (value_coupling P hx he hτ hκ).symm).trans ?_
  refine (Pairing.Examples.holomorphicGauge_eta (Module.Basis.singleton Unit ℂ) (units K) one_pos (zero_mem _)
    Homogeneous.zero (Q.withLoop (loopSign (1 + 0))) hx' he').trans ?_
  rw [map_zero, map_zero, zero_tmul, smul_zero, zero_add, show loopSign (1 + 0) = 1 by simp [loopSign], loopClass_eq]
  have h : κ ^ 2 * (κ * x) ^ 2 = κ ^ 4 * (x * x) := by
    rw [((P.commute_of_even hκ x).mul_pow 2), ← mul_assoc, ← pow_add, pow_two x]
  change (Nat.factorial 2 : ℂ)⁻¹ • _ ⊗ₜ[ℂ] ((1 : ℂ) • κ ^ 2 * (κ * x) ^ 2) = _
  rw [one_smul, h, Nat.factorial_two, neg_tmul, ← smul_tmul']
  module

end Values

/-! ## The vector field -/

/-- **An abelian gauge field and `N × N` matrices of the charge one on `ℂ`, for all `N` at once.** The vector field at
the coupling `[s] [b_X X] ⊗ x` is `-½ [∂s] [s] ⊗ ν² x²`. -/
theorem photon_uniform :
    (singletEta one_pos (free_compatible 1 0) types_opposite types_single (coupling P hx he)).val =
      -(1 / 2 : ℂ) • wordsClass Unit Unit 0 [[gradientLetter ()], [ghostLetter () 0]] ⊗ₜ[ℂ]
        ((MvPolynomial.X (some matrix) ^ 2 : MvPolynomial (Option Kind) ℂ) ⊗ₜ[ℂ] (x * x)) := by
  have hx2 : x * x ∈ P.ideal := P.ideal.mul_mem_left _ hx
  have he2 : P.parity (x * x) = x * x := by rw [map_mul, he]
  have m : wordsClass Unit Unit 0 [[gradientLetter ()], [ghostLetter () 0]] ⊗ₜ[ℂ]
      ((MvPolynomial.X (some matrix) ^ 2 : MvPolynomial (Option Kind) ℂ) ⊗ₜ[ℂ] (x * x)) ∈
        singletCouplings (free Unit Unit 1 0).odd types single 1 P (fun _ => False) (1 + 0 + 1) := by
    refine Submodule.subset_span ⟨_, 0, _, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, .inl (Coeff.tmul_mem_ideal P _ hx2),
      ?_, ?_, rfl⟩
    · simpa using (⟨⟨List.cons_ne_nil _ _, single, rfl, rfl⟩, ⟨List.cons_ne_nil _ _, single, rfl, rfl⟩⟩ :
        (letterTypes types 1).IsClosed [gradientLetter ()] ∧ (letterTypes types 1).IsClosed [ghostLetter () 0])
    · simp
    · rw [Coeff.atOne_tmul]
      simp [Coeff.oneAt]
    · intro j hj
      simp at hj
    · rw [Coeff.parity_tmul, he2, pow_zero, one_smul]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil]
      norm_num
  refine sub_eq_zero.mp (singlet_eq_zero_of_values (P := P) (free := fun _ => False) (d := 1 + 0 + 1)
    (sub_mem (Subtype.property _) (Submodule.smul_mem _ _ m)) types_single
      fun I _ τ hτ => ⟨_, 0, freeEntries (Indices τ matrix), names hτ, fun κ _ => ?_⟩)
  have h := singletValue_product (o := single) (freeEntries (Indices τ matrix)) (names hτ)
    (P.evenCentral _ (P.parity.commutes κ)) (sizes τ) [gradientLetter (), ghostLetter () 0]
      (by simp [cotangentTypes, fieldTypes]) [] (by simp) 0 (Finsupp.single matrix 2)
        (Finsupp.single_eq_of_ne (by simp)) (x * x) (by simp)
  have h1 : sizes τ matrix = Fintype.card (Indices τ matrix) := Nat.card_eq_fintype_card
  simp only [pow_zero, one_mul, Finsupp.prod_single_index, Finsupp.sum_single_index, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil, h1] at h
  have h2 (y : R) : algebraMap ℂ R κ ^ 4 * ((Fintype.card (Indices τ matrix) ^ 2 : ℕ) * y) =
      (Fintype.card (Indices τ matrix) : ℂ) ^ 2 • (algebraMap ℂ R κ ^ 4 * y) := by
    rw [Algebra.smul_def, map_pow, map_natCast, Nat.cast_pow, ← mul_assoc, ← mul_assoc, ← Nat.cast_pow,
      (Nat.cast_commute _ _).eq]
  rw [map_sub, map_smul, sub_eq_zero, value_photon]
  refine Eq.trans ?_ (congrArg (-(1 / 2 : ℂ) • ·) h).symm
  rw [trace_ghost, trace_gradient]
  refine Eq.trans ?_ (congrArg (fun y => -(1 / 2 : ℂ) • _ ⊗ₜ[ℂ] y) (h2 _)).symm
  rw [tmul_smul]
  module

/-- **The vector field is not zero**, if `x² ≠ 0`. Matrices with one entry are enough. -/
theorem photon_uniform_ne_zero (h0 : x * x ≠ 0) :
    singletEta one_pos (free_compatible 1 0) types_opposite types_single (coupling P hx he) ≠ 0 := by
  intro h
  have hk : matrix ≠ single := Kind.noConfusion
  let K := Indices (oneMore single fun _ : Unit => matrix) matrix
  have hK : Fintype.card K = 1 := card_oneMore hk
  have h1 := value_photon P hx he (sizes_oneMore fun _ : Unit => hk) (map_one P.parity)
  rw [h, one_pow, one_mul, hK] at h1
  have h2 := (smul_eq_zero.mp (h1.symm.trans (map_zero _))).resolve_left (by norm_num)
  have h3 : loopClass 1 (Module.Basis.singleton Unit ℂ) (units K) = 0 := by
    rw [loopClass_eq, PairingData.zero_of_tmul h0 h2, smul_zero, neg_zero]
  have h4 := (Pairing.Examples.HolomorphicGauge.loopClass_eq_zero_iff (Module.Basis.singleton Unit ℂ) (units K)
    one_pos).mp h3 1
  have h5 := (Pairing.Examples.HolomorphicGauge.traceDifference_diagonal (Matrix K K ℂ) 2 (1 : ℂ)).trans
    (sub_eq_zero.mpr h4)
  rw [trace_charge, hK] at h5
  norm_num at h5

end Theory

end HTProof.Uniform.Photon
end
