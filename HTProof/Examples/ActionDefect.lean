module

public import HTProof.Examples.ChernSimonsOperators
public import HTProof.Examples.LocalOperator

/-!
# Nonlinear actions on the fields of a defect

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is any theory with ghosts `c^a` of a Lie
algebra `L` (`LocalOperator.Ghosts`) which satisfies the condition `TreeCoupled`. The defect
`ℂ^h × ℝ^t`, with `t ≥ 1`, has even fields `Y^i` and their momenta `b_i`. For `x ∈ L` let
`V_x = ∑ V_x^i ∂_i` be a polynomial vector field on the space of the `Y` and `u_x` a polynomial,
both linear in `x`, with `u = 0` if `h+t` is even.

**The criterion** (`ActionDefect.density_iff`). The density `± ∑ b_i c^a V_a^i(Y) + ∑ c^a u_a(Y)` on
the defect defines a theory together with the density of the bulk if and only if
`V_[x,y] = -[V_x, V_y]` and `u_[x,y] = V_y u_x - V_x u_y`. This is applied to theories of
Chern–Simons type with `s ≥ 2` (`chernSimonsDefect_action_iff`) and to gauge theories of BF type
(`gaugeDefect_action_iff`).

**An example** is the action of `gl_(n+1)` on the projective space `ℙ^n`, with a parameter `κ ∈ ℂ`
in `u` (`chernSimonsDefect_projective`). On a line the states are the polynomials in `y^1, …, y^n`,
and `gl_(n+1)` acts on them by twisted vector fields of the projective space. This is an
infinite-dimensional representation which depends on `κ`. The interpretation is not formalized.

**Sources.** That solutions of the Maurer–Cartan equation with values in the Weyl algebra give
nonlinear actions is remarked by Paquette–Williams (arXiv:2110.10257, end of section 3.2). Mnev
(arXiv:1212.5751, sections 3.4 and 7.2) couples the phase space of a Hamiltonian action with a
moment map to classical Chern–Simons theory on a loop. Lines with the Hamiltonians of a partial flag
variety, which depend on a parameter, are in Costello–Gaiotto–Yagi (arXiv:2103.01835, section 16.1)
for four-dimensional Chern–Simons theory.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial Defect.Intrinsic Coefficients
open scoped Classical

namespace ActionDefect

open GaugeDefect (derivAlong)

section Letters

variable {ι α δ : Type} {h t r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L]

variable (G : PairingData ι (h+r) (t+s)) (c : α → ι) (δ)

/-- The free theory on a defect with even fields `Y^j`. -/
abbrev evenLine : PairingData (Label ι (δ ⊕ δ) r) h t := line G fun _ : δ => false

/-- The field `Y^j` of the defect. -/
abbrev coordinate (j : δ) : Alg (evenLine δ G).odd h := jet _ (.inr (.inl j)) 0

/-- The restriction of the field `c^a` of the bulk to the defect. -/
abbrev ghost (a : α) : Alg (evenLine δ G).odd h := jet _ (.inl (c a, 0)) 0

variable {δ}

/-- A polynomial in the fields `Y`. -/
def polynomial : MvPolynomial δ ℂ →ₐ[ℂ] Alg (evenLine δ G).odd h :=
  centralEval (coordinate δ G) (jets_commute (odd := (evenLine δ G).odd)
    (x := fun j => (.inr (.inl j), 0)) fun _ => rfl)

theorem polynomial_injective :
    Function.Injective (polynomial (h := h) (t := t) (r := r) (s := s) (δ := δ) G) :=
  centralEval_injective (odd := (evenLine δ G).odd) (x := fun j => (.inr (.inl j), 0))
    (fun _ => rfl) fun _ _ h => Sum.inl_injective (Sum.inr_injective (Prod.ext_iff.mp h).1)

theorem partial_ghost (a : α) (w : MvPolynomial δ ℂ) :
    Operator.partialJet (evenLine δ G).odd (.inl (c a, 0)) 0 (polynomial G w) = 0 :=
  partialJet_central (odd := (evenLine δ G).odd) (x := fun j => (.inr (.inl j), 0))
    (fun _ => rfl) (fun _ h => Sum.inr_ne_inl (Prod.ext_iff.mp h).1) w

theorem coordinate_even (j : δ) :
    Homogeneous _ 0 (coordinate (h := h) (t := t) (r := r) (s := s) δ G j) :=
  homogeneous_jet _ (Sum.inr (Sum.inl j)) 0

theorem polynomial_even (w : MvPolynomial δ ℂ) :
    Homogeneous _ 0 (polynomial (h := h) (t := t) (r := r) (s := s) G w) :=
  (fixed_centralEval _ _ (reflectFields _ h) (fun j => (coordinate_even G j).trans (one_smul ℂ _))
    w).trans (one_smul ℂ _).symm

theorem polynomial_base (B : Set ι) (w : MvPolynomial δ ℂ) :
    polynomial (h := h) (t := t) (r := r) (s := s) G w ∈ defectBase G (fun _ => false) B := by
  refine Algebra.adjoin_le ?_ (centralEval_mem _ _ w)
  rintro _ ⟨j, rfl⟩
  exact defectBase_field j 0

variable [Fintype α] (b : Module.Basis α ℂ L)

/-- The operator `P(c, Y) = ∑ c^a P_a(Y)` on the defect, for a linear map `P` from `L` to the
polynomials, with `P_a = P(b_a)`. -/
def oneForm (P : L →ₗ[ℂ] MvPolynomial δ ℂ) : Alg (evenLine δ G).odd h :=
  ∑ a, ghost δ G c a * polynomial G (P (b a))

theorem oneForm_base (P : L →ₗ[ℂ] MvPolynomial δ ℂ) :
    oneForm G c b P ∈ defectBase G (fun _ => false) (Set.range c) :=
  sum_mem fun a _ => mul_mem (defectBase_bulk (G := G) (c a, 0) (Set.mem_range_self a) 0)
    (polynomial_base G _ (P (b a)))

end Letters

section Ghosts

variable {ι α δ : Type} [Fintype ι] [Fintype α] {h t r s : ℕ} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)} {b : Module.Basis α ℂ L}
  {c : α → ι} (hg : LocalOperator.Ghosts G F b c)

include hg

theorem ghost_odd (a : α) : Homogeneous _ 1 (ghost δ G c a) :=
  (homogeneous_jet _ _ _).congr (by
    change (-1 : ℂ) ^ (G.odd (c a)).toNat = _
    rw [hg.odd]
    rfl)

theorem oneForm_odd (P : L →ₗ[ℂ] MvPolynomial δ ℂ) : Homogeneous _ 1 (oneForm G c b P) :=
  Homogeneous.sum _ fun a _ => (ghost_odd hg a).mul (polynomial_even G (P (b a)))

/-- **The coefficients of a quadratic expression in the ghosts**, `∑ c^p c^q K_pq(Y)`. -/
theorem quadratic_zero_iff (K : α → α → MvPolynomial δ ℂ) :
    ∑ p, ghost δ G c p * ∑ q, ghost δ G c q * polynomial G (K p q) = 0 ↔
      ∀ p q, K p q = K q p := by
  have hi : Function.Injective fun a => (.inl (c a, 0) : Label ι (δ ⊕ δ) r) :=
    fun _ _ h => hg.injective (Prod.ext_iff.mp (Sum.inl_injective h)).1
  have ho (a : α) : (evenLine δ G).odd (.inl (c a, 0)) = true := hg.odd a
  constructor
  · intro h0 p q
    have h2 := congrArg (Operator.partialJet (evenLine δ G).odd (.inl (c q, 0)) 0 ∘
      Operator.partialJet (evenLine δ G).odd (.inl (c p, 0)) 0) h0
    simp only [Function.comp_apply, partial_odd (evenLine δ G) hi ho, ite_true,
      map_sub, map_zero, partial_ghost, mul_zero, Finset.sum_const_zero, sub_zero] at h2
    exact polynomial_injective G (sub_eq_zero.mp h2)
  · intro h0
    have h2 := sum_symmetric (ghost δ G c) (fun p q => by
      simpa using (GaugeTheory.anticommute (ghost_odd hg p) (ghost_odd hg q)))
      (fun p q => polynomial G (K p q)) fun p q => by rw [h0 p q]
    simpa only [Finset.mul_sum, mul_assoc] using h2

variable (b) in
/-- The characteristics `R^i = V^i(c, Y)` and the operator `U = u(c, Y)`. -/
def data (V : δ → L →ₗ[ℂ] MvPolynomial δ ℂ) {u : L →ₗ[ℂ] MvPolynomial δ ℂ}
    (hu : Odd (h+t) ∨ u = 0) : DefectData G (fun _ : δ => false) (Set.range c) where
  R i := oneForm G c b (V i)
  U := oneForm G c b u
  baseR i := oneForm_base G c b (V i)
  baseU := oneForm_base G c b u
  parityR i := oneForm_odd hg (V i)
  parityU := by
    rcases hu with hd | rfl
    · exact (oneForm_odd hg u).congr (by rw [hd.neg_one_pow, pow_one])
    · simp only [oneForm, LinearMap.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
      exact Homogeneous.zero

variable [Fintype δ] (V : δ → L →ₗ[ℂ] MvPolynomial δ ℂ) {u : L →ₗ[ℂ] MvPolynomial δ ℂ}
  (hu : Odd (h+t) ∨ u = 0) (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)

omit [Fintype δ] in
theorem charge_ghost (a : α) : (data b hg V hu).charge hc hF (ghost δ G c a) =
    (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost δ G c p * ghost δ G c q) := by
  have h1 (p : α) : restrictOp G (cotangent h t fun _ : δ => false) (LocalOperator.letters G c p) =
      ghost δ G c p := restrictOp_jet _ _ _ _
  rw [DefectData.charge_letter, hg.variation]
  simp only [GaugeTheory.bracket, GaugeTheory.bilin, map_smul, map_sum, map_mul, h1]

/-- The variation of a polynomial, `𝒬 w(Y) = ∑ c^a (V_a w)(Y)`. -/
theorem charge_polynomial (w : MvPolynomial δ ℂ) :
    (data b hg V hu).charge hc hF (polynomial G w) =
      ∑ a, ghost δ G c a * polynomial G (derivAlong (fun i => V i (b a)) w) := by
  have h1 (j : δ) : (data b hg V hu).charge hc hF (coordinate δ G j) = oneForm G c b (V j) :=
    (DefectData.charge_field _ hc hF j 0).trans (iterD_zero _ _)
  refine (derivation_centralEval (coordinate δ G) _ _ (twist _ 1)
    (DefectData.charge_mul _ hc hF) (DefectData.charge_scalar _ hc hF) (fun j => ?_)
    (fun i j => ?_) w).trans ?_
  · simpa using twist_homogeneous 1 (coordinate_even G j)
  · simpa using (GaugeTheory.even_central ⟨0, rfl⟩ (coordinate_even G i)
      ((data b hg V hu).charge hc hF (coordinate δ G j))).symm
  · simp only [h1, oneForm, derivAlong, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- The variation of `P(c, Y)`. -/
theorem charge_oneForm (P : L →ₗ[ℂ] MvPolynomial δ ℂ) :
    (data b hg V hu).charge hc hF (oneForm G c b P) =
      ∑ p, ghost δ G c p * ∑ q, ghost δ G c q * polynomial G
        ((2 : ℂ)⁻¹ • P ⁅b p, b q⁆ - derivAlong (fun i => V i (b q)) (P (b p))) := by
  have h1 (p q : α) : P ⁅b p, b q⁆ = ∑ a, b.repr ⁅b p, b q⁆ a • P (b a) := by
    conv_lhs => rw [← b.sum_repr ⁅b p, b q⁆]
    rw [map_sum]
    simp only [map_smul]
  have h2 (a : α) : twist (evenLine δ G).odd 1 (ghost δ G c a) = -ghost δ G c a := by
    simpa using twist_homogeneous 1 (ghost_odd (δ := δ) hg a)
  simp only [oneForm, map_sum, DefectData.charge_mul, charge_ghost hg, charge_polynomial hg, h2,
    map_sub, map_smul, h1, mul_sub, Finset.sum_sub_distrib, neg_mul, ← sub_eq_add_neg]
  congr 1
  simp only [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-- The variation of `P(c, Y)` is zero if and only if `P_[x,y] = V_y P_x - V_x P_y`. -/
theorem closed_iff (P : L →ₗ[ℂ] MvPolynomial δ ℂ) :
    (data b hg V hu).charge hc hF (oneForm G c b P) = 0 ↔
      ∀ x y, P ⁅x, y⁆ = derivAlong (fun i => V i y) (P x) - derivAlong (fun i => V i x) (P y) := by
  rw [charge_oneForm, quadratic_zero_iff hg]
  have h1 (x y : L) : P ⁅y, x⁆ = -P ⁅x, y⁆ := by rw [← lie_skew, map_neg]
  constructor
  · intro h0
    let A : L →ₗ[ℂ] L →ₗ[ℂ] MvPolynomial δ ℂ := ∑ i,
      LinearMap.mk₂ ℂ (fun x y => V i y * pderiv i (P x) - V i x * pderiv i (P y))
        (fun x x' y => by simp only [map_add]; ring)
        (fun z x y => by
          simp only [map_smul, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
        (fun x y y' => by simp only [map_add]; ring)
        (fun z x y => by
          simp only [map_smul, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    have h2 (x y : L) : A x y =
        derivAlong (fun i => V i y) (P x) - derivAlong (fun i => V i x) (P y) := by
      simp [A, derivAlong, LinearMap.sum_apply, Finset.sum_sub_distrib]
    have h3 : (LieAlgebra.ad ℂ L : L →ₗ[ℂ] Module.End ℂ L).compr₂ P = A :=
      b.ext fun p => b.ext fun q => by
        have h4 := h0 p q
        rw [h1 (b p) (b q)] at h4
        rw [h2]
        change P ⁅b p, b q⁆ = _
        linear_combination (norm := module) h4
    exact fun x y => (LinearMap.congr_fun₂ h3 x y).trans (h2 x y)
  · intro h0 p q
    rw [h1 (b p) (b q), h0]
    module

/-- The variation of `P(c, Y)` is a total derivative, up to a constant, only if it is zero. -/
theorem class_iff (P : L →ₗ[ℂ] MvPolynomial δ ℂ) :
    (evenLine δ G).localClass ((data b hg V hu).charge hc hF (oneForm G c b P)) = 0 ↔
      (data b hg V hu).charge hc hF (oneForm G c b P) = 0 := by
  have h1 (i : Label ι (δ ⊕ δ) r) : underived (evenLine δ G).odd h (jet _ i 0) =
      jet _ i 0 := (underived_jet _ i 0).trans (ite_eq_left rfl)
  have h2 (w : MvPolynomial δ ℂ) : underived (evenLine δ G).odd h (polynomial G w) =
      polynomial G w := fixed_centralEval _ _ _ (fun j => h1 _) w
  rw [charge_oneForm]
  refine class_underived (evenLine δ G) ?_ ?_
  · simp only [map_sum, map_mul, h1, h2]
  · simp only [map_sum, map_mul, constant_jet, zero_mul, Finset.sum_const_zero]

variable (G b c) in
/-- **The density `(-1)^(r+s) ∑ b_i V^i(c, Y) + u(c, Y)` on the defect.** -/
def density (u : L →ₗ[ℂ] MvPolynomial δ ℂ) : Alg (evenLine δ G).odd h := (-1 : ℂ) ^ (r+s) •
  ∑ i, jet (evenLine δ G).odd (.inr (.inr i)) 0 * oneForm G c b (V i) + oneForm G c b u

include hu hc in
/-- **Nonlinear actions on the fields of a defect.** Let `F` define a theory in the bulk with ghosts
`c^a` of a Lie algebra `L`, and let `TreeCoupled` hold, so that only graphs with a single edge join
the bulk to the defect in the vector field. Let the defect have a topological direction and even
fields `Y^i`. For `x ∈ L` let `V_x = ∑ V_x^i ∂_i` be a polynomial vector field and `u_x` a
polynomial in the fields `Y`, both linear in `x`, with `u = 0` if the dimension of the defect is
even. The density `± ∑ b_i c^a V_a^i(Y) + ∑ c^a u_a(Y)` defines a theory with a defect if and only
if `V_[x,y] = -[V_x, V_y]` and `u_[x,y] = V_y u_x - V_x u_y` for all `x` and `y`. -/
theorem density_iff (hb : G.Consistent F) (hm : TreeCoupled G F (Set.range c)) (ht : 1 ≤ t) :
    Consistent G (cotangent h t fun _ : δ => false) F (density G b c V u) ↔
      (∀ i x y, V i ⁅x, y⁆ =
        derivAlong (fun j => V j y) (V i x) - derivAlong (fun j => V j x) (V i y)) ∧
        ∀ x y, u ⁅x, y⁆ = derivAlong (fun j => V j y) (u x) - derivAlong (fun j => V j x) (u y) :=
  ((data b hg V hu).consistent_iff hb (by omega) hc hm (.inl ht)).trans
    (and_congr (forall_congr' fun i => closed_iff hg V hu hc hb.homogeneous (V i))
      ((class_iff hg V hu hc hb.homogeneous u).trans (closed_iff hg V hu hc hb.homogeneous u)))

end Ghosts

section Projective

attribute [local instance 100] LieRing.ofAssociativeRing

variable {δ : Type} [Fintype δ]

/-- The linear forms `(x y)^μ = ∑_ν x_μν y^ν` in the homogeneous coordinates `y^0 = 1` and `y^j`,
where the index `0` is `none`. -/
def row (μ : Option δ) : Matrix (Option δ) (Option δ) ℂ →ₗ[ℂ] MvPolynomial δ ℂ :=
  ∑ ν, (Matrix.entryLinearMap ℂ ℂ μ ν).smulRight (ν.elim 1 X)

/-- The components `V_x^i = (x y)^i - y^i (x y)^0` of the vector field on `ℂ^n` by which a matrix
`x` with `n+1` rows acts on the projective space. -/
def projective (i : δ) : Matrix (Option δ) (Option δ) ℂ →ₗ[ℂ] MvPolynomial δ ℂ :=
  row (some i) - LinearMap.mulLeft ℂ (X i) ∘ₗ row none

/-- The polynomials `u_x = κ (x y)^0 + τ tr(x)`. -/
def weight (κ τ : ℂ) : Matrix (Option δ) (Option δ) ℂ →ₗ[ℂ] MvPolynomial δ ℂ :=
  κ • row none + τ • Algebra.linearMap ℂ _ ∘ₗ Matrix.traceLinearMap (Option δ) ℂ ℂ

theorem row_apply (μ : Option δ) (x : Matrix (Option δ) (Option δ) ℂ) :
    row μ x = ∑ ν, x μ ν • ν.elim 1 X := by
  simp [row, LinearMap.sum_apply]

theorem projective_apply (i : δ) (x : Matrix (Option δ) (Option δ) ℂ) :
    projective i x = row (some i) x - X i * row none x := rfl

theorem row_mul (μ : Option δ) (x y : Matrix (Option δ) (Option δ) ℂ) :
    row μ (x * y) = ∑ ν, x μ ν • row ν y := by
  simp only [row_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The derivatives of the linear forms along the projective vector fields. -/
theorem derivAlong_row (μ : Option δ) (x y : Matrix (Option δ) (Option δ) ℂ) :
    derivAlong (fun i => projective i y) (row μ x) = row μ (x * y) - row μ x * row none y := by
  have h1 (i : δ) : pderiv i (row μ x) = C (x μ (some i)) := by
    simp [row_apply, Fintype.sum_option, pderiv_X, Pi.single_apply, smul_eq_C_mul]
  have h2 (y : Matrix (Option δ) (Option δ) ℂ) : row μ x * row none y =
      ∑ ν, x μ ν • (ν.elim 1 X * row none y) := by
    simp only [row_apply μ x, Finset.sum_mul, smul_mul_assoc]
  rw [row_mul, h2, ← Finset.sum_sub_distrib, Fintype.sum_option]
  simp only [derivAlong, h1, projective_apply, Option.elim_none, Option.elim_some, one_mul,
    sub_self, zero_add, sub_mul, smul_eq_C_mul, mul_comm (C _)]

theorem derivAlong_sub (v : δ → MvPolynomial δ ℂ) (w w' : MvPolynomial δ ℂ) :
    derivAlong v (w - w') = derivAlong v w - derivAlong v w' := by
  simp only [derivAlong, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem derivAlong_mul (v : δ → MvPolynomial δ ℂ) (w w' : MvPolynomial δ ℂ) :
    derivAlong v (w * w') = derivAlong v w * w' + w * derivAlong v w' := by
  simp only [derivAlong, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm w]

theorem derivAlong_X (v : δ → MvPolynomial δ ℂ) (i : δ) : derivAlong v (X i) = v i := by
  simp [derivAlong, pderiv_X, Pi.single_apply]

/-- The projective vector fields satisfy `V_[x,y] = -[V_x, V_y]`. -/
theorem projective_lie (i : δ) (x y : Matrix (Option δ) (Option δ) ℂ) :
    projective i ⁅x, y⁆ = derivAlong (fun j => projective j y) (projective i x) -
      derivAlong (fun j => projective j x) (projective i y) := by
  rw [projective_apply i x, projective_apply i y, derivAlong_sub, derivAlong_sub, derivAlong_mul,
    derivAlong_mul, derivAlong_X, derivAlong_X, derivAlong_row, derivAlong_row, derivAlong_row,
    derivAlong_row, projective_apply, projective_apply, projective_apply, Ring.lie_def, map_sub,
    map_sub]
  ring

/-- The polynomials `u_x` are a cocycle for the projective vector fields. -/
theorem weight_lie (κ τ : ℂ) (x y : Matrix (Option δ) (Option δ) ℂ) :
    weight κ τ ⁅x, y⁆ = derivAlong (fun j => projective j y) (weight κ τ x) -
      derivAlong (fun j => projective j x) (weight κ τ y) := by
  have h1 (x y : Matrix (Option δ) (Option δ) ℂ) :
      derivAlong (fun j => projective j y) (weight κ τ x) =
        κ • (row none (x * y) - row none x * row none y) := by
    rw [← derivAlong_row]
    simp [weight, derivAlong, algebraMap_eq, Finset.smul_sum]
  have h2 : weight κ τ ⁅x, y⁆ = κ • (row none (x * y) - row none (y * x)) := by
    simp [weight, Ring.lie_def, Matrix.trace_mul_comm x y]
  rw [h1, h1, h2, mul_comm (row none y), ← smul_sub, sub_sub_sub_cancel_right]

end Projective

end ActionDefect

open ChernSimonsDefect

section Actions

variable {h t r s : ℕ} {α δ : Type} [Fintype α] [Fintype δ]

/-- **Nonlinear actions on the fields of a defect in a theory of Chern–Simons type.** Let there be a
topological direction along the defect and at least two normal to it, and let the fields `Y^i` be
even. For `x ∈ L` let `V_x = ∑ V_x^i ∂_i` be a polynomial vector field and `u_x` a polynomial in the
fields `Y`, both linear in `x`, with `u = 0` if the dimension of the defect is even. The densities
`(1/6) B([c, c], c)` in the bulk and `± ∑ b_i c^a V_a^i(Y) + ∑ c^a u_a(Y)` on the defect define a
theory if and only if `V_[x,y] = -[V_x, V_y]` and `u_[x,y] = V_y u_x - V_x u_y` for all `x`, `y`. -/
theorem chernSimonsDefect_action_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {B : LinearMap.BilinForm ℂ L} (hs : 2 ≤ s) (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L) (ht : 1 ≤ t)
    (V : δ → L →ₗ[ℂ] MvPolynomial δ ℂ) {u : L →ₗ[ℂ] MvPolynomial δ ℂ} (hu : Odd (h+t) ∨ u = 0) :
    Consistent (ChernSimons.free ho hB b) (cotangent h t fun _ : δ => false)
      (ChernSimons.density (h+r) B b) ((-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i *
        ∑ a, defectGhost a * potential _ (V i (b a)) + ∑ a, defectGhost a * potential _ (u (b a))) ↔
      (∀ i x y, V i ⁅x, y⁆ = GaugeDefect.derivAlong (fun j => V j y) (V i x) -
        GaugeDefect.derivAlong (fun j => V j x) (V i y)) ∧
      ∀ x y, u ⁅x, y⁆ = GaugeDefect.derivAlong (fun j => V j y) (u x) -
        GaugeDefect.derivAlong (fun j => V j x) (u y) :=
  ActionDefect.density_iff (LocalOperator.chernSimons_ghosts ho hB hsymm hi b) V hu (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) (.inl hs) ht

/-- **The same in gauge theories of BF type**, with the density `½ b[c, c] + b[c, X] + W` in the
bulk and at least one direction normal to the defect. -/
theorem gaugeDefect_action_iff {β : Type} [Fintype β] {L V' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V'] [Module ℂ V'] [LieRingModule L V'] (b : Module.Basis α ℂ L)
    (e : Module.Basis β ℂ V') {W : Alg (cotangentOdd (h+r) (t+s) (GaugeTheory.parity α β)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (GaugeTheory.parity α β))
    (hB : (GaugeDefect.bulk h t r s α β).Consistent (GaugeTheory.density b e W)) (hc : 0 < r+s)
    (ht : 1 ≤ t) (V : δ → L →ₗ[ℂ] MvPolynomial δ ℂ) {u : L →ₗ[ℂ] MvPolynomial δ ℂ}
    (hu : Odd (h+t) ∨ u = 0) :
    Consistent (GaugeDefect.bulk h t r s α β) (cotangent h t fun _ : δ => false)
      (GaugeTheory.density b e W) (ActionDefect.density _ b (ghostLabel β) V u) ↔
      (∀ i x y, V i ⁅x, y⁆ = GaugeDefect.derivAlong (fun j => V j y) (V i x) -
        GaugeDefect.derivAlong (fun j => V j x) (V i y)) ∧
      ∀ x y, u ⁅x, y⁆ = GaugeDefect.derivAlong (fun j => V j y) (u x) -
        GaugeDefect.derivAlong (fun j => V j x) (u y) := by
  refine ActionDefect.density_iff (LocalOperator.gauge_ghosts b e hW hB) V hu hc hB ?_ ht
  rw [← GaugeTheory.density_data b e hW (GaugeTheory.extra_parity b e hB)]
  exact treeCoupled_density _ (Set.range_subset_iff.mpr fun a => ⟨.inl a, rfl⟩)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The action on the projective space as a defect of Chern–Simons theory.** Let the gauge algebra
be `gl_(n+1)`, with the form `k tr(XY) + l tr(X) tr(Y)`, `k ≠ 0` and `k + (n+1) l ≠ 0`. Let the
defect have odd dimension, a topological direction and at least two topological directions normal to
it. It has `n` even fields `y^i`, the affine coordinates of `ℙ^n`, and their momenta. Put `y^0 = 1`.
For all complex numbers `κ` and `τ` the density

  `± ∑_i b_i ((c y)^i - y^i (c y)^0) + κ (c y)^0 + τ tr(c)`,   `(c y)^μ = ∑_ν c^μ_ν y^ν`,

defines a theory with the density of Chern–Simons theory in the bulk. -/
theorem chernSimonsDefect_projective {k l : ℂ} (hk : k ≠ 0)
    (hl : k + Fintype.card (Option δ) * l ≠ 0)
    (b : Module.Basis α ℂ (Matrix (Option δ) (Option δ) ℂ)) (hs : 2 ≤ s) (ho : Odd (h+r+(t+s)))
    (ht : 1 ≤ t) (hd : Odd (h+t)) (κ τ : ℂ) :
    Consistent (ChernSimons.free ho (ChernSimons.matrixForm_nondegenerate hk hl) b)
      (cotangent h t fun _ : δ => false) (ChernSimons.density (h+r) (ChernSimons.matrixForm k l) b)
      ((-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i *
        ∑ a, defectGhost a * potential _ (ActionDefect.projective i (b a)) +
          ∑ a, defectGhost a * potential _ (ActionDefect.weight κ τ (b a))) :=
  (chernSimonsDefect_action_iff hs ho _ ChernSimons.matrixForm_symm ChernSimons.matrixForm_invariant
    b ht _ (.inl hd)).mpr ⟨ActionDefect.projective_lie, ActionDefect.weight_lie κ τ⟩

end Actions

end HTProof.Pairing.Examples
end
