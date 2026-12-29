module

public import HTProof.Examples.Superpotential
public import HTProof.Fields.LetterSubstitution
public import HTProof.Fields.MapLetters
public import Mathlib.Algebra.Lie.InvariantForm

/-!
# Poisson sigma models

Layer D, statement D6 of `SPEC.md`. Let `π^{ij}(X)` be an antisymmetric matrix of polynomials in
even fields `X^i`, and `w(X)` a polynomial. If `H+T` is even, the momenta `η_i` of the fields `X^i`
are odd, and

  `F = ½ ∑ π^{ij}(X) η_i η_j + w(X)`   (`Poisson.density`)

has the parity of `H+T`. Put `{f, g} = ∑ π^{ij} ∂_i f ∂_j g`. With at least two topological
directions `F` defines a theory if and only if this bracket satisfies the Jacobi identity on the
fields `X^i` and `{w, X^i} = 0` for all `i` (`poissonSigma`, `poissonSigma_iff`). The reason is the
classical bracket of `F` with itself (`Poisson.selfBracket_density`), the class of

  `∑ {{X^j, X^k}, X^i} η_i η_j η_k + 2 ∑ {w, X^i} η_i`.

The bracket can be linear: for a Lie algebra with basis `b_i` take `{X_i, X_j} = ⁅b_i, b_j⁆` on the
dual space and an invariant polynomial `w` (`poissonSigma_lie`), for instance a multiple of the
quadratic Casimir function of a nondegenerate invariant form (`poissonSigma_cosmological`). It can
be constant (`poissonSigma_constant`) or log-canonical, `{X_i, X_j} = m_ij X_i X_j`
(`poissonSigma_logCanonical`).

The densities are the interactions of the following theories.

* `w = 0` and `(H,T) = (0,2)`: the Poisson sigma model of Ikeda–Izawa (hep-th/9304012), Ikeda
  (hep-th/9312059) and Schaller–Strobl (hep-th/9405110), in the superfields of Cattaneo–Felder
  (math/9902090, section 3.3). For the classical theory Izawa (hep-th/9910133) showed that the
  Jacobi identity is necessary. That the model has no quantum corrections on the plane goes back to
  Kontsevich's vanishing of loops (q-alg/9709040, section 6.6) and to Cattaneo–Felder (section 3.2,
  a formal argument for the quantum master equation). It is also Proposition 3.27 of Li,
  arXiv:1612.01292, with a sketch of the proof, and a case of Theorem 3.27 of Wang–Williams,
  arXiv:2407.08667v3, on all classical theories with `T ≥ 2`. Analogues in higher dimensions are in
  Ikeda, hep-th/0105286, for `H = 0`, in Khan–Zeng, arXiv:2502.13227, section 2.2, for `(1,1)`, and
  in Zeng, arXiv:2607.09486, sections 2.2 and 5.2.
* `π = 0`: the Landau–Ginzburg theories of `landauGinzburg`.
* Linear `π`: BF theory, with the gauge field `η_i` and with `X_i` as the field `B`. In dimension
  `(0,4)` a quadratic `w` is the cosmological term. Potentials `tr B^k` in even dimensions are in
  Cattaneo–Rossi, math/0010172, section 8.2.

In dimension `(0,2)` a quadratic `w` is not the potential of two-dimensional Yang–Mills theory. That
potential multiplies a volume form (Schaller–Strobl, hep-th/9405110), while here `w(X)` contributes
its component of form degree two. The criterion is about the plane without boundary. On the sphere
the Poisson structure should also be unimodular (Bonechi–Zabzine, arXiv:0706.3164).

The free theory is a cotangent theory, so it is nondegenerate (`cotangent_nondegenerate`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial
open scoped Classical

namespace Poisson

section Cotangent

variable {κ : Type} [Fintype κ] {H T : ℕ} {o : κ → Bool}

/-- The classical bracket of a cotangent theory pairs the variational derivatives in the momenta
with those in the fields. -/
theorem selfBracket_cotangent (hd : 0 < H + T) {F : Alg (cotangentOdd H T o) H}
    (hF : Homogeneous _ (H + T) F) : (cotangent H T o).selfBracket F =
      (cotangent H T o).localClass
        ((2 : ℂ) • ∑ a, Operator.euler _ (.inr a) F * Operator.euler _ (.inl a) F) := by
  have hs (a c : κ) := (cotangent H T o).selfBracket_symm hd (cotangent_compatible H T o) hF
    (.inl a) (.inr c)
  have hm (a c : κ) : (cotangent H T o).pair (.inr a) (.inl c) •
      (cotangent H T o).localClass (Operator.euler (cotangent H T o).odd (.inr a) F *
        Operator.euler (cotangent H T o).odd (.inl c) F) = if a = c then
      (cotangent H T o).localClass (Operator.euler (cotangentOdd H T o) (.inr a) F *
        Operator.euler (cotangentOdd H T o) (.inl c) F) else 0 := by
    change (if a = c then (1 : ℂ) else 0) • _ = _
    split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  change ∑ e, ∑ f, (cotangent H T o).pair e f • (cotangent H T o).localClass _ = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
    hs, hm, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [map_smul, map_sum, two_smul]

end Cotangent

variable {β : Type} {H T : ℕ}

/-- The momentum `η_i` of the even field `X^i`, without derivatives. -/
def momentum (H T : ℕ) (i : β) : Alg (cotangentOdd H T fun _ : β => false) H := jet _ (.inr i) 0

section Letters

variable (hd : 0 < H + T) (he : Even (H + T))

include hd he in
/-- The momenta are odd if `H+T` is even. -/
theorem momentum_odd (i : β) : cotangentOdd H T (fun _ : β => false) (.inr i) = true := by
  have h : Odd (H + T - 1) := Nat.Even.sub_odd hd he odd_one
  simp [cotangentOdd, h]

include hd he in
theorem momentum_commute (i j : β) :
    momentum H T i * momentum H T j = -(momentum H T j * momentum H T i) := by
  rw [momentum, momentum, commute, exchange,
    ite_eq_left ⟨momentum_odd hd he i, momentum_odd hd he j⟩, neg_one_smul]

include hd he in
theorem momentum_homogeneous (i : β) : Homogeneous _ 1 (momentum H T i) := by
  have h := homogeneous_jet (cotangentOdd H T fun _ : β => false) (.inr i) (0 : Fin H → ℕ)
  rwa [momentum_odd hd he] at h

variable (P : MvPolynomial β ℂ) (x : Alg (cotangentOdd H T fun _ : β => false) H)

/-- A polynomial in the fields `X` contains no momenta. -/
theorem even_base : evenPolynomial H T P ∈ baseJets H T _ := by
  refine Algebra.adjoin_mono ?_ (centralEval_mem _ even_commute P)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨i, rfl⟩, 0, rfl⟩

theorem even_homogeneous : Homogeneous _ 0 (evenPolynomial H T P) := by
  change reflectFields _ H _ = _
  rw [pow_zero, one_smul]
  refine fixed_centralEval _ even_commute (reflectFields _ H) (fun i => ?_) P
  rw [reflect_jet]
  exact one_smul ℂ _

/-- The polynomials in the even fields are central. -/
theorem even_central : evenPolynomial H T P * x = x * evenPolynomial H T P := by
  rw [homogeneous_move (even_homogeneous P), twist_zero]

/-- The derivative in the jet `∂^p X^l` of a polynomial in the fields `X`. -/
theorem partial_even [Fintype β] (l : β) (p : Fin H → ℕ) :
    Operator.partialJet _ (.inl l) p (evenPolynomial H T P) =
      if p = 0 then evenPolynomial H T (pderiv l P) else 0 := by
  have hj (i : β) : Operator.partialJet (cotangentOdd H T fun _ : β => false) (.inl l) p
      (jet _ (.inl i) 0) = if i = l ∧ 0 = p then 1 else 0 := by
    rw [partialJet_jet]
    simp only [Sum.inl.injEq]
  refine (derivation_centralEval _ even_commute (Operator.partialJet _ (.inl l) p)
    (twist _ 0) (partialJet_mul _ _ _) (partialJet_scalar _ _ _) (fun _ => twist_zero _ _)
    (fun i j => ?_) P).trans ?_
  · rw [hj]
    split_ifs <;> simp
  · simp only [hj]
    by_cases h : p = 0
    · subst h
      simp [evenPolynomial]
    · simp [h, Ne.symm h]

theorem partial_even_momentum (a : β) (p : Fin H → ℕ) :
    Operator.partialJet _ (.inr a) p (evenPolynomial H T P) = 0 := partialJet_base a p (even_base P)

theorem partial_momentum_X (l i : β) (p : Fin H → ℕ) :
    Operator.partialJet _ (.inl l) p (momentum H T i) = 0 := by
  rw [momentum, partialJet_jet, ite_eq_right fun h => Sum.inr_ne_inl h.1]

include hd he in
/-- The derivative in the momentum `η_a` is odd. -/
theorem partial_momentum_mul (a i : β) (p : Fin H → ℕ) :
    Operator.partialJet _ (.inr a) p (momentum H T i * x) =
      (if i = a ∧ 0 = p then x else 0) - momentum H T i * Operator.partialJet _ (.inr a) p x := by
  have h : Operator.partialJet _ (.inr a) p (momentum H T i) = if i = a ∧ 0 = p then 1 else 0 := by
    rw [momentum, partialJet_jet]
    simp only [Sum.inr.injEq]
  rw [partialJet_mul, h, momentum_odd hd he, twist_homogeneous _ (momentum_homogeneous hd he i),
    Bool.toNat_true, mul_one, pow_one, neg_one_smul, neg_mul, ← sub_eq_add_neg, ite_mul, one_mul,
    zero_mul]

end Letters

variable [Fintype β]

/-- The density `½ ∑ π^{ij}(X) η_i η_j + w(X)`. -/
def density (H T : ℕ) (π : β → β → MvPolynomial β ℂ) (w : MvPolynomial β ℂ) :
    Alg (cotangentOdd H T fun _ : β => false) H :=
  (2 : ℂ)⁻¹ • ∑ i, ∑ j, evenPolynomial H T (π i j) * (momentum H T i * momentum H T j) +
    evenPolynomial H T w

section Density

variable {π : β → β → MvPolynomial β ℂ} {w : MvPolynomial β ℂ} (hd : 0 < H + T) (he : Even (H + T))

include hd he in
theorem density_homogeneous : Homogeneous _ (H + T) (density H T π w) := by
  refine Homogeneous.congr (k := 0) (by rw [pow_zero, he.neg_one_pow]) ?_
  refine ((Homogeneous.sum _ fun i _ => Homogeneous.sum _ fun j _ => ?_).smul _).add
    (even_homogeneous w)
  exact ((even_homogeneous _).mul ((momentum_homogeneous hd he i).mul
    (momentum_homogeneous hd he j))).congr (by norm_num)

/-- The variational derivative in the field `X^l`. -/
theorem euler_X (l : β) : Operator.euler _ (.inl l) (density H T π w) =
    (2 : ℂ)⁻¹ • ∑ i, ∑ j, evenPolynomial H T (pderiv l (π i j)) *
      (momentum H T i * momentum H T j) + evenPolynomial H T (pderiv l w) := by
  have h (P : MvPolynomial β ℂ) (i j : β) (p : Fin H → ℕ) : Operator.partialJet _ (.inl l) p
      (evenPolynomial H T P * (momentum H T i * momentum H T j)) = if p = 0 then
        evenPolynomial H T (pderiv l P) * (momentum H T i * momentum H T j) else 0 := by
    rw [partialJet_mul, partialJet_mul, partial_momentum_X, partial_momentum_X, partial_even]
    split_ifs <;> simp
  have hp (p : Fin H → ℕ) : Operator.partialJet _ (.inl l) p (density H T π w) = if p = 0 then
      (2 : ℂ)⁻¹ • ∑ i, ∑ j, evenPolynomial H T (pderiv l (π i j)) *
        (momentum H T i * momentum H T j) + evenPolynomial H T (pderiv l w) else 0 := by
    rw [density, map_add, map_smul, map_sum, partial_even]
    simp only [map_sum, h]
    split_ifs <;> simp
  rw [euler_partial _ _ _ fun p h0 => by rw [hp, ite_eq_right h0], hp, ite_eq_left rfl]

include hd he in
/-- The variational derivative in the momentum `η_a`. -/
theorem euler_momentum (hπ : ∀ i j, π i j = -π j i) (a : β) :
    Operator.euler _ (.inr a) (density H T π w) =
      ∑ i, momentum H T i * evenPolynomial H T (π a i) := by
  have h (i j : β) (p : Fin H → ℕ) : Operator.partialJet _ (.inr a) p
      (evenPolynomial H T (π i j) * (momentum H T i * momentum H T j)) =
        (if i = a ∧ 0 = p then momentum H T j * evenPolynomial H T (π i j) else 0) +
          if j = a ∧ 0 = p then momentum H T i * evenPolynomial H T (π j i) else 0 := by
    rw [even_central, mul_assoc, partial_momentum_mul hd he, partial_momentum_mul hd he,
      partial_even_momentum, hπ j i]
    split_ifs <;> simp [sub_eq_add_neg]
  have hp (p : Fin H → ℕ) : Operator.partialJet _ (.inr a) p (density H T π w) = if p = 0 then
      ∑ i, momentum H T i * evenPolynomial H T (π a i) else 0 := by
    rw [density, map_add, map_smul, map_sum, partial_even_momentum, add_zero]
    simp only [map_sum, h]
    by_cases hp : p = 0
    · subst hp
      simp only [and_true, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      simp [← two_smul ℂ, smul_smul]
    · simp [hp, Ne.symm hp]
  rw [euler_partial _ _ _ fun p h0 => by rw [hp, ite_eq_right h0], hp, ite_eq_left rfl]

include hd he in
/-- The classical bracket of the density with itself. -/
theorem selfBracket_density (hπ : ∀ i j, π i j = -π j i) :
    (cotangent H T fun _ : β => false).selfBracket (density H T π w) =
      (cotangent H T fun _ : β => false).localClass
        (∑ i, ∑ j, ∑ k, momentum H T i * momentum H T j * momentum H T k *
            evenPolynomial H T (∑ l, π l i * pderiv l (π j k)) +
          (2 : ℂ) • ∑ i, momentum H T i * evenPolynomial H T (∑ l, π l i * pderiv l w)) := by
  have hm (x y : Alg (cotangentOdd H T fun _ : β => false) H) (P Q : MvPolynomial β ℂ) :
      x * evenPolynomial H T P * (evenPolynomial H T Q * y) =
        x * y * evenPolynomial H T (P * Q) := by
    rw [mul_assoc, ← mul_assoc (evenPolynomial H T P), ← map_mul, even_central, mul_assoc]
  have h (l : β) : Operator.euler _ (.inr l) (density H T π w) *
      Operator.euler _ (.inl l) (density H T π w) =
    (2 : ℂ)⁻¹ • ∑ i, ∑ j, ∑ k, momentum H T i * momentum H T j * momentum H T k *
      evenPolynomial H T (π l i * pderiv l (π j k)) +
    ∑ i, momentum H T i * evenPolynomial H T (π l i * pderiv l w) := by
    rw [euler_momentum hd he hπ, euler_X, mul_add, mul_smul_comm, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, hm, map_mul, mul_assoc]
  rw [selfBracket_cotangent hd (density_homogeneous hd he)]
  congr 1
  simp only [h, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_smul]
  rw [mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul]
  simp only [map_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (congrArg _ Finset.sum_comm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

end Density

section Detection

section Partial

variable {ι : Type} (odd : ι → Bool) (i : ι)

theorem partial_one (p : Fin H → ℕ) : Operator.partialJet odd i p 1 = 0 := by
  simpa using partialJet_scalar odd i p 1

/-- The derivative in a field without derivatives commutes with the total derivatives. -/
theorem partial_derivative (a : Fin H) (x : Alg odd H) :
    Operator.partialJet odd i 0 ((derivatives odd H).D a x) =
      (derivatives odd H).D a (Operator.partialJet odd i 0 x) := by
  refine derivation_derivative _ _ _ _ (fun j p a => ?_) a x
  have h : (derivatives odd H).D a 1 = 0 := by simpa using derivative_scalar (H := H) odd a 1
  rw [ite_eq_right (by simp)]
  split_ifs
  · exact h.symm
  · exact (map_zero _).symm

end Partial

omit [Fintype β]

/-- The polynomial in the fields `X` which remains if all momenta and all derivatives of fields are
replaced by zero. -/
def body (H T : ℕ) : Alg (cotangentOdd H T fun _ : β => false) H →ₐ[ℂ] MvPolynomial β ℂ :=
  lift _ (fun i p => Sum.elim (fun j => if p = 0 then X j else 0) (fun _ => 0) i) (by
    rintro (i | i) (j | j) p q
    · change _ = (1 : ℂ) • _
      rw [one_smul, mul_comm]
    all_goals simp)

theorem body_even (P : MvPolynomial β ℂ) : body H T (evenPolynomial H T P) = P := by
  have h : (body H T).comp (evenPolynomial H T) = AlgHom.id ℂ (MvPolynomial β ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change body H T (evenPolynomial H T (X i)) = X i
    rw [evenPolynomial, centralEval_X, body, lift_jet]
    simp
  exact AlgHom.congr_fun h P

theorem body_momentum (i : β) : body H T (momentum H T i) = 0 := lift_jet _ _ _ _ _

theorem body_derivative (a : Fin H) (x : Alg (cotangentOdd H T fun _ : β => false) H) :
    body H T ((derivatives _ H).D a x) = 0 := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero]
  | j i p =>
    rw [step, body, lift_jet]
    rcases i with i | i <;> simp
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

variable {x : Alg (cotangentOdd H T fun _ : β => false) H}
  (h : (cotangent H T fun _ : β => false).localClass x = 0) (i : β)

include h in
/-- The derivatives in the momenta act on interactions. -/
theorem partial_class : (cotangent H T fun _ : β => false).localClass
    (Operator.partialJet _ (.inr i) 0 x) = 0 :=
  PairingData.localClass_detect (cotangent H T fun _ : β => false)
    ((cotangent H T fun _ : β => false).localClass ∘ₗ
      Operator.partialJet (cotangent H T fun _ : β => false).odd (.inr i) 0)
    (fun a x => (congrArg _ (partial_derivative _ _ a x)).trans
      (PairingData.localClass_derivative _ a _))
    (by rw [LinearMap.comp_apply, partial_one, map_zero]) h

include h in
theorem partial_body : body H T (Operator.partialJet _ (.inr i) 0 x) = 0 :=
  PairingData.localClass_detect (cotangent H T fun _ : β => false)
    ((body H T).toLinearMap ∘ₗ Operator.partialJet _ (.inr i) 0)
    (fun a x => (congrArg _ (partial_derivative _ _ a x)).trans (body_derivative a _))
    (by rw [LinearMap.comp_apply, partial_one, map_zero]) h

/-- The derivative in `η_i` of a sum with the momenta in front. -/
theorem partial_sum [Fintype β] (hd : 0 < H + T) (he : Even (H + T))
    (y : β → Alg (cotangentOdd H T fun _ : β => false) H) :
    Operator.partialJet _ (.inr i) 0 (∑ j, momentum H T j * y j) =
      y i - ∑ j, momentum H T j * Operator.partialJet _ (.inr i) 0 (y j) := by
  simp only [map_sum, partial_momentum_mul hd he, and_true, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Detection

/-- A derivation of the polynomials in terms of its values on the variables. -/
theorem derivation_eq (D : Derivation ℂ (MvPolynomial β ℂ) (MvPolynomial β ℂ))
    (P : MvPolynomial β ℂ) : D P = ∑ l, D (X l) * pderiv l P := by
  have h : D = ∑ l, D (X l) • pderiv l := derivation_ext fun i => by
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ l, _), map_sum, Finset.sum_apply]
    simp [Derivation.coeFnAddMonoidHom_apply, Pi.single_apply]
  conv_lhs => rw [h, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

section Linear

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis β ℂ L)

/-- An element of `L` as a linear function on the dual space, in the coordinates of a basis. -/
def linear : L →ₗ[ℂ] MvPolynomial β ℂ := b.constr ℂ X

theorem linear_apply (x : L) : linear b x = ∑ k, C (b.repr x k) * X k := by
  simp only [linear, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, C_mul']

/-- The action of `x ∈ L` on the polynomial functions on the dual space, the derivation with
`y ↦ ⁅x, y⁆` on the linear functions. -/
def coadjoint (x : L) : Derivation ℂ (MvPolynomial β ℂ) (MvPolynomial β ℂ) :=
  mkDerivation ℂ fun j => linear b ⁅x, b j⁆

omit [Fintype β] in
theorem coadjoint_linear (x y : L) : coadjoint b x (linear b y) = linear b ⁅x, y⁆ := by
  have h : (coadjoint b x).toLinearMap ∘ₗ linear b = linear b ∘ₗ LieAlgebra.ad ℂ L x :=
    b.ext fun j => by simp [coadjoint, linear]
  exact LinearMap.congr_fun h y

variable {B : LinearMap.BilinForm ℂ L} (hB : B.Nondegenerate)

/-- The quadratic Casimir function `∑ b_i b^i` of a nondegenerate form; `b^i` is the dual basis. -/
def casimir : MvPolynomial β ℂ := ∑ i, linear b (b i) * linear b (B.dualBasis hB b i)

/-- The Casimir function of an invariant form is invariant. -/
theorem coadjoint_casimir (hi : B.lieInvariant L) (x : L) : coadjoint b x (casimir b hB) = 0 := by
  have h1 (i : β) : linear b ⁅x, B.dualBasis hB b i⁆ =
      ∑ j, B ⁅x, B.dualBasis hB b i⁆ (b j) • linear b (B.dualBasis hB b j) := by
    conv_lhs => rw [← (B.dualBasis hB b).sum_repr ⁅x, _⁆]
    simp only [LinearMap.BilinForm.dualBasis_repr_apply, map_sum, map_smul]
  have h2 (i : β) : linear b ⁅x, b i⁆ =
      -∑ j, B ⁅x, B.dualBasis hB b j⁆ (b i) • linear b (b j) := by
    have h (j : β) : B ⁅x, B.dualBasis hB b j⁆ (b i) = -b.repr ⁅x, b i⁆ j := by
      rw [hi, ← b.sum_repr ⁅x, b i⁆, map_sum]
      simp only [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b.sum_repr]
    conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
    simp only [h, neg_smul, Finset.sum_neg_distrib, neg_neg, map_sum, map_smul]
  simp only [casimir, map_sum, Derivation.leibniz, coadjoint_linear, smul_eq_mul,
    Finset.sum_add_distrib, h1, h2, mul_neg, Finset.mul_sum, mul_smul_comm, Finset.sum_neg_distrib]
  rw [add_neg_eq_zero, Finset.sum_comm]
  simp only [mul_comm]

end Linear

end Poisson

variable {β : Type} [Fintype β] {H T : ℕ} {π : β → β → MvPolynomial β ℂ} {w : MvPolynomial β ℂ}

/-- **Poisson sigma models.** Let `{X_i, X_j} = π i j` satisfy the Jacobi identity
`{{X_j, X_k}, X_i} + cyclic = 0` and let `w` be a Casimir function, `{w, X_i} = 0`. Then
`½ ∑ π^{ij}(X) η_i η_j + w(X)` defines a theory if `H+T` is even and `T ≥ 2`. -/
theorem poissonSigma (hT : 2 ≤ T) (he : Even (H + T)) (hπ : ∀ i j, π i j = -π j i)
    (hJ : ∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
      π l k * pderiv l (π i j)) = 0)
    (hw : ∀ i, ∑ l, π l i * pderiv l w = 0) :
    (cotangent H T fun _ : β => false).Consistent (Poisson.density H T π w) := by
  have hd : 0 < H + T := by omega
  refine PairingData.consistent_of_classical _ hT (cotangent_compatible H T _)
    (Poisson.density_homogeneous hd he) ?_
  rw [Poisson.selfBracket_density hd he hπ,
    sum_jacobi (Poisson.momentum H T) (Poisson.momentum_commute hd he)]
  · simp only [hw, map_zero, mul_zero, Finset.sum_const_zero, smul_zero, add_zero]
  · intro i j k
    rw [← map_add, ← map_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hJ, map_zero]

/-- The conditions of `poissonSigma` are necessary: an antisymmetric matrix `π` and a polynomial `w`
define a theory only if `π` is a Poisson bivector and `w` a Casimir function. For `w = 0` the second
condition is empty. -/
theorem poissonSigma_iff (hT : 2 ≤ T) (he : Even (H + T)) (hπ : ∀ i j, π i j = -π j i) :
    (cotangent H T fun _ : β => false).Consistent (Poisson.density H T π w) ↔
      (∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
        π l k * pderiv l (π i j)) = 0) ∧ ∀ i, ∑ l, π l i * pderiv l w = 0 := by
  have hd : 0 < H + T := by omega
  refine ⟨fun h => ?_, fun h => poissonSigma hT he hπ h.1 h.2⟩
  have h := (PairingData.consistent_iff_classical _ hT (cotangent_compatible H T _)
    (Poisson.density_homogeneous hd he)).mp h
  rw [Poisson.selfBracket_density hd he hπ] at h
  simp only [mul_assoc, ← Finset.mul_sum] at h
  constructor
  · intro i j k
    have hs (i j k : β) : ∑ l, π l i * pderiv l (π k j) = -∑ l, π l i * pderiv l (π j k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hπ k j, map_neg, mul_neg]
    have h3 := Poisson.partial_body (Poisson.partial_class (Poisson.partial_class h i) j) k
    simp only [map_add, map_smul, Poisson.partial_sum _ hd he, map_sub, mul_zero, sub_zero,
      Poisson.partial_even_momentum, Finset.sum_const_zero, Poisson.body_even, smul_zero, add_zero,
      hs i j k, hs j k i, hs k i j] at h3
    simp only [Finset.sum_add_distrib]
    refine (mul_eq_zero.mp (?_ : (2 : MvPolynomial β ℂ) * _ = 0)).resolve_left two_ne_zero
    linear_combination h3
  · intro i
    have h1 := Poisson.partial_body h i
    simp only [map_add, map_smul, Poisson.partial_sum _ hd he, map_sub, mul_zero, sub_zero,
      Poisson.partial_even_momentum, Finset.sum_const_zero, Poisson.body_even, map_mul, zero_mul,
      map_sum (Poisson.body H T), Poisson.body_momentum, zero_add] at h1
    exact (smul_eq_zero.mp h1).resolve_left two_ne_zero

/-- **Poisson sigma models**, for a Poisson bracket on the polynomials which is given by the
derivations `D i = {X_i, ·}`. The potential `w` is annihilated by all `D i`. -/
theorem poissonSigma_bracket (hT : 2 ≤ T) (he : Even (H + T))
    {D : β → Derivation ℂ (MvPolynomial β ℂ) (MvPolynomial β ℂ)}
    (hD : ∀ i j, D i (X j) = -D j (X i))
    (hJ : ∀ i j k, D i (D j (X k)) + D j (D k (X i)) + D k (D i (X j)) = 0)
    (hw : ∀ i, D i w = 0) :
    (cotangent H T fun _ : β => false).Consistent
      (Poisson.density H T (fun i j => D i (X j)) w) := by
  have h (i : β) (P : MvPolynomial β ℂ) : ∑ l, D l (X i) * pderiv l P = -D i P := by
    rw [Poisson.derivation_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hD, neg_mul]
  refine poissonSigma hT he hD (fun i j k => ?_) fun i => by rw [h, hw, neg_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h, h, h, ← neg_add, ← neg_add, hJ, neg_zero]

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis β ℂ L)

/-- **BF theory with a potential.** Let `L` be a Lie algebra with a basis `b_i`. The linear bracket
`{X_i, X_j} = ⁅b_i, b_j⁆` on the dual space and an invariant polynomial `w` define a theory if `H+T`
is even and `T ≥ 2`. -/
theorem poissonSigma_lie (hT : 2 ≤ T) (he : Even (H + T)) (hw : ∀ x, Poisson.coadjoint b x w = 0) :
    (cotangent H T fun _ : β => false).Consistent
      (Poisson.density H T (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k) w) := by
  have h (i j : β) : Poisson.coadjoint b (b i) (X j) = ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k :=
    (mkDerivation_X _ _ _).trans (Poisson.linear_apply b _)
  simp only [← h]
  refine poissonSigma_bracket hT he (fun i j => ?_) (fun i j k => ?_) fun i => hw _
  · rw [h, h, ← Poisson.linear_apply, ← Poisson.linear_apply, ← lie_skew, map_neg]
  · simp only [h, ← Poisson.linear_apply, Poisson.coadjoint_linear]
    rw [← map_add, ← map_add, lie_jacobi, map_zero]

/-- **BF theory with a cosmological term.** For a nondegenerate invariant form on `L` the potential
can be any multiple of the quadratic Casimir function. -/
theorem poissonSigma_cosmological (hT : 2 ≤ T) (he : Even (H + T)) {B : LinearMap.BilinForm ℂ L}
    (hB : B.Nondegenerate) (hi : B.lieInvariant L) (c : ℂ) :
    (cotangent H T fun _ : β => false).Consistent
      (Poisson.density H T (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k)
        (c • Poisson.casimir b hB)) :=
  poissonSigma_lie b hT he fun x => by
    rw [Derivation.map_smul, Poisson.coadjoint_casimir b hB hi, smul_zero]

end Lie

section Matrix

variable {m : β → β → ℂ} (hm : ∀ i j, m i j = -m j i)

include hm

/-- A constant bracket `{X_i, X_j} = m i j`. -/
theorem poissonSigma_constant (hT : 2 ≤ T) (he : Even (H + T))
    (hw : ∀ i, ∑ l, C (m l i) * pderiv l w = 0) :
    (cotangent H T fun _ : β => false).Consistent
      (Poisson.density H T (fun i j => C (m i j)) w) :=
  poissonSigma hT he (fun i j => by rw [hm, map_neg]) (fun i j k => by simp) hw

/-- The log-canonical bracket `{X_i, X_j} = m i j X_i X_j`. -/
theorem poissonSigma_logCanonical (hT : 2 ≤ T) (he : Even (H + T))
    (hw : ∀ i, ∑ l, C (m l i) * X l * X i * pderiv l w = 0) :
    (cotangent H T fun _ : β => false).Consistent
      (Poisson.density H T (fun i j => C (m i j) * X i * X j) w) := by
  refine poissonSigma hT he (fun i j => by rw [hm, map_neg]; ring) (fun i j k => ?_) hw
  have h (i j k : β) : ∑ l, C (m l i) * X l * X i * pderiv l (C (m j k) * X j * X k) =
      C (m j k * (m j i + m k i)) * X i * X j * X k := by
    have hd (l : β) : pderiv l (C (m j k) * X j * X k) = C (m j k) *
        ((if l = j then X k else 0) + if l = k then X j else 0) := by
      rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X]
      simp only [Pi.single_apply, eq_comm (a := l)]
      split_ifs <;> simp
    simp only [hd, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_mul, map_add]
    ring
  simp only [Finset.sum_add_distrib, h]
  rw [hm k i, hm j i, hm k j]
  simp only [map_mul, map_add, map_neg]
  ring

end Matrix

end HTProof.Pairing.Examples
end
