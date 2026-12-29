module

public import HTProof.Examples.Consistency
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Gauge theories of BF type

Layer D, statement D6 of `SPEC.md`. Let `L` be a finite-dimensional complex Lie algebra with basis
`b_a` and structure constants `f`, and `V` a finite-dimensional representation with basis `e_i` and
matrices `ρ_a`. The fields are odd ghosts `c^a`, even matter fields `X^i` and their momenta `b_a`,
`b_i`. The density (`GaugeTheory.density`)

  `F = ½ ∑ f^a_{pq} b_a c^p c^q + ∑ ρ_a^i_j b_i c^a X^j + W`

couples the BF theory of `L` to matter in `V`, with a density `W` in the jets of `c` and `X`. On
`c` and `X` its BRST charge is `𝒬 c = ½ [c, c]`, `𝒬 X = [c, X]`, and `𝒬² = 0` by the Jacobi identity
and because `V` is a representation (`GaugeTheory.charge_variation`). If `F` defines a theory, then
`𝒬 W` is a total derivative, up to a constant (`gauge_classical`). With a topological direction this
is also sufficient (`gauge_iff`). So `F` defines a theory for `T ≥ 1`

* if `W = 0` (`gauge_matter`, and `gauge_pure` without matter);
* if `H+T` is even and `W = w(X) + ½ ∑_z K_z(c, ∂_z c)`, with an invariant polynomial `w` and
  invariant bilinear forms `K_z` (`gauge_superpotential`). Here
  `𝒬 (½ K(c, ∂c)) = - ∂ K(c, [c, c]) / 12` (`GaugeTheory.charge_chernSimons`).

Without a topological direction the same holds if in the given bases the brackets of `L` with `L`
and with `V` raise a height (`gauge_nilpotent_iff`, `gauge_nilpotent`,
`gauge_nilpotent_superpotential`). Every nilpotent representation has such a basis
(`GaugeTheory.exists_triangular`). So every nilpotent `L` and `V` have bases which give a theory in
every dimension (`exists_gauge_nilpotent`). For other `L` and `V` and `T = 0` only the necessary
condition is proved here. It is not sufficient, because there can be an anomaly at one loop, for
example for one charged field (`abelian_single`). The exact condition for all `L` and `V` is in
`HolomorphicGaugeExact.lean`.

The densities are the interactions of the following theories.

* `(H,T) = (1,1)`: the holomorphic-topological twist of three-dimensional `N=2` gauge theory with
  chiral multiplets in `V`, superpotential `w` and Chern–Simons level `K`.
* `(0,2)`: the topological B-twist of two-dimensional `N=(2,2)` gauge theory with chiral multiplets
  in `V` and superpotential `w`. Without matter it is two-dimensional BF theory.
* `(0,3)` and `(0,4)`: BF theory in three and four dimensions, coupled to matter.
* `(1,2)` and `(2,1)`: the holomorphic-topological twists of four-dimensional `N=2` and
  five-dimensional `N=1` gauge theory with hypermultiplets in `V ⊕ V*`, in five dimensions without
  a cubic Chern–Simons term, which is in `CubicLevel.lean`. It cannot be zero for `U(1)` with an odd
  number of hypermultiplets of charge one, and for `SU(N)`, `N ≥ 3`, with an odd number of
  fundamental flavours (Intriligator–Morrison–Seiberg, hep-th/9702198, sections 2.1 and 2.2).
* `(2,0)`: the holomorphic twist of four-dimensional `N=1` gauge theory. Up to the signs of `b` and
  `c` the action is that of Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, sections "Twisted
  Gauge Theory as a Holomorphic BF Theory" and "Twisted SQCD". The cases `(1,1)` and `(0,2)` are its
  analogues in Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, section "Lower-Dimensional Analogues and
  Other Generalizations". The restriction to nilpotent `L` and `V` leaves for a compact gauge group
  only abelian groups with neutral matter. The general case is in `HolomorphicGaugeExact.lean`.

For the complexified Lie algebra of a compact group and `w = 0`, `K = 0` Elliott–Safronov–Williams
(arXiv:2002.10517, Theorems 9.3, 10.1, 10.8, 11.1 and 12.5) prove that these are perturbatively
equivalent to the twisted theories, as classical theories. The action with `w` and `K` for `(1,1)`
is equation (3.32) of Costello–Dimofte–Gaiotto, arXiv:2005.00083. None of this is formalized here.
The level `K` is any invariant complex form. For a compact group it is integral or half-integral,
depending on `V` (Aharony–Hanany–Intriligator–Seiberg–Strassler, hep-th/9703110, section 2.4), which
perturbation theory does not see.

Existence for `T ≥ 1` was proved before in Costello's formalism: by Gwilliam–Williams
(arXiv:1910.05230, Theorem 5.1) for `(1,1)`, for BF theory of a Lie or `L∞` algebra with a
nondegenerate invariant pairing and its chiral deformations, such as the levels, by Wang–Williams
(arXiv:2407.08667v3, Theorem 3.27) for all classical theories with `T ≥ 2`, and at one loop by
Gwilliam–Rabinovich–Williams (arXiv:2107.06734, Theorem 5.1) for every `T ≥ 1`. For BF theories
graphs with more loops do not appear, as they note (section 1). This is well known, and
Gwilliam–Williams (section 1.1) refer to Cattaneo and Mnev for it. The reason is that each term has
at most one momentum. The twists were studied by Aganagic–Costello–McNamara–Vafa (arXiv:1706.09977)
for `(1,1)`, Kapustin (hep-th/0612119) for `(1,2)`, and Johansen (hep-th/9403017) and Costello
(arXiv:1111.4234) for `(2,0)`. For `(2,1)` see Elliott–Safronov–Williams, who cite Källén–Zabzine
(arXiv:1202.1956).

The free theory is a cotangent theory, so it is nondegenerate (`cotangent_nondegenerate`). The
proofs use the graded Lie algebra `A ⊗ L` for an algebra `A`, in components
(`GaugeTheory.bracket`), and its action on `A ⊗ V`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial

namespace GaugeTheory

section Bilinear

variable {A α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Ring A] [Algebra ℂ A]

/-- The bilinear expression `∑ k_{pq} x^p y^q` with scalar coefficients. -/
def bilin (k : α → β → ℂ) (x : α → A) (y : β → A) : A := ∑ p, ∑ q, k p q • (x p * y q)

/-- The trilinear expression `∑ k_{pqr} x^p y^q z^r` with scalar coefficients. -/
def trilin (k : α → β → γ → ℂ) (x : α → A) (y : β → A) (z : γ → A) : A :=
  ∑ p, ∑ q, ∑ r, k p q r • (x p * y q * z r)

theorem bilin_smul_left (k : α → β → ℂ) (c : ℂ) (x : α → A) (y : β → A) :
    bilin k (fun p => c • x p) y = c • bilin k x y := by
  simp only [bilin, Finset.smul_sum, smul_mul_assoc, smul_comm c]

theorem bilin_smul_right (k : α → β → ℂ) (c : ℂ) (x : α → A) (y : β → A) :
    bilin k x (fun q => c • y q) = c • bilin k x y := by
  simp only [bilin, Finset.smul_sum, mul_smul_comm, smul_comm c]

/-- Exchange the arguments when their components commute up to a sign. -/
theorem bilin_swap (k : α → β → ℂ) {ε : ℂ} {x : α → A} {y : β → A}
    (h : ∀ p q, x p * y q = ε • (y q * x p)) :
    bilin k x y = ε • bilin (fun q p => k p q) y x := by
  rw [bilin, bilin, Finset.sum_comm]
  simp only [Finset.smul_sum, h, smul_comm ε]

theorem trilin_swap (k : α → β → γ → ℂ) {ε : ℂ} {x : α → A} {y : β → A} (z : γ → A)
    (h : ∀ p q, x p * y q = ε • (y q * x p)) :
    trilin k x y z = ε • trilin (fun q p r => k p q r) y x z := by
  rw [trilin, trilin, Finset.sum_comm]
  simp only [Finset.smul_sum, h, smul_mul_assoc, smul_comm ε]

theorem bilin_left (k : γ → δ → ℂ) (l : γ → α → β → ℂ) (x : α → A) (y : β → A) (z : δ → A) :
    bilin k (fun i => bilin (l i) x y) z = trilin (fun p q r => ∑ i, k i r * l i p q) x y z := by
  simp only [bilin, trilin, Finset.sum_mul, Finset.smul_sum, Finset.sum_smul, smul_mul_assoc,
    smul_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_comm

theorem bilin_right (k : α → δ → ℂ) (l : δ → β → γ → ℂ) (x : α → A) (y : β → A) (z : γ → A) :
    bilin k x (fun j => bilin (l j) y z) = trilin (fun p q r => ∑ j, k p j * l j q r) x y z := by
  simp only [bilin, trilin, Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, mul_smul_comm,
    smul_smul, mul_assoc]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm_cycle.symm

/-- A twisted derivation of a bilinear expression. -/
theorem derivation_bilin (f : A →ₗ[ℂ] A) (σ : A →ₐ[ℂ] A)
    (hf : ∀ u v, f (u * v) = f u * v + σ u * f v) (k : α → β → ℂ) {ε : ℂ} {x : α → A}
    (hx : ∀ p, σ (x p) = ε • x p) (y : β → A) :
    f (bilin k x y) = bilin k (fun p => f (x p)) y + ε • bilin k x fun q => f (y q) := by
  simp only [bilin, map_sum, map_smul, hf, hx, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_mul_assoc, smul_comm ε]

/-- A bilinear expression depends only on the entries whose coefficients are not zero. -/
theorem bilin_congr {k : α → β → ℂ} {x x' : α → A} {y y' : β → A}
    (h : ∀ p q, k p q ≠ 0 → x p = x' p ∧ y q = y' q) : bilin k x y = bilin k x' y' := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h0 : k p q = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [(h p q h0).1, (h p q h0).2]

/-- A trilinear expression depends only on the entries whose coefficients are not zero. -/
theorem trilin_congr {k : α → β → γ → ℂ} {x x' : α → A} {y y' : β → A} {z z' : γ → A}
    (h : ∀ p q r, k p q r ≠ 0 → x p = x' p ∧ y q = y' q ∧ z r = z' r) :
    trilin k x y z = trilin k x' y' z' := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  by_cases h0 : k p q r = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [(h p q r h0).1, (h p q r h0).2.1, (h p q r h0).2.2]

theorem bilin_mem (S : Subalgebra ℂ A) (k : α → β → ℂ) {x : α → A} {y : β → A}
    (h : ∀ p q, k p q ≠ 0 → x p ∈ S ∧ y q ∈ S) : bilin k x y ∈ S := by
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  by_cases h0 : k p q = 0
  · rw [h0, zero_smul]
    exact zero_mem S
  · exact S.smul_mem (S.mul_mem (h p q h0).1 (h p q h0).2) _

end Bilinear

section Bracket

variable {A α γ L M : Type*} [Fintype α] [Fintype γ] [Ring A] [Algebra ℂ A] [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]

theorem sum_coord (m : Module.Basis γ ℂ M) (f : M →ₗ[ℂ] ℂ) (v : M) :
    ∑ i, f (m i) * m.repr v i = f v := by
  conv_rhs => rw [← m.sum_repr v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

variable [LieRingModule L M] (b : Module.Basis α ℂ L) (m : Module.Basis γ ℂ M)

/-- The bracket of `A ⊗ L` with `A ⊗ M` in components, `[x, y]^i = ∑ ρ_a^i_j x^a y^j`. -/
abbrev bracket (x : α → A) (y : γ → A) (i : γ) : A := bilin (fun a j => m.repr ⁅b a, m j⁆ i) x y

/-- A bilinear form on `L`, extended to `A ⊗ L` by `K(x, y) = ∑ K(b_p, b_q) x^p y^q`. -/
abbrev form (K : LinearMap.BilinForm ℂ L) (x y : α → A) : A :=
  bilin (fun p q => K (b p) (b q)) x y

/-- The bracket of `A ⊗ L` is graded antisymmetric. -/
theorem bracket_swap {ε : ℂ} {x y : α → A} (h : ∀ p q, x p * y q = ε • (y q * x p)) (i : α) :
    bracket b b x y i = -ε • bracket b b y x i := by
  rw [bracket, bilin_swap _ h, bracket, bilin, bilin, neg_smul, ← smul_neg]
  simp only [← Finset.sum_neg_distrib, ← neg_smul, ← Finsupp.neg_apply, ← map_neg, lie_skew]

/-- **The change of `½ [x, x]`** if an odd element `y` is added to the odd element `x`. -/
theorem bracket_change {x y : α → A} (h : ∀ p q, y p * x q = (-1 : ℂ) • (x q * y p)) (i : α) :
    (2 : ℂ)⁻¹ • bracket b b (x + y) (x + y) i - (2 : ℂ)⁻¹ • bracket b b x x i =
      bracket b b x y i + (2 : ℂ)⁻¹ • bracket b b y y i := by
  have h1 : bracket b b (x + y) (x + y) i = bracket b b x x i + bracket b b x y i +
      (bracket b b y x i + bracket b b y y i) := by
    simp only [bilin, Pi.add_apply, add_mul, mul_add, smul_add, Finset.sum_add_distrib]
    abel
  rw [h1, bracket_swap b h i]
  module

section Form

variable {b} {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆)

include hK

/-- An invariant form on `L` is invariant on `A ⊗ L`. -/
theorem form_bracket (x y z : α → A) :
    form b K (bracket b b x y) z = form b K x (bracket b b y z) := by
  refine (bilin_left _ _ x y z).trans (Eq.trans ?_ (bilin_right _ _ x y z).symm)
  refine congrArg (fun k => trilin k x y z) ?_
  funext p q r
  exact (sum_coord b (K.flip (b r)) ⁅b p, b q⁆).trans
    ((hK _ _ _).trans (sum_coord b (K (b p)) ⁅b q, b r⁆).symm)

/-- For an odd element `c` and an even derivation `D`, `K(c, D[c, c]) = 2 K([c, c], Dc)` and
`D K(c, [c, c]) = 3 K([c, c], Dc)`. -/
theorem form_derivation (D : A →ₗ[ℂ] A) (hD : ∀ u v, D (u * v) = D u * v + u * D v) {c : α → A}
    (hc : ∀ p q, D (c p) * c q = (-1 : ℂ) • (c q * D (c p))) :
    form b K c (fun q => D (bracket b b c c q)) =
        (2 : ℂ) • form b K (bracket b b c c) (fun q => D (c q)) ∧
      D (form b K c (bracket b b c c)) = (3 : ℂ) • form b K (bracket b b c c) fun q => D (c q) := by
  have h0 (p : α) : AlgHom.id ℂ A (c p) = (1 : ℂ) • c p := (one_smul ℂ _).symm
  have h1 : bracket b b (fun q => D (c q)) c = bracket b b c fun q => D (c q) := by
    funext q
    rw [bracket_swap b hc, neg_neg, one_smul]
  have h2 : form b K c (fun q => D (bracket b b c c q)) =
      (2 : ℂ) • form b K (bracket b b c c) (fun q => D (c q)) := by
    rw [form_bracket hK, ← bilin_smul_right]
    refine congrArg (bilin _ c) (funext fun q => ?_)
    refine (derivation_bilin D (AlgHom.id ℂ A) hD _ h0 c).trans ?_
    linear_combination (norm := module) congrFun h1 q
  have h3 : form b K (fun q => D (c q)) (bracket b b c c) =
      form b K (bracket b b c c) fun q => D (c q) := by
    rw [← form_bracket hK, h1, form_bracket hK, h1, ← form_bracket hK]
  refine ⟨h2, (derivation_bilin D (AlgHom.id ℂ A) hD _ h0 _).trans ?_⟩
  linear_combination (norm := module) h2 + h3

end Form

variable [LieModule ℂ L M]

theorem bracket_right (x y : α → A) (z : γ → A) (i : γ) : bracket b m x (bracket b m y z) i =
    trilin (fun p q r => m.repr ⁅b p, ⁅b q, m r⁆⁆ i) x y z := by
  refine (bilin_right _ _ x y z).trans (congrArg (fun k => trilin k x y z) ?_)
  funext p q r
  exact sum_coord m ((m.coord i).comp (LieModule.toEnd ℂ L M (b p))) ⁅b q, m r⁆

theorem bracket_left (x y : α → A) (z : γ → A) (i : γ) : bracket b m (bracket b b x y) z i =
    trilin (fun p q r => m.repr ⁅⁅b p, b q⁆, m r⁆ i) x y z := by
  refine (bilin_left _ _ x y z).trans (congrArg (fun k => trilin k x y z) ?_)
  funext p q r
  exact sum_coord b ((m.coord i).comp
    ((LieModule.toEnd ℂ L M : L →ₗ[ℂ] Module.End ℂ M).flip (m r))) ⁅b p, b q⁆

/-- The graded Jacobi identity of `A ⊗ L`, acting on `A ⊗ M`. -/
theorem jacobi {ε : ℂ} {x y : α → A} (h : ∀ p q, x p * y q = ε • (y q * x p)) (z : γ → A) (i : γ) :
    bracket b m x (bracket b m y z) i =
      bracket b m (bracket b b x y) z i + ε • bracket b m y (bracket b m x z) i := by
  rw [bracket_right, bracket_right, bracket_left,
    ← trilin_swap (fun p q r => m.repr ⁅b q, ⁅b p, m r⁆⁆ i) z h]
  simp only [trilin, ← Finset.sum_add_distrib, ← add_smul, ← Finsupp.add_apply, ← map_add,
    ← leibniz_lie]

variable {c : α → A} (hc : ∀ p q, c p * c q = (-1 : ℂ) • (c q * c p))

include hc

/-- An odd element acts with square `[c, [c, z]] = ½ [[c, c], z]`. -/
theorem bracket_square (z : γ → A) (i : γ) : bracket b m c (bracket b m c z) i =
    (2 : ℂ)⁻¹ • bracket b m (bracket b b c c) z i := by
  linear_combination (norm := module) (2 : ℂ)⁻¹ • jacobi b m hc z i

/-- The Jacobi identity for an odd element, `[c, [c, c]] = 0`. -/
theorem bracket_cubic (i : α)
    (h : ∀ p q, c p * bracket b b c c q = (1 : ℂ) • (bracket b b c c q * c p)) :
    bracket b b c (bracket b b c c) i = 0 := by
  linear_combination (norm := module) (2 / 3 : ℂ) • bracket_square b b hc c i +
    (1 / 3 : ℂ) • bracket_swap b h i

end Bracket

section Letters

/-- The ghosts `c^a` are odd and the matter fields `X^i` are even. -/
abbrev parity (α β : Type) : α ⊕ β → Bool := Sum.elim (fun _ => true) fun _ => false

variable {H T : ℕ} {α β : Type}

/-- The ghost `c^a`. -/
def ghost (a : α) : Alg (cotangentOdd H T (parity α β)) H := jet _ (.inl (.inl a)) 0

/-- The matter field `X^i`. -/
def matter (i : β) : Alg (cotangentOdd H T (parity α β)) H := jet _ (.inl (.inr i)) 0

/-- The momentum `b_a` of the ghost `c^a`. -/
def antighost (a : α) : Alg (cotangentOdd H T (parity α β)) H := jet _ (.inr (.inl a)) 0

/-- The momentum `b_i` of the matter field `X^i`. -/
def antimatter (i : β) : Alg (cotangentOdd H T (parity α β)) H := jet _ (.inr (.inr i)) 0

theorem ghost_odd (a : α) : Homogeneous (cotangentOdd H T (parity α β)) 1 (ghost a) :=
  homogeneous_jet (cotangentOdd H T (parity α β)) (.inl (.inl a)) 0

theorem matter_even (i : β) : Homogeneous (cotangentOdd H T (parity α β)) 0 (matter i) :=
  homogeneous_jet (cotangentOdd H T (parity α β)) (.inl (.inr i)) 0

theorem ghost_base (a : α) : ghost a ∈ baseJets H T (parity α β) := baseJets_jet _ 0

theorem matter_base (i : β) : matter i ∈ baseJets H T (parity α β) := baseJets_jet _ 0

section Signs

variable {ι : Type} {odd : ι → Bool} {x y : Alg odd H}

theorem anticommute (hx : Homogeneous odd 1 x) (hy : Homogeneous odd 1 y) :
    x * y = (-1 : ℂ) • (y * x) := by
  simpa using homogeneous_commute hx hy

theorem even_central {k : ℕ} (hk : Even k) (hx : Homogeneous odd k x) (y : Alg odd H) :
    y * x = (1 : ℂ) • (x * y) := by
  rw [homogeneous_move hx, twist_even _ hk, one_smul]

theorem bilin_homogeneous {γ δ : Type} [Fintype γ] [Fintype δ] {k l : ℕ} (f : γ → δ → ℂ)
    {x : γ → Alg odd H} {y : δ → Alg odd H} (hx : ∀ p, Homogeneous odd k (x p))
    (hy : ∀ q, Homogeneous odd l (y q)) : Homogeneous odd (k + l) (bilin f x y) :=
  Homogeneous.sum _ fun p _ => Homogeneous.sum _ fun q _ => ((hx p).mul (hy q)).smul _

end Signs

theorem matter_commute (i j : β) :
    matter i * matter j = (matter j * matter i : Alg (cotangentOdd H T (parity α β)) H) := by
  simpa using even_central ⟨0, rfl⟩ (matter_even j) (matter i)

/-- A polynomial in the matter fields, without derivatives. -/
def polynomial : MvPolynomial β ℂ →ₐ[ℂ] Alg (cotangentOdd H T (parity α β)) H :=
  centralEval matter matter_commute

theorem polynomial_base (w : MvPolynomial β ℂ) : polynomial w ∈ baseJets H T (parity α β) :=
  Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact matter_base i) (centralEval_mem _ _ w)

theorem polynomial_even (w : MvPolynomial β ℂ) :
    Homogeneous (cotangentOdd H T (parity α β)) 0 (polynomial w) :=
  (fixed_centralEval _ matter_commute (reflectFields _ H)
    (fun i => (matter_even i).trans (one_smul ℂ _)) w).trans (one_smul ℂ _).symm

end Letters

section Charge

variable {H T : ℕ} {α β : Type} [Fintype α] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)

/-- The Chern–Simons term `½ ∑ K(b_p, b_q) c^p ∂_z c^q`. -/
def chernSimons (K : LinearMap.BilinForm ℂ L) (z : Fin H) :
    Alg (cotangentOdd H T (parity α β)) H :=
  (2 : ℂ)⁻¹ • ∑ p, ∑ q, K (b p) (b q) • (ghost p * (derivatives _ H).D z (ghost q))

theorem chernSimons_base (K : LinearMap.BilinForm ℂ L) (z : Fin H) :
    chernSimons b K z ∈ baseJets H T (parity α β) := by
  refine Subalgebra.smul_mem _ (bilin_mem _ _ fun p q _ => ⟨ghost_base p, ?_⟩) _
  rw [ghost, step]
  exact baseJets_jet _ _

theorem chernSimons_even (K : LinearMap.BilinForm ℂ L) (z : Fin H) :
    Homogeneous (cotangentOdd H T (parity α β)) 2 (chernSimons b K z) :=
  (bilin_homogeneous _ ghost_odd fun q => (ghost_odd q).derivative z).smul _

theorem potential_base (w : MvPolynomial β ℂ) (K : Fin H → LinearMap.BilinForm ℂ L) :
    polynomial w + ∑ z, chernSimons b (K z) z ∈ baseJets H T (parity α β) :=
  add_mem (polynomial_base w) (sum_mem fun z _ => chernSimons_base b (K z) z)

theorem potential_parity (he : Even (H + T)) (w : MvPolynomial β ℂ)
    (K : Fin H → LinearMap.BilinForm ℂ L) : Homogeneous (cotangentOdd H T (parity α β)) (H + T)
      (polynomial w + ∑ z, chernSimons b (K z) z) :=
  ((polynomial_even w).congr (by rw [pow_zero, he.neg_one_pow])).add <| Homogeneous.sum _
    fun z _ => (chernSimons_even b (K z) z).congr (by rw [even_two.neg_one_pow, he.neg_one_pow])

theorem square_even (a : α) : Homogeneous (cotangentOdd H T (parity α β)) 2
    (bracket b b ghost ghost a) := bilin_homogeneous _ ghost_odd ghost_odd

/-- **The cubic term** `-K(c, [c, c]) / 12`. The variation of the Chern–Simons term is its
derivative (`charge_chernSimons`). -/
def cubic (K : LinearMap.BilinForm ℂ L) : Alg (cotangentOdd H T (parity α β)) H :=
  (-12 : ℂ)⁻¹ • form b K ghost (bracket b b ghost ghost)

/-- The cubic term contains no momenta. -/
theorem cubic_base (K : LinearMap.BilinForm ℂ L) : cubic b K ∈ baseJets H T (parity α β) :=
  Subalgebra.smul_mem _ (bilin_mem _ _ fun p _ _ => ⟨ghost_base p,
    bilin_mem _ _ fun p q _ => ⟨ghost_base p, ghost_base q⟩⟩) _

/-- The cubic term is odd. -/
theorem cubic_odd (K : LinearMap.BilinForm ℂ L) :
    Homogeneous (cotangentOdd H T (parity α β)) 3 (cubic b K) :=
  (bilin_homogeneous (k := 1) (l := 2) _ ghost_odd (square_even b)).smul _

variable [Fintype β] (e : Module.Basis β ℂ V)

/-- The density of a gauge theory,
`½ ∑ f^a_{pq} b_a c^p c^q + ∑ ρ_a^i_j b_i c^a X^j + W`. -/
def density (W : Alg (cotangentOdd H T (parity α β)) H) : Alg (cotangentOdd H T (parity α β)) H :=
  ∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q) +
    ∑ i, antimatter i * ∑ a, ∑ j, e.repr ⁅b a, e j⁆ i • (ghost a * matter j) + W

/-- The BRST variations of the fields, `½ [c, c]` for the ghosts and `[c, X]` for the matter. -/
def variation : α ⊕ β → Alg (cotangentOdd H T (parity α β)) H :=
  Sum.elim (fun a => (2 : ℂ)⁻¹ • bracket b b ghost ghost a) (bracket b e ghost matter)

variable {W : Alg (cotangentOdd H T (parity α β)) H} (hW : W ∈ baseJets H T (parity α β))
  (hp : Homogeneous _ (H + T) W)

/-- The density of a gauge theory is linear in the momenta. -/
def data : MomentumData H T (parity α β) where
  Q := variation b e
  W := W
  baseQ
    | .inl _ => Subalgebra.smul_mem _ (bilin_mem _ _ fun p q _ => ⟨ghost_base p, ghost_base q⟩) _
    | .inr _ => bilin_mem _ _ fun p q _ => ⟨ghost_base p, matter_base q⟩
  baseW := hW
  parityQ
    | .inl a => (square_even b a).smul _
    | .inr _ => bilin_homogeneous (k := 1) (l := 0) _ ghost_odd matter_even
  parityW := hp

theorem density_data : (data b e hW hp).density = density b e W :=
  congrArg (· + W) (Fintype.sum_sum_type _)

/-- If `½ b[c, c] + b[c, X] + W` defines a theory, then `W` has the parity of `H+T`. -/
theorem extra_parity {W : Alg (cotangentOdd H T (parity α β)) H}
    (hB : (cotangent H T (parity α β)).Consistent (density b e W)) : Homogeneous _ (H + T) W := by
  have h1 := (data b e (zero_mem _) Homogeneous.zero).density_parity hB.pos
  rw [density_data] at h1
  have h2 : density b e W + (-1 : ℂ) • density b e 0 = W := by
    unfold density
    module
  rw [← h2]
  exact hB.homogeneous.add (h1.smul (-1))

/-- The BRST charge `𝒬` on the fields `c` and `X`, extended by zero to the momenta. On the momenta
the BRST charge of the theory is given by the variational derivatives of `F`, and in general it is
not zero. -/
def charge : Alg (cotangentOdd H T (parity α β)) H →ₗ[ℂ] Alg (cotangentOdd H T (parity α β)) H :=
  (data b e (zero_mem _) Homogeneous.zero).charge

theorem charge_mul (x y : Alg (cotangentOdd H T (parity α β)) H) :
    charge b e (x * y) = charge b e x * y + twist _ 1 x * charge b e y :=
  MomentumData.charge_mul _ x y

theorem charge_ghost (a : α) : charge b e (H := H) (T := T) (ghost a) =
    (2 : ℂ)⁻¹ • bracket b b ghost ghost a :=
  (MomentumData.charge_jet _ _ _).trans (iterD_zero _ _)

theorem charge_matter (i : β) : charge b e (H := H) (T := T) (matter i) =
    bracket b e ghost matter i :=
  (MomentumData.charge_jet _ _ _).trans (iterD_zero _ _)

theorem charge_derivative (z : Fin H) (x : Alg (cotangentOdd H T (parity α β)) H) :
    charge b e ((derivatives _ H).D z x) = (derivatives _ H).D z (charge b e x) := by
  rw [← iterD_single, ← iterD_single]
  exact MomentumData.charge_iterD _ _ x

/-- The BRST variation of a bilinear expression with a ghost in front. -/
theorem charge_bilin {γ : Type} [Fintype γ] (k : α → γ → ℂ)
    (y : γ → Alg (cotangentOdd H T (parity α β)) H) : charge b e (bilin k ghost y) =
      (2 : ℂ)⁻¹ • bilin k (bracket b b ghost ghost) y -
        bilin k ghost fun q => charge b e (y q) := by
  rw [derivation_bilin _ _ (charge_mul b e) k (ε := -1) fun p => by
    simpa using twist_homogeneous 1 (ghost_odd p), neg_one_smul, ← sub_eq_add_neg]
  simp only [charge_ghost, bilin_smul_left]

/-- **`𝒬² = 0` on the fields `c` and `X`**, by the Jacobi identity and because `V` is a
representation. -/
theorem charge_variation [LieModule ℂ L V] (i : α ⊕ β) :
    charge b e (H := H) (T := T) (variation b e i) = 0 := by
  have hc (p q : α) := anticommute (ghost_odd (H := H) (T := T) (β := β) p) (ghost_odd q)
  rcases i with a | i
  · have h := bracket_cubic b hc a fun p q => even_central even_two (square_even b q) (ghost p)
    have h' := bracket_square b b hc ghost a
    change charge b e ((2 : ℂ)⁻¹ • bilin _ ghost ghost) = 0
    rw [map_smul, charge_bilin]
    simp only [charge_ghost, bilin_smul_right]
    linear_combination (norm := module) (-2 : ℂ)⁻¹ • h' + (4 : ℂ)⁻¹ • h
  · change charge b e (bilin _ ghost matter) = 0
    rw [charge_bilin]
    simp only [charge_matter]
    exact sub_eq_zero.mpr (bracket_square b e hc matter i).symm

/-- `𝒬 f(X) = ∑ c^a (b_a f)(X)`, where `b_a ∈ L` acts on `f` by `b_a f = ∑ ρ_a^i_j X^j ∂_i f`. -/
theorem charge_function (f : MvPolynomial β ℂ) : charge b e (H := H) (T := T)
    (polynomial f) = ∑ a, ghost a * polynomial
      (∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i f) := by
  refine (derivation_centralEval matter matter_commute (charge b e) (twist _ 1)
    (charge_mul b e) (MomentumData.charge_scalar _) (fun i => ?_) (fun i j => ?_)
    f).trans ?_
  · simpa using twist_homogeneous 1 (matter_even i)
  · simpa using (even_central ⟨0, rfl⟩ (matter_even i) (charge b e (matter j))).symm
  · simp only [charge_matter, bilin, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul,
      ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm, polynomial,
      centralEval_X, mul_assoc]
    rw [Finset.sum_comm]

/-- An invariant polynomial in the matter fields is BRST closed. -/
theorem charge_polynomial {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0) :
    charge b e (H := H) (T := T) (polynomial w) = 0 := by
  simp only [charge_function, hw, map_zero, mul_zero, Finset.sum_const_zero]

variable {b}

/-- The BRST variation of the Chern–Simons term is a total derivative. -/
theorem charge_chernSimons {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆)
    (z : Fin H) : charge b e (H := H) (T := T) (chernSimons b K z) = (derivatives _ H).D z
      ((-12 : ℂ)⁻¹ • form b K ghost (bracket b b ghost ghost)) := by
  let D := (derivatives (cotangentOdd H T (parity α β)) H).D z
  have hd (q : α) : charge b e (D (ghost q)) = (2 : ℂ)⁻¹ • D (bracket b b ghost ghost q) :=
    (charge_derivative b e z _).trans (by rw [charge_ghost, map_smul])
  obtain ⟨h, h'⟩ := form_derivation (b := b) hK D ((derivatives _ H).leibniz z)
    fun p q => anticommute ((ghost_odd p).derivative z) (ghost_odd q)
  change charge b e ((2 : ℂ)⁻¹ • bilin _ ghost fun q => D (ghost q)) = D _
  rw [map_smul, map_smul, h', charge_bilin]
  simp only [hd, bilin_smul_right]
  linear_combination (norm := module) (-4 : ℂ)⁻¹ • h

/-- The cubic term in the variation of a Chern–Simons term is BRST closed, by the Jacobi
identity. -/
theorem charge_cubic {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆) :
    charge b e (H := H) (T := T) (cubic b K) = 0 := by
  let c : α → Alg (cotangentOdd H T (parity α β)) H := ghost
  let c₂ := bracket b b c c
  have hc (p q : α) : c p * c q = (-1 : ℂ) • (c q * c p) :=
    anticommute (ghost_odd p) (ghost_odd q)
  have h0 (y : α → Alg (cotangentOdd H T (parity α β)) H) (hy : ∀ a, y a = 0) :
      form b K c y = 0 := by
    simp only [bilin, hy, mul_zero, smul_zero, Finset.sum_const_zero]
  -- the Jacobi identity `[c, [c, c]] = 0`, and `𝒬 [c, c] = 0`
  have h1 (a : α) : bracket b b c c₂ a = 0 := bracket_cubic b hc a
    fun p q => even_central even_two (square_even b q) (ghost p)
  have h2 (a : α) : charge b e (c₂ a) = 0 := by
    refine (charge_bilin b e _ c).trans ?_
    simp only [c, charge_ghost, bilin_smul_right]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • h1 a -
      bracket_square b b hc c a
  have h3 : form b K c₂ c₂ = 0 := (form_bracket hK _ _ _).trans (h0 _ h1)
  have h4 : charge b e (form b K c c₂) = 0 := (charge_bilin b e _ c₂).trans
    ((congrArg₂ (fun x y => (2 : ℂ)⁻¹ • x - y) h3 (h0 _ h2)).trans (by rw [smul_zero, sub_zero]))
  exact (map_smul _ _ _).trans ((congrArg _ h4).trans (smul_zero _))

/-- An invariant polynomial and Chern–Simons terms are BRST closed up to a total derivative. -/
theorem charge_potential {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    {K : Fin H → LinearMap.BilinForm ℂ L} (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆) :
    (cotangent H T (parity α β)).localClass
      (charge b e (polynomial w + ∑ z, chernSimons b (K z) z)) = 0 := by
  rw [map_add, map_add, charge_polynomial b e hw, map_zero, zero_add, map_sum, map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [charge_chernSimons e (hK z)]
  exact PairingData.localClass_derivative _ z _

/-- The BRST variations contain only lower fields, if the brackets raise a height of the basis of
`L` and a height of the basis of `V`. All matter fields are put above the ghosts. -/
theorem lowering {g : α → ℕ} {h : β → ℕ} (hg : ∀ a p q, b.repr ⁅b p, b q⁆ a ≠ 0 → g q < g a)
    (hh : ∀ a i j, e.repr ⁅b a, e j⁆ i ≠ 0 → h j < h i) :
    (data b e hW hp).Lowering (Sum.elim g fun i => h i + (∑ a, g a + 1)) := by
  rintro (a | i)
  · refine Subalgebra.smul_mem _ (bilin_mem _ _ fun p q hpq => ⟨?_, ?_⟩) _
    · refine Algebra.subset_adjoin ⟨_, ⟨.inl p, hg a q p ?_, rfl⟩, 0, rfl⟩
      rwa [← lie_skew, map_neg, Finsupp.neg_apply, neg_ne_zero]
    · exact Algebra.subset_adjoin ⟨_, ⟨.inl q, hg a p q hpq, rfl⟩, 0, rfl⟩
  · refine bilin_mem _ _ fun p j hpj => ⟨?_, ?_⟩
    · refine Algebra.subset_adjoin ⟨_, ⟨.inl p, ?_, rfl⟩, 0, rfl⟩
      have := Finset.single_le_sum (fun a _ => (g a).zero_le) (Finset.mem_univ p)
      change g p < h i + (∑ a, g a + 1)
      omega
    · exact Algebra.subset_adjoin
        ⟨_, ⟨.inr j, Nat.add_lt_add_right (hh p i j hpj) _, rfl⟩, 0, rfl⟩

end Charge

section Triangular

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A finite filtration has a linearly independent set which spans each of its steps. -/
theorem exists_adapted (N : ℕ) (F : ℕ → Submodule ℂ M) (hF : Antitone F) (hN : F N = ⊥) :
    ∃ S : Set M, S ⊆ F 0 ∧ LinearIndepOn ℂ id S ∧ ∀ k, F k ≤ Submodule.span ℂ (S ∩ F k) := by
  induction N generalizing F with
  | zero => exact ⟨∅, Set.empty_subset _, linearIndepOn_empty ℂ id,
      fun k => ((hF k.zero_le).trans_eq hN).trans bot_le⟩
  | succ N ih =>
    obtain ⟨S, h0, hS, h⟩ := ih (fun k => F (k + 1)) (fun _ _ h => hF (by omega)) hN
    obtain ⟨S', h0', hs, h', hS'⟩ :=
      exists_linearIndepOn_id_extension hS (h0.trans (hF (Nat.zero_le 1)))
    refine ⟨S', h0', hS', fun k => ?_⟩
    cases k with
    | zero => rwa [Set.inter_eq_left.mpr h0']
    | succ k => exact (h k).trans (Submodule.span_mono (Set.inter_subset_inter_left _ hs))

/-- **Nilpotent modules are strictly triangular.** In a suitable basis of a nilpotent module the
action of the Lie algebra raises a height. -/
theorem exists_triangular (L M : Type*) [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M] [LieModule.IsNilpotent L M] :
    ∃ (n : ℕ) (m : Module.Basis (Fin n) ℂ M) (h : Fin n → ℕ),
      ∀ (x : L) (i j : Fin n), m.repr ⁅x, m j⁆ i ≠ 0 → h j < h i := by
  classical
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent ℂ L M
  let F (k : ℕ) : Submodule ℂ M := (LieModule.lowerCentralSeries ℂ L M k).toSubmodule
  have hF : Antitone F := fun _ _ h => LieModule.antitone_lowerCentralSeries ℂ L M h
  have hF0 : F 0 = ⊤ := rfl
  have hFs (k : ℕ) (x : L) {v : M} (hv : v ∈ F k) : ⁅x, v⁆ ∈ F (k + 1) := by
    change _ ∈ LieModule.lowerCentralSeries ℂ L M (k + 1)
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv
  have hFN : F N = ⊥ := by simp only [F, hN, LieSubmodule.bot_toSubmodule]
  obtain ⟨S, -, hS, h⟩ := exists_adapted N F hF hFN
  let m := Module.Basis.mk hS (hF0.ge.trans ((h 0).trans (Submodule.span_mono
    fun x hx => ⟨⟨x, hx.1⟩, rfl⟩)))
  have hm (s : S) : m s = s.val := Module.Basis.mk_apply _ _ s
  have key (k : ℕ) (v : M) (hv : v ∈ F k) (s : S) (hs : m.repr v s ≠ 0) : s.val ∈ F k := by
    refine m.repr_support_subset_of_mem_span {s | s.val ∈ F k} (Submodule.span_mono ?_ (h k hv))
      (Finsupp.mem_support_iff.mpr hs)
    exact fun x hx => ⟨⟨x, hx.1⟩, hx.2, hm _⟩
  have := Module.Finite.finite_basis m
  let r := Finite.equivFin S
  refine ⟨_, m.reindex r, fun i => Nat.findGreatest (fun k => (r.symm i).val ∈ F k) N,
    fun x i j hx => ?_⟩
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, hm] at hx
  have hk := hFs _ x (Nat.findGreatest_spec (P := fun k => (r.symm j).val ∈ F k) N.zero_le
    (hF0.ge Submodule.mem_top))
  refine Nat.le_findGreatest (not_lt.mp fun hN' => hx ?_) (key _ _ hk _ hx)
  have h0 : ⁅x, (r.symm j).val⁆ = 0 :=
    (Submodule.mem_bot ℂ).mp (hFN.le (hF hN'.le hk))
  rw [h0, map_zero, Finsupp.zero_apply]

end Triangular

end GaugeTheory

open GaugeTheory

variable {H T : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- In every dimension, if the density `½ b[c, c] + b[c, X] + W` defines a theory, then `𝒬 W` is a
total derivative, up to a constant. -/
theorem gauge_classical {W : Alg (cotangentOdd H T (parity α β)) H}
    (hW : W ∈ baseJets H T (parity α β)) (hp : Homogeneous _ (H + T) W)
    (h : (cotangent H T (parity α β)).Consistent (density b e W)) :
    (cotangent H T (parity α β)).localClass (charge b e W) = 0 := by
  have h' := (data b e hW hp).classical (by rwa [density_data])
  rwa [(data b e hW hp).charge_density (charge_variation b e)] at h'

section Topological

variable (hT : 1 ≤ T)

include hT

/-- **Gauge theories with a topological direction.** For any density `W` in the jets of the ghosts
and the matter fields, the density `½ b[c, c] + b[c, X] + W` defines a theory if and only if `𝒬 W`
is a total derivative, up to a constant. -/
theorem gauge_iff {W : Alg (cotangentOdd H T (parity α β)) H} (hW : W ∈ baseJets H T (parity α β))
    (hp : Homogeneous _ (H + T) W) : (cotangent H T (parity α β)).Consistent (density b e W) ↔
      (cotangent H T (parity α β)).localClass (charge b e W) = 0 := by
  refine ⟨gauge_classical b e hW hp, fun h => ?_⟩
  rw [← density_data b e hW hp]
  exact (data b e hW hp).consistent hT (charge_variation b e) h

/-- **BF theory with matter.** For every finite-dimensional complex Lie algebra and every
finite-dimensional representation the density `½ b[c, c] + b[c, X]` defines a theory, if there is a
topological direction. -/
theorem gauge_matter : (cotangent H T (parity α β)).Consistent (density b e 0) :=
  (gauge_iff b e hT (zero_mem _) Homogeneous.zero).mpr (by rw [map_zero, map_zero])

omit [Fintype β] in
/-- **BF theory** of any finite-dimensional complex Lie algebra, with density `½ b[c, c]`, if there
is a topological direction. -/
theorem gauge_pure : (cotangent H T (parity α Empty)).Consistent
    (∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q)) := by
  have h := gauge_matter (H := H) (β := Empty) b
    (Module.Basis.empty (⊥ : LieSubmodule ℂ L L)) hT
  rwa [density, Fintype.sum_empty (ι := Empty), add_zero, add_zero] at h

variable {b e}

/-- **Gauge theory with a superpotential and Chern–Simons levels.** If `H+T` is even and there is a
topological direction, the density `½ b[c, c] + b[c, X] + w(X) + ½ ∑_z K_z(c, ∂_z c)` defines a
theory for every invariant polynomial `w` on `V` and all invariant bilinear forms `K_z` on `L`, for
instance multiples of trace forms (`LieModule.traceForm_apply_lie_apply`). The forms need not be
symmetric. -/
theorem gauge_superpotential (he : Even (H + T)) {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    {K : Fin H → LinearMap.BilinForm ℂ L} (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆) :
    (cotangent H T (parity α β)).Consistent
      (density b e (polynomial w + ∑ z, chernSimons b (K z) z)) :=
  (gauge_iff b e hT (potential_base b w K) (potential_parity b he w K)).mpr
    (charge_potential e hw hK)

end Topological

section Nilpotent

variable (hd : 0 < H + T)

include hd

section Height

variable {g : α → ℕ} {h : β → ℕ} (hg : ∀ a p q, b.repr ⁅b p, b q⁆ a ≠ 0 → g q < g a)
  (hh : ∀ a i j, e.repr ⁅b a, e j⁆ i ≠ 0 → h j < h i)

include hg hh

/-- **Gauge theories in any dimension**, if the brackets raise a height on the bases of `L` and of
`V`. For any density `W` in the jets of the ghosts and the matter fields, the density
`½ b[c, c] + b[c, X] + W` defines a theory if and only if `𝒬 W` is a total derivative, up to a
constant. -/
theorem gauge_nilpotent_iff {W : Alg (cotangentOdd H T (parity α β)) H}
    (hW : W ∈ baseJets H T (parity α β)) (hp : Homogeneous _ (H + T) W) :
    (cotangent H T (parity α β)).Consistent (density b e W) ↔
      (cotangent H T (parity α β)).localClass (charge b e W) = 0 := by
  refine ⟨gauge_classical b e hW hp, fun h' => ?_⟩
  rw [← density_data b e hW hp]
  exact (data b e hW hp).consistent_lowering hd _ (lowering e hW hp hg hh) (charge_variation b e) h'

/-- **BF theory of a nilpotent gauge algebra with matter in a nilpotent representation**, in every
dimension `H+T ≥ 1`. In the bases of `L` and of `V` the Lie algebra acts by strictly triangular
matrices: the structure constants vanish unless they raise a height. -/
theorem gauge_nilpotent : (cotangent H T (parity α β)).Consistent (density b e 0) :=
  (gauge_nilpotent_iff b e hd hg hh (zero_mem _) Homogeneous.zero).mpr
    (by rw [map_zero, map_zero])

/-- The same with a superpotential and Chern–Simons levels, if `H+T` is even. -/
theorem gauge_nilpotent_superpotential (he : Even (H + T)) {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    {K : Fin H → LinearMap.BilinForm ℂ L} (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆) :
    (cotangent H T (parity α β)).Consistent
      (density b e (polynomial w + ∑ z, chernSimons b (K z) z)) :=
  (gauge_nilpotent_iff b e hd hg hh (potential_base b w K) (potential_parity b he w K)).mpr
    (charge_potential e hw hK)

end Height

/-- **Every nilpotent Lie algebra with a nilpotent representation**, both of finite dimension, has
bases in which the gauge theory with matter is defined in every dimension `H+T ≥ 1`. -/
theorem exists_gauge_nilpotent (L V : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieRing.IsNilpotent L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsNilpotent L V] :
    ∃ (m n : ℕ) (b : Module.Basis (Fin m) ℂ L) (e : Module.Basis (Fin n) ℂ V),
      (cotangent H T (parity (Fin m) (Fin n))).Consistent (density b e 0) := by
  obtain ⟨m, b, g, hg⟩ := exists_triangular L L
  obtain ⟨n, e, h, hh⟩ := exists_triangular L V
  exact ⟨m, n, b, e, gauge_nilpotent b e hd (fun a p q => hg (b p) a q) fun a => hh (b a)⟩

end Nilpotent

end HTProof.Pairing.Examples
end
