module

public import HTProof.Examples.Coefficients
public import HTProof.Examples.DefectBasic
public import HTProof.Examples.GaugeTheory
public import HTProof.Examples.Superpotential
public import Mathlib.Data.Pi.Interval

/-!
# Gauge theories of BF type with defects

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with the gauge theory of
`GaugeTheory.lean`: a finite-dimensional complex Lie algebra `L` with basis `b_a`, a
finite-dimensional representation `V`, odd ghosts `c^a`, even matter fields `X^i`, their momenta,
and the density

  `F = ½ b[c, c] + b[c, X] + W`   (`GaugeTheory.density`).

Here `W` is any density in the jets of `c` and `X` for which `F` defines a theory. For `t+s ≥ 1`
one can take `W = 0`, or in even dimensions an invariant superpotential with Chern–Simons terms
(`gauge_matter`, `gauge_superpotential`). The defect is `ℂ^h × ℝ^t` with `r+s ≥ 1`. It has fields
`Y^i` of parities `o i` and their momenta `b_i`, and the densities on it are

  `E = (-1)^(r+s) ∑ b_i A^i_j Y^j + U`   (`GaugeDefect.matrixDensity`).

The entries of the matrix `A` are local operators of the bulk in the jets of `c` and `X`, restricted
to the defect, and `A^i_j` has the parity `1 + o i + o j`. They can contain all holomorphic
derivatives, also those normal to the defect. The simplest case is `A = ρ(c) = ∑ ρ(b_a) c^a` with
matrices `ρ(b_a)` (`GaugeDefect.matterDensity`). `U` is a density on the defect in the jets of `c`,
`X` and `Y`, of the parity of `h+t`. Let `𝒬` be the BRST charge of the bulk,
`𝒬 c = ½ [c, c]` and `𝒬 X = [c, X]`.

**The Maurer–Cartan equation.** Let `t ≥ 1`. For `U = 0` the densities `F` and `E` define a theory
with a defect if and only if

  `𝒬 A^i_k = ∑_j (-1)^(o i + o j) A^i_j A^j_k`   for all `i` and `k`

in the algebra of local operators of the bulk (`gaugeDefect_maurerCartan_iff`). If all fields `Y`
are even, this is `𝒬 A = A²`. For `U ≠ 0` also `𝒬 U` has to be a total derivative along the defect,
up to a constant, where `𝒬 Y^i = ∑ A^i_j Y^j` (`GaugeDefect.maurerCartan_iff`). The same holds for
every theory in the bulk which satisfies the condition `TreeCoupled`
(`GaugeDefect.MatrixData.consistent_iff`). For matrix-valued interactions on a topological line an
equation of this kind, with higher products, is in arXiv:2403.13049, section "Line Defects `T^∂ = 1`
and `A_∞`". For a quantum mechanics on a line which is coupled to a bulk theory it is the
Maurer–Cartan equation of Paquette–Williams (arXiv:2110.10257, Lemma 3.1), who also find that `ρ(c)`
solves it if and only if `ρ` is a representation (section 3.2), and for theories with `(H,T) =
(1,1)` see Dimofte–Niu–Py (arXiv:2508.11749, section 3). The solutions here are the following.

* `A = ρ(c)` with arbitrary matrices `ρ(b_a)` which preserve the parity: a theory if and only if `ρ`
  is a representation of `L` (`gaugeDefect_iff`). So every finite-dimensional representation, with
  even and odd fields, gives matter on the defect (`gaugeDefect_matter`). The strength of the
  coupling is fixed (`gaugeDefect_scaled_iff`).
* `A = ρ(c) + N(X)` with a matrix `N` of polynomials which exchanges the parities: if and only if
  `ρ` is a representation, `N` is equivariant and `N² = 0` (`gaugeDefect_complex_iff`). So `N` is
  the differential of a complex of trivial equivariant bundles on `V`, graded by the parity. Without
  a gauge algebra and with any superpotential in the bulk the condition is `N² = 0`
  (`superpotentialDefect_complex_iff`; `superpotentialDefect_iff` for operators with derivatives).
* `A = ∑_n σ_n(∂^n c) / n!` for multi-indices `n`: if and only if `x z^n ↦ σ_n(x)` is a
  representation of the Lie algebra `L[z]` of polynomials with values in `L`
  (`gaugeDefect_taylor_iff`). For `A = ρ(c) + ρ'(∂_z c)`, where the direction `z` can be normal to
  the defect, it is a representation of `L[z]/(z²)` (`gaugeDefect_derivative_iff`). An example is a
  matter field together with its first derivative (`gaugeDefect_firstJet`).

**Densities `U`**, for `A = ρ(c)`. The condition for a general `U` is `gaugeDefect_operator_iff`.

* `h+t` odd, `U = λ(c)` with a linear form `λ` on `L`: a theory if and only if `ρ` is a
  representation and `λ` vanishes on the brackets (`gaugeDefect_character_iff`).
* `h+t` even, `U = w(X, Y) + ½ ∑_z K_z(c, ∂_z c)`, where `w` is a polynomial in `X` and the even
  fields `Y`, and `z` runs over the holomorphic directions along the defect: a theory if `ρ` is a
  representation, `w` is invariant and the `K_z` are invariant bilinear forms on `L`
  (`gaugeDefect_potential`). If all fields `Y` are even, this is a theory if and only if `ρ` is a
  representation and `w` and the symmetric parts of the `K_z` are invariant
  (`gaugeDefect_potential_iff`).

Without a topological direction along the defect, `t = 0`, the criteria for `A = ρ(c)`, also with
these densities `U`, hold if the matrices `ρ(b_a)` are strictly triangular
(`GaugeDefect.Triangular`), for example zero. Every nilpotent representation has such a basis
(`exists_gaugeDefect_nilpotent`).

Densities which define a theory only for special values of their parameters, or never, are in
`gaugeDefect_gl_iff`, `gaugeDefect_gl_trace_iff`, `gaugeDefect_dual_iff`,
`superpotentialDefect_factorization_iff` and `gaugeDefect_derivative_not`.

**Interpretation.** For `(h,t) = (0,1)` the fields `Y^i` and their momenta have the same parity and
form a quantum mechanics, coupled to the gauge field by its moment map `∑ b_i ρ(c)^i_j Y^j`. Its
states are the polynomials in the `Y^i`. So the line is the sum of the Wilson lines in all symmetric
powers of the dual of `ρ`, for odd fields the exterior powers, and not only one Wilson line. (The
propagator on the line is zero at coincident points. This orders `b_i` and `Y^j` symmetrically and
shifts the action of `L` by a multiple of the character `Tr ρ`.) It is described by fields on the
line, instead of a path-ordered exponential (`gaugeDefect_wilsonLine`). For `(H,T) = (1,1)` the bulk
is the holomorphic-topological twist of three-dimensional `N=2` gauge theory
(`gaugeDefect_wilsonLine_superpotential`). These identifications are not formalized.

**Not covered.** Matrices `A` and densities `U` with momenta of the bulk, or derivatives of the
fields `Y` in the term with the momenta. Densities which are not linear in the momenta of the
defect. Equivalences between different densities, and products of defects. Couplings
`b_i c^a V_a^i(Y)` which are not linear in `Y` are in `ChernSimonsDefect.lean`
(`gaugeDefect_action_iff`). Matter on defects without topological directions, for which graphs with
a loop can contribute, is in `ChiralDefect.lean`. Defects without fields of their own are in
`LocalOperator.lean`.

In the proof the criterion `DefectData.consistent_iff` gives the equation `𝒬² Y^i = 0`. Its
coefficients are operators of the bulk, which are determined by their restrictions to the defect
(`GaugeDefect.restrictOp_injective`). The Maurer–Cartan equation is solved by comparing the
coefficients of the products of ghosts (`Coefficients.quadratic_zero_iff`,
`GaugeDefect.linearMatrix_iff`), for jets with the Leibniz rule for Taylor coefficients
(`GaugeDefect.taylor_mul`). Total derivatives of the form `c c ∂c` are recognized by their
variational derivatives (`GaugeDefect.class_cubic`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial GaugeTheory Coefficients
open Defect.Intrinsic hiding polynomial
open scoped Classical

namespace GaugeDefect

section Taylor

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-- The Taylor coefficient `∂^n x / n!` of an operator, for a multi-index `n`. -/
def taylor (n : Fin H → ℕ) : Alg odd H →ₗ[ℂ] Alg odd H :=
  (∏ a, ((n a).factorial : ℂ))⁻¹ • iterD odd n

theorem factorials_ne (n : Fin H → ℕ) : (∏ a, ((n a).factorial : ℂ))⁻¹ ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (n a).factorial_ne_zero)

theorem taylor_zero (x : Alg odd H) : taylor 0 x = x := by
  simp [taylor, iterD_zero]

theorem taylor_single (a : Fin H) (x : Alg odd H) :
    taylor (Pi.single a 1) x = (derivatives odd H).D a x := by
  have h (c : Fin H) : (Pi.single a 1 : Fin H → ℕ) c ≤ 1 := by
    by_cases hc : c = a
    · rw [hc, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hc]
      exact zero_le_one
  have h1 : ∏ c, (((Pi.single a 1 : Fin H → ℕ) c).factorial : ℂ) = 1 :=
    Finset.prod_eq_one fun c _ => by rw [Nat.factorial_eq_one.mpr (h c), Nat.cast_one]
  rw [taylor, LinearMap.smul_apply, h1, inv_one, one_smul, iterD_single]

theorem taylor_jet (n : Fin H → ℕ) (i : ι) :
    taylor n (jet odd i 0) = (∏ a, ((n a).factorial : ℂ))⁻¹ • jet odd i n := by
  rw [taylor, LinearMap.smul_apply, iterD_jet, zero_add]

theorem derivative_taylor (a : Fin H) (n : Fin H → ℕ) (x : Alg odd H) :
    (derivatives odd H).D a (taylor n x) = ((n a : ℂ) + 1) • taylor (n + Pi.single a 1) x := by
  have h : ∏ c, (((n + Pi.single a 1 : Fin H → ℕ) c).factorial : ℂ) =
      (n a + 1) * ∏ c, ((n c).factorial : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun c => ((n c).factorial : ℂ)) (Finset.mem_univ a),
      ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun c hc => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc)]
  have h1 : (n a : ℂ) + 1 ≠ 0 := by exact_mod_cast (n a).succ_ne_zero
  rw [taylor, taylor, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, iterD_step, smul_smul,
    h, mul_inv, mul_inv_cancel_left₀ h1]

/-- The multi-indices up to a unit vector. -/
theorem le_single {z : Fin H} {n : Fin H → ℕ} :
    n ≤ Pi.single z 1 ↔ n = 0 ∨ n = Pi.single z 1 := by
  constructor
  · intro h
    have h1 (c : Fin H) (hc : c ≠ z) : n c = 0 := by simpa [hc] using h c
    have h2 : n z ≤ 1 := by simpa using h z
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h3 | h3
    · refine .inl (funext fun c => ?_)
      by_cases hc : c = z
      · rw [hc, h3, Pi.zero_apply]
      · exact h1 c hc
    · refine .inr (funext fun c => ?_)
      by_cases hc : c = z
      · rw [hc, h3, Pi.single_eq_same]
      · rw [h1 c hc, Pi.single_eq_of_ne hc]
  · rintro (rfl | rfl)
    · exact fun _ => Nat.zero_le _
    · exact le_rfl

/-- A sum over the multi-indices up to `m` can be shifted in the direction `a`, if the terms vanish
for `k a = 0` and outside the range. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] {m : Fin H → ℕ} (a : Fin H)
    {φ : (Fin H → ℕ) → M} (h : ∀ k, φ k ≠ 0 → 1 ≤ k a ∧ k ≤ m) :
    ∑ k ∈ Finset.Iic m, φ (k + Pi.single a 1) = ∑ k ∈ Finset.Iic m, φ k := by
  refine Finset.sum_bij_ne_zero (fun k _ _ => k + Pi.single a 1) ?_ ?_ ?_ fun _ _ _ => rfl
  · exact fun k _ hk => Finset.mem_Iic.mpr (h _ hk).2
  · exact fun k _ _ l _ _ hkl => add_right_cancel hkl
  · intro k hk h0
    have h1 : k - Pi.single a 1 + Pi.single a 1 = k := by
      funext c
      have h2 := (h k h0).1
      by_cases hc : c = a
      · subst hc
        simp [Nat.sub_add_cancel h2]
      · simp [hc]
    exact ⟨k - Pi.single a 1, Finset.mem_Iic.mpr fun c =>
      (Nat.sub_le _ _).trans (Finset.mem_Iic.mp hk c), by rwa [h1], h1⟩

/-- **The Leibniz rule for Taylor coefficients**, `(x y)_n = ∑_(k+l=n) x_k y_l`. -/
theorem taylor_mul (x y : Alg odd H) (n : Fin H → ℕ) {m : Fin H → ℕ} (hn : n ≤ m) :
    taylor n (x * y) = ∑ k ∈ Finset.Iic m, ∑ l ∈ Finset.Iic m,
      if k + l = n then taylor k x * taylor l y else 0 := by
  induction n using orders_induction with
  | zero =>
    have h (k l : Fin H → ℕ) : k + l = 0 ↔ k = 0 ∧ l = 0 := by
      simp [_root_.funext_iff]
    simp [h, ite_and, taylor_zero]
  | step n a ih =>
    have hn' : n ≤ m := le_self_add.trans hn
    have h0 : (n a : ℂ) + 1 ≠ 0 := by exact_mod_cast (n a).succ_ne_zero
    refine smul_right_injective _ h0 ?_
    change _ • _ = _ • _
    rw [← derivative_taylor, ih hn', map_sum]
    let φ (k l : Fin H → ℕ) : Alg odd H :=
      if k + l = n + Pi.single a 1 then (k a : ℂ) • (taylor k x * taylor l y) else 0
    let ψ (k l : Fin H → ℕ) : Alg odd H :=
      if k + l = n + Pi.single a 1 then (l a : ℂ) • (taylor k x * taylor l y) else 0
    have h1 (k l : Fin H → ℕ) : (derivatives odd H).D a
        (if k + l = n then taylor k x * taylor l y else 0) =
        φ (k + Pi.single a 1) l + ψ k (l + Pi.single a 1) := by
      have h2 : k + Pi.single a 1 + l = n + Pi.single a 1 ↔ k + l = n := by
        rw [add_right_comm, add_left_inj]
      have h3 : k + (l + Pi.single a 1) = n + Pi.single a 1 ↔ k + l = n := by
        rw [← add_assoc, add_left_inj]
      simp only [φ, ψ, h2, h3]
      split_ifs
      · rw [Derivatives.leibniz, derivative_taylor, derivative_taylor]
        simp
      · rw [map_zero, add_zero]
    have h2 (l : Fin H → ℕ) := sum_shift (m := m) a (φ := fun k => φ k l) fun k hk => by
      by_cases h4 : k + l = n + Pi.single a 1
      · refine ⟨?_, le_self_add.trans (h4.trans_le hn)⟩
        by_contra h5
        exact hk (by simp [φ, show k a = 0 by omega])
      · exact absurd (ite_eq_right h4) hk
    have h3 (k : Fin H → ℕ) := sum_shift (m := m) a (φ := ψ k) fun l hl => by
      by_cases h4 : k + l = n + Pi.single a 1
      · refine ⟨?_, le_add_self.trans (h4.trans_le hn)⟩
        by_contra h5
        exact hl (by simp [ψ, show l a = 0 by omega])
      · exact absurd (ite_eq_right h4) hl
    simp only [map_sum, h1, Finset.sum_add_distrib, h3]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_comm,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [φ, ψ]
    split_ifs with h4
    · rw [← add_smul]
      congr 1
      have h5 := congrFun h4 a
      simp only [Pi.add_apply, Pi.single_eq_same] at h5
      exact_mod_cast h5
    · rw [add_zero, smul_zero]

end Taylor

section Cubic

variable {ι I : Type} {odd : ι → Bool} {H : ℕ} (z : Fin H)

/-- The variational derivative of an operator with jets of `φ^a` of order zero and one. -/
theorem euler_first {a : ι} {x u v : Alg odd H} (h : ∀ k, Operator.partialJet odd a k x =
    (if k = 0 then u else 0) + if k = Pi.single z 1 then v else 0) :
    Operator.euler odd a x = u - (derivatives odd H).D z v := by
  have h1 (k : Fin H → ℕ) : (-1 : ℂ) ^ (∑ c, k c) • iterD odd k (Operator.partialJet odd a k x) =
      (if k = 0 then u else 0) + if k = Pi.single z 1 then -(derivatives odd H).D z v else 0 := by
    rw [h, map_add, smul_add]
    congr 1
    · split_ifs with h2
      · rw [h2, iterD_zero]
        simp
      · rw [map_zero, smul_zero]
    · split_ifs with h2
      · rw [h2, iterD_single]
        simp
      · rw [map_zero, smul_zero]
  rw [Operator.euler_apply]
  simp only [h1]
  rw [finsum_add_distrib, finsum_eq_single _ 0 fun k hk => ite_eq_right hk,
    finsum_eq_single _ (Pi.single z 1) fun k hk => ite_eq_right hk, ite_eq_left rfl,
    ite_eq_left rfl, sub_eq_add_neg]
  · exact (Set.finite_singleton 0).subset fun k hk => by
      by_contra h2
      exact hk (ite_eq_right h2)
  · exact (Set.finite_singleton (Pi.single z 1)).subset fun k hk => by
      by_contra h2
      exact hk (ite_eq_right h2)

variable {g : I → ι} (hg : ∀ i, odd (g i) = true) (hi : Function.Injective g)

include hg hi in
/-- The variational derivative of `c^p c^q ∂_z c^r` in `c^a`. -/
theorem euler_triple (a p q r : I) : Operator.euler odd (g a)
    (jet odd (g p) 0 * jet odd (g q) 0 * (derivatives odd H).D z (jet odd (g r) 0)) =
      ((if p = a then jet odd (g q) 0 * (derivatives odd H).D z (jet odd (g r) 0) else 0) -
        if q = a then jet odd (g p) 0 * (derivatives odd H).D z (jet odd (g r) 0) else 0) -
      (derivatives odd H).D z (if r = a then jet odd (g p) 0 * jet odd (g q) 0 else 0) := by
  refine euler_first z fun k => ?_
  have h1 (p : I) (l : Fin H → ℕ) : Operator.partialJet odd (g a) k (jet odd (g p) l) =
      if p = a then (if l = k then 1 else 0) else 0 := by
    rw [partialJet_jet]
    by_cases h2 : p = a <;> simp [h2, hi.eq_iff]
  have h2 (p : I) (l : Fin H → ℕ) : twist odd (odd (g a)).toNat (jet odd (g p) l) =
      -jet odd (g p) l := by
    rw [twist_homogeneous _ (homogeneous_jet odd _ _), hg, hg]
    simp
  have h3 : (0 : Fin H → ℕ) ≠ Pi.single z 1 := fun h => by simpa using (congrFun h z)
  rw [step, zero_add]
  simp only [partialJet_mul, h1, map_mul, h2, eq_comm (b := k)]
  by_cases h4 : k = 0
  · subst h4
    simp only [h3, ite_false, ite_true]
    split_ifs <;> simp [add_mul, sub_eq_add_neg]
  · by_cases h5 : k = Pi.single z 1
    · subst h5
      simp only [h3.symm, ite_false, ite_true]
      split_ifs <;> simp
    · simp only [h4, h5, ite_false]
      split_ifs <;> simp

end Cubic

section CubicClass

variable {ι γ I : Type} {H T : ℕ} [Fintype I] (G : PairingData ι H T) {g : I → ι}
  (hg : ∀ i, G.odd (g i) = true) (hi : Function.Injective g) {x : γ → ι}
  (hx : ∀ j, G.odd (x j) = false) (hj : Function.Injective x)

include hg hi hj in
/-- Let `c^a` be different odd letters and `x_j` different even letters. If the operator
`∑ c^a P_a(x) + ∑ T^z_pqr c^p c^q ∂_z c^r` is a total derivative, up to a constant, then all `P_a`
are zero, and the parts of the `T^z` which are antisymmetric in the first two indices are totally
antisymmetric. -/
theorem class_cubic (P : I → MvPolynomial γ ℂ) (k : Fin H → I → I → I → ℂ)
    (h0 : G.localClass (∑ a, jet G.odd (g a) 0 * centralEval (fun j => jet G.odd (x j) 0)
      (jets_commute (x := fun j => (x j, 0)) hx) (P a) + ∑ z, trilin (k z)
        (fun p => jet G.odd (g p) 0) (fun q => jet G.odd (g q) 0)
          (fun r => (derivatives G.odd H).D z (jet G.odd (g r) 0))) = 0) :
    (∀ a, P a = 0) ∧ ∀ z a q r, k z a q r - k z q a r + k z r q a - k z q r a = 0 := by
  let c (p : I) : Alg G.odd H := jet G.odd (g p) 0
  let d (z : Fin H) (r : I) : Alg G.odd H := (derivatives G.odd H).D z (c r)
  let f (w : MvPolynomial γ ℂ) := centralEval (fun j => jet G.odd (x j) 0)
    (jets_commute (H := H) (x := fun j => (x j, 0)) hx) w
  have key (a : I) : ∑ z, ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) •
      (c q * d z r) + f (P a) = 0 := by
    have h1 := G.euler_class (g a) h0
    have h2 (p : I) : Operator.euler G.odd (g a) (c p * f (P p)) =
        if p = a then f (P p) else 0 := by
      have h3 (l : Fin H → ℕ) : Operator.partialJet G.odd (g a) l (f (P p)) = 0 := by
        refine partialJet_adjoin (S := Set.range fun j => (x j, (0 : Fin H → ℕ))) ?_
          (Algebra.adjoin_mono ?_ (centralEval_mem _ _ (P p)))
        · rintro ⟨j, hj'⟩
          have h4 : x j = g a := (Prod.ext_iff.mp hj').1
          exact absurd ((congrArg G.odd h4).symm.trans (hx j)) (by rw [hg]; decide)
        · rintro _ ⟨j, rfl⟩
          exact ⟨_, ⟨j, rfl⟩, rfl⟩
      have h4 (l : Fin H → ℕ) : Operator.partialJet G.odd (g a) l (c p * f (P p)) =
          (if p = a ∧ 0 = l then 1 else 0) * f (P p) := by
        rw [partialJet_mul, h3, mul_zero, add_zero, partialJet_jet]
        simp only [hi.eq_iff]
      rw [Operator.euler_partial _ _ _ fun l hl => by
        rw [h4, ite_eq_right fun h => hl h.2.symm, zero_mul], h4]
      by_cases h5 : p = a <;> simp [h5]
    have h3 (z : Fin H) (p q : I) : (derivatives G.odd H).D z (c p * c q) =
        c p * d z q - c q * d z p := by
      have h4 : d z p * c q = (-1 : ℂ) • (c q * d z p) :=
        anticommute (((homogeneous_jet G.odd _ _).congr (by rw [hg]; rfl)).derivative z)
          ((homogeneous_jet G.odd _ _).congr (by rw [hg]; rfl))
      rw [Derivatives.leibniz]
      change d z p * c q + c p * d z q = _
      rw [h4, neg_one_smul, sub_eq_add_neg, add_comm]
    have h4 (z : Fin H) : Operator.euler G.odd (g a) (trilin (k z) c c (d z)) =
        ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) • (c q * d z r) := by
      simp only [trilin, map_sum, map_smul]
      have h5 (p q r : I) : Operator.euler G.odd (g a) (c p * c q * d z r) =
          (if p = a then c q * d z r else 0) - (if q = a then c p * d z r else 0) -
            if r = a then c p * d z q - c q * d z p else 0 := by
        refine (euler_triple z hg hi a p q r).trans (congrArg _ ?_)
        rw [apply_ite ((derivatives G.odd H).D z), h3, map_zero]
      have h6 : ∑ q, ∑ r, k z r q a • (c q * d z r) = ∑ p, ∑ q, k z p q a • (c q * d z p) :=
        Finset.sum_comm
      simp only [h5, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul, add_smul,
        Finset.sum_add_distrib, h6]
      abel
    have h5 : Operator.euler G.odd (g a) (∑ a, c a * f (P a) + ∑ z, trilin (k z) c c (d z)) =
        f (P a) + ∑ z, ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) •
          (c q * d z r) := by
      simp only [map_add, map_sum, h2, h4, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    exact h5.symm.trans h1
  -- the letters `c^q` and `∂_z c^r`
  let v : I ⊕ (Fin H × I) → Jet ι H :=
    Sum.elim (fun q => (g q, 0)) fun i => (g i.2, Pi.single i.1 1)
  have hv : Function.Injective v := by
    rintro (q | ⟨z, r⟩) (q' | ⟨z', r'⟩) h
    · exact congrArg _ (hi (Prod.ext_iff.mp h).1)
    · exact absurd (congrFun (Prod.ext_iff.mp h).2 z') (by simp [v])
    · exact absurd (congrFun (Prod.ext_iff.mp h).2 z) (by simp [v])
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      have h3 : z = z' := by
        by_contra h3
        have h4 := congrFun h2 z
        simp [v, h3] at h4
      rw [h3, (hi h1 : r = r')]
  have h1 (a : I) := (quadratic_zero_iff (g := v) (u := jets G.odd v) (c := fun _ => 1)
    (by rintro (q | i) <;> exact hg _) hv (fun _ => (one_smul ℂ _).symm) (fun _ => one_ne_zero)
    (x := fun j => (x j, 0)) hx (fun i j h => hj (Prod.ext_iff.mp h).1)
    (fun i j => Sum.elim (fun q => Sum.elim (fun _ => 0) (fun j => k j.1 a q j.2 - k j.1 q a j.2 +
      k j.1 j.2 q a - k j.1 q j.2 a) j) (fun _ => 0) i) 0 (P a)).mp (by
        have h2 (z : Fin H) (r : I) : jets G.odd v (.inr (z, r)) = d z r := by
          simp only [d, c, step, zero_add]
          rfl
        refine Eq.trans ?_ (key a)
        refine congrArg (· + f (P a)) ?_
        simp only [bilin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
          Finset.sum_const_zero, add_zero, zero_add, Pi.zero_apply, map_zero, mul_zero,
          Fintype.sum_prod_type, h2]
        exact Finset.sum_comm)
  refine ⟨fun a => (h1 a).2.2, fun z a q r => (h1 a).1 (.inl q) (.inr (z, r))⟩

end CubicClass

section Restriction

variable {ι κ : Type} {h t r s : ℕ} (G : PairingData ι (h+r) (t+s))

section Injective

variable (A : PairingData κ h t)

/-- The left inverse of the restriction to the defect. The jets of a letter `(φ^i, n)` become jets
of `φ^i`, and the fields of the defect become zero. -/
def extendOp : Alg (Defect.Intrinsic.theory G.odd A r).odd h →ₐ[ℂ] Alg G.odd (h+r) :=
  Operator.lift _ (fun x q => Sum.elim (fun b => jet G.odd b.1 (Fin.append q b.2)) (fun _ => 0) x)
    (by
      rintro (b | b) (c | c) p q
      · exact commute G.odd b.1 c.1 _ _
      · exact (mul_zero _).trans (by simp)
      · exact (zero_mul _).trans (by simp)
      · exact (zero_mul _).trans (by simp))

theorem extendOp_restrict (x : Alg G.odd (h+r)) : extendOp G A (restrictOp G A x) = x := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [restrictOp_jet]
    refine (lift_jet _ _ _ _ _).trans ?_
    change jet G.odd i (Fin.append _ _) = _
    congr 1
    funext a
    induction a using Fin.addCases <;> simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- An operator of the bulk is determined by its restriction to the defect. -/
theorem restrictOp_injective : Function.Injective (restrictOp (r := r) (s := s) G A) :=
  Function.LeftInverse.injective (extendOp_restrict G A)

theorem partialJet_restrict (c : κ) (q : Fin h → ℕ) (x : Alg G.odd (h+r)) :
    Operator.partialJet (Defect.Intrinsic.theory G.odd A r).odd (.inr c) q (restrictOp G A x) =
      0 := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, partialJet_scalar]
  | j i p => rw [restrictOp_jet, partialJet_jet, ite_eq_right fun h => Sum.inl_ne_inr h.1]
  | mul x y hx hy => rw [map_mul, partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Injective

variable [Fintype κ] (o : κ → Bool)

/-- An expression `∑ C_j Y^j`, with coefficients `C_j` in the bulk fields, is zero only if the
coefficients are zero. -/
theorem coefficients_zero {C : κ → Alg G.odd (h+r)}
    (hC : ∑ j, restrictOp G (cotangent h t o) (C j) * jet (line G o).odd (.inr (.inl j)) 0 = 0)
    (j : κ) : C j = 0 := by
  have h1 := congrArg (Operator.partialJet (line G o).odd (.inr (.inl j)) 0) hC
  have h2 : twist (line G o).odd ((line G o).odd (.inr (.inl j))).toNat
      (restrictOp G (cotangent h t o) (C j)) = 0 := by
    simpa [partialJet_mul, partialJet_restrict, partialJet_jet] using h1
  refine restrictOp_injective G (cotangent h t o) ?_
  rw [map_zero]
  rcases Nat.even_or_odd ((line G o).odd (.inr (.inl j))).toNat with hk | hk
  · rwa [twist_even _ hk] at h2
  · rw [twist_odd _ hk] at h2
    rw [← reflect_twice _ (restrictOp G (cotangent h t o) (C j)), h2, map_zero]

/-- **The density `(-1)^(r+s) ∑ b_i A^i_j Y^j + U` on the defect**, for a matrix `A` of operators of
the bulk, which are restricted to the defect. -/
def matrixDensity (A : Matrix κ κ (Alg G.odd (h+r))) (U : Alg (line G o).odd h) :
    Alg (line G o).odd h :=
  (-1 : ℂ) ^ (r+s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 *
    ∑ j, restrictOp G (cotangent h t o) (A i j) * jet (line G o).odd (.inr (.inl j)) 0 + U

end Restriction

/-- The data of a density on the defect which is linear in the momenta and in the fields of the
defect, up to a term `U` without momenta: a matrix `A` of operators in the bulk fields from
`B`, where `A^i_j` has the parity `1 + o i + o j`. -/
structure MatrixData {ι κ : Type} {h t r s : ℕ} (G : PairingData ι (h+r) (t+s)) (o : κ → Bool)
    (B : Set ι) where
  A : Matrix κ κ (Alg G.odd (h+r))
  U : Alg (line G o).odd h
  baseA : ∀ i j, A i j ∈ Algebra.adjoin ℂ {y | ∃ i ∈ B, ∃ p, jet G.odd i p = y}
  baseU : U ∈ defectBase G o B
  parityA : ∀ i j, Homogeneous G.odd ((o i).toNat + (o j).toNat + 1) (A i j)
  parityU : Homogeneous (line G o).odd (h + t) U

namespace MatrixData

variable {ι κ : Type} [Fintype κ] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {o : κ → Bool}
  {B : Set ι} (D : MatrixData G o B)

/-- The characteristics are `R^i = ∑ A^i_j Y^j`. -/
def data : DefectData G o B where
  R i := ∑ j, restrictOp G (cotangent h t o) (D.A i j) * jet (line G o).odd (.inr (.inl j)) 0
  U := D.U
  baseR i := sum_mem fun j _ => mul_mem (restrictOp_mem (D.baseA i j)) (defectBase_field j 0)
  baseU := D.baseU
  parityR i := Homogeneous.sum _ fun j _ => by
    refine ((restrictOp_homogeneous G _ (D.parityA i j)).mul (homogeneous_jet _ _ _)).congr ?_
    change (-1 : ℂ) ^ ((o i).toNat + (o j).toNat + 1 + (o j).toNat) = _
    cases o i <;> cases o j <;> norm_num
  parityU := D.parityU

/-- For some heights `l` the matrix is strictly triangular: `A^i_j = 0` unless `l j < l i`. -/
def Triangular : Prop := ∃ l : κ → ℕ, ∀ i j, D.A i j ≠ 0 → l j < l i

theorem lowering (hl : D.Triangular) : D.data.Lowering := by
  obtain ⟨l, hl⟩ := hl
  refine ⟨l, fun i => sum_mem fun j _ => ?_⟩
  by_cases h0 : D.A i j = 0
  · rw [h0, map_zero, zero_mul]
    exact zero_mem _
  · refine mul_mem ?_ (Algebra.subset_adjoin ⟨.inr (.inl j), hl i j h0, 0, rfl⟩)
    generalize D.A i j = x
    induction x using Operator.induction G.odd with
    | c z =>
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ z
    | j i p =>
      rw [restrictOp_jet]
      exact Algebra.subset_adjoin ⟨.inl (i, p ∘ Fin.natAdd h), trivial, _, rfl⟩
    | mul x y hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy

variable [Fintype ι] {F : Alg G.odd (h+r)} (hc : 0 < r+s)
  (hF : Homogeneous G.odd (h+r+(t+s)) F)

theorem charge_field (j : κ) : D.data.charge hc hF (jet (line G o).odd (.inr (.inl j)) 0) =
    ∑ k, restrictOp G (cotangent h t o) (D.A j k) * jet (line G o).odd (.inr (.inl k)) 0 :=
  (D.data.charge_field hc hF j 0).trans (iterD_zero _ _)

/-- The charge of the characteristics, `𝒬 R^i = ∑_k (𝒬 A^i_k - ∑_j ± A^i_j A^j_k) Y^k`. -/
theorem charge_R (i : κ) : D.data.charge hc hF (D.data.R i) =
    ∑ k, restrictOp G (cotangent h t o)
      (G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (D.A i k) -
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (D.A i j * D.A j k)) *
      jet (line G o).odd (.inr (.inl k)) 0 := by
  have h1 (j : κ) : twist (line G o).odd 1 (restrictOp G (cotangent h t o) (D.A i j)) =
      -((-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • restrictOp G (cotangent h t o) (D.A i j)) := by
    rw [twist_homogeneous 1 (restrictOp_homogeneous G _ (D.parityA i j)), one_mul, pow_succ,
      mul_neg_one, neg_smul]
  have h2 (k : κ) : restrictOp G (cotangent h t o)
      (G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (D.A i k) -
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (D.A i j * D.A j k)) =
      restrictOp G (cotangent h t o)
        (G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (D.A i k)) -
      ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (restrictOp G (cotangent h t o) (D.A i j) *
        restrictOp G (cotangent h t o) (D.A j k)) := by
    simp only [map_sub, map_sum, map_smul, map_mul]
  simp only [h2, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.mul_sum]
  refine (map_sum _ _ _).trans ?_
  simp only [DefectData.charge_mul, DefectData.charge_restrict, D.charge_field hc hF, h1]
  simp only [Finset.sum_add_distrib, neg_mul, smul_mul_assoc, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- **The Maurer–Cartan equation of a defect.** Let `F` define a theory in the bulk, and let
`TreeCoupled` hold, so that only graphs with a single edge join the bulk to the defect in the vector
field. Let there be a topological direction along the defect, or let `A` be triangular. Then `F` and
`E = (-1)^(r+s) ∑ b_i A^i_j Y^j + U` define a theory with a defect if and only if `𝒬 A^i_k = ∑_j
(-1)^(o i + o j) A^i_j A^j_k` in the algebra of local operators of the bulk, for the vector field
`𝒬` generated by `F`, and `𝒬 U` is a total derivative along the defect, up to a constant. -/
theorem consistent_iff (hB : G.Consistent F) (hd : 0 < h+t) (hm : TreeCoupled G F B)
    (ht : 1 ≤ t ∨ D.Triangular) :
    Consistent G (cotangent h t o) F (matrixDensity G o D.A D.U) ↔
      (∀ i k, G.evolution (fieldVariation G F) (fieldVariation_parity G hc hB.homogeneous)
        (D.A i k) = ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (D.A i j * D.A j k)) ∧
      (line G o).localClass (D.data.charge hc hB.homogeneous D.U) = 0 := by
  refine (D.data.consistent_iff hB hd hc hm (ht.imp_right D.lowering)).trans
    (and_congr_left' (forall_congr' fun i => ?_))
  rw [charge_R]
  constructor
  · exact fun h0 k => sub_eq_zero.mp (coefficients_zero G o h0 k)
  · exact fun h0 => Finset.sum_eq_zero fun k _ => by rw [h0 k, sub_self, map_zero, zero_mul]

end MatrixData

section Polynomials

variable {γ : Type} [Fintype γ]

/-- The derivative of a polynomial along the vector field `∑ v^i ∂_i`. -/
def derivAlong (v : γ → MvPolynomial γ ℂ) (w : MvPolynomial γ ℂ) : MvPolynomial γ ℂ :=
  ∑ i, v i * pderiv i w

/-- The derivative of a polynomial along a linear vector field, `∑ M^i_j X_j ∂_i w`. -/
def linearDeriv (M : Matrix γ γ ℂ) (w : MvPolynomial γ ℂ) : MvPolynomial γ ℂ :=
  derivAlong (fun i => ∑ j, M i j • X j) w

theorem linearDeriv_zero (M : Matrix γ γ ℂ) : linearDeriv M 0 = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [map_zero, mul_zero]

/-- The derivative depends linearly on the vector field. -/
def linearDerivMap (w : MvPolynomial γ ℂ) : Matrix γ γ ℂ →ₗ[ℂ] MvPolynomial γ ℂ where
  toFun M := linearDeriv M w
  map_add' M M' := by
    simp only [linearDeriv, derivAlong, Matrix.add_apply, add_smul, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [linearDeriv, derivAlong, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum,
      smul_mul_assoc, RingHom.id_apply]

variable {A I : Type*} [Ring A] [Algebra ℂ A] [Fintype I]

/-- A twisted derivation which acts on commuting elements `x` by matrices, `δ x = ∑ c_a M_a x`, acts
on the polynomials in `x` by the derivatives along these linear vector fields. -/
theorem derivation_linear (x : γ → A) (hx : ∀ i j, x i * x j = x j * x i) (δ : A →ₗ[ℂ] A)
    (τ : A →ₐ[ℂ] A) (hδ : ∀ a b, δ (a * b) = δ a * b + τ a * δ b)
    (h1 : ∀ z : ℂ, δ (algebraMap ℂ A z) = 0) (hτ : ∀ i, τ (x i) = x i) {c : I → A}
    (hc : ∀ i a, x i * c a = c a * x i) (M : I → Matrix γ γ ℂ)
    (hd : ∀ i, δ (x i) = bilin (fun a j => M a i j) c x) (w : MvPolynomial γ ℂ) :
    δ (centralEval x hx w) = ∑ a, c a * centralEval x hx (linearDeriv (M a) w) := by
  refine (derivation_centralEval x hx δ τ hδ h1 hτ (fun i j => ?_) w).trans ?_
  · simp only [hd, bilin, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hc, mul_assoc, hx, mul_assoc]
  · simp only [linearDeriv, derivAlong, map_sum, map_mul, map_smul, centralEval_X, hd, bilin,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
    exact Finset.sum_comm

theorem centralEval_congr {γ : Type*} {x y : γ → A} (hxy : x = y)
    (hx : ∀ i j, x i * x j = x j * x i) (hy : ∀ i j, y i * y j = y j * y i)
    (w : MvPolynomial γ ℂ) : centralEval x hx w = centralEval y hy w := by
  subst hxy
  rfl

end Polynomials

section Equation

variable {ι γ I δ : Type} [Fintype I] [Fintype δ] {odd : ι → Bool} {H : ℕ} {u : I → Alg odd H}
  {x : γ → Jet ι H} (hx : ∀ j, odd (x j).1 = false) {o : δ → Bool} {S : I → Matrix δ δ ℂ}
  {N : Matrix δ δ (MvPolynomial γ ℂ)} (hS : ∀ i p q, S i p q ≠ 0 → o p = o q)
  (hN : ∀ p q, N p q ≠ 0 → o p ≠ o q)

include hx in
theorem jets_central (w : MvPolynomial γ ℂ) (y : Alg odd H) :
    centralEval (jets odd x) (jets_commute hx) w * y =
      y * centralEval (jets odd x) (jets_commute hx) w := by
  have h1 : Homogeneous odd 0 (centralEval (jets odd x) (jets_commute hx) w) := by
    refine (fixed_centralEval _ (jets_commute hx) (reflectFields _ H) (fun j => ?_) w).trans
      (one_smul ℂ _).symm
    rw [reflect_jet, fieldSign, ite_eq_right (by simp [hx]), one_smul]
  simpa using (even_central ⟨0, rfl⟩ h1 y).symm

variable (u S N) in
/-- The matrix `∑ S_i u_i + N(x)`. -/
def linearMatrix : Matrix δ δ (Alg odd H) := fun p q =>
  ∑ i, S i p q • u i + centralEval (jets odd x) (jets_commute hx) (N p q)

include hS hN in
/-- The square of the matrix `∑ S_i u_i + N(x)`, with the signs of a graded matrix. -/
theorem linearMatrix_square (p q : δ) : ∑ r, (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) •
    (linearMatrix u hx S N p r * linearMatrix u hx S N r q) =
      bilin (fun i j => (S i * S j) p q) u u + ∑ i, u i * centralEval (jets odd x) (jets_commute hx)
        (∑ r, (S i p r • N r q - S i r q • N p r)) -
          centralEval (jets odd x) (jets_commute hx) ((N * N) p q) := by
  let A (p q : δ) := ∑ i, S i p q • u i
  let n (p q : δ) := centralEval (jets odd x) (jets_commute hx) (N p q)
  have h1 (r : δ) : (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) • A p r = A p r := by
    simp only [A, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : S i p r = 0
    · rw [h0, zero_smul, smul_zero]
    · rw [hS _ _ _ h0, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have h2 (r : δ) : (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) • n p r = -n p r := by
    by_cases h0 : N p r = 0
    · simp only [n, h0, map_zero, smul_zero, neg_zero]
    · have h3 := hN p r h0
      rw [show (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) = -1 by
        cases h4 : o p <;> cases h5 : o r <;> simp_all, neg_one_smul]
  have h3 (r : δ) : (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) •
      (linearMatrix u hx S N p r * linearMatrix u hx S N r q) =
        A p r * A r q + (A p r * n r q - n p r * A r q) - n p r * n r q := by
    change _ • ((A p r + n p r) * (A r q + n r q)) = _
    rw [← smul_mul_assoc, smul_add, h1, h2]
    noncomm_ring
  have h4 : ∑ r, A p r * A r q = bilin (fun i j => (S i * S j) p q) u u := by
    simp only [A, bilin, Matrix.mul_apply, Finset.sum_mul_sum, Finset.sum_smul, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h5 : ∑ r, (A p r * n r q - n p r * A r q) = ∑ i, u i *
      centralEval (jets odd x) (jets_commute hx) (∑ r, (S i p r • N r q - S i r q • N p r)) := by
    simp only [A, n, jets_central hx, map_sum, map_sub, map_smul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, mul_sub, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_comm
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib (f := fun r => _ + _), h4, h5]
  simp only [n, Matrix.mul_apply, map_sum, map_mul]

variable {g : I → Jet ι H} (hg : ∀ i, odd (g i).1 = true) (hi : Function.Injective g)
  (hj : Function.Injective x) {c : I → ℂ} (hu : ∀ i, u i = c i • jets odd g i)
  (h0 : ∀ i, c i ≠ 0)

include hS hN hg hi hj hu h0 in
/-- **The Maurer–Cartan equation for a matrix `A = ∑ S_i u_i + N(x)`** which is linear in odd
letters `u_i` and polynomial in even letters `x_j`. Let `𝒬` be a linear map with
`𝒬 (∑ S_i u_i) = ∑ K_ij u_i u_j` and `𝒬 N(x) = ∑ u_i P_i(x)`. The equation `𝒬 A = A²`, with the
signs of a graded matrix, holds if and only if `K_ij - S_i S_j` is symmetric in `i` and `j`,
`P_i = S_i N - N S_i` and `N² = 0`. -/
theorem linearMatrix_iff (Q : Alg odd H →ₗ[ℂ] Alg odd H) {K : I → I → Matrix δ δ ℂ}
    {P : I → Matrix δ δ (MvPolynomial γ ℂ)}
    (hK : ∀ p q, Q (∑ i, S i p q • u i) = bilin (fun i j => K i j p q) u u)
    (hP : ∀ p q, Q (centralEval (jets odd x) (jets_commute hx) (N p q)) =
      ∑ i, u i * centralEval (jets odd x) (jets_commute hx) (P i p q)) :
    (∀ p q, Q (linearMatrix u hx S N p q) = ∑ r, (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) •
        (linearMatrix u hx S N p r * linearMatrix u hx S N r q)) ↔
      (∀ i j, K i j - S i * S j = K j i - S j * S i) ∧
      (∀ i p q, P i p q = ∑ r, (S i p r • N r q - S i r q • N p r)) ∧ N * N = 0 := by
  have key (p q : δ) : Q (linearMatrix u hx S N p q) =
      ∑ r, (-1 : ℂ) ^ ((o p).toNat + (o r).toNat) •
        (linearMatrix u hx S N p r * linearMatrix u hx S N r q) ↔
      (∀ i j, (K i j - S i * S j) p q = (K j i - S j * S i) p q) ∧
      (∀ i, P i p q - ∑ r, (S i p r • N r q - S i r q • N p r) = 0) ∧ (N * N) p q = 0 := by
    rw [linearMatrix_square hx hS hN, ← sub_eq_zero]
    refine Iff.trans (Eq.congr ?_ rfl) (quadratic_zero_iff hg hi hu h0 hx hj
      (fun i j => (K i j - S i * S j) p q) _ _)
    rw [linearMatrix, map_add, hK, hP]
    simp only [bilin, Matrix.sub_apply, map_sub, mul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  refine (forall_congr' fun p => forall_congr' fun q => key p q).trans ⟨fun h => ⟨fun i j => ?_,
    fun i p q => sub_eq_zero.mp ((h p q).2.1 i), ?_⟩, fun ⟨h1, h2, h3⟩ p q => ⟨fun i j => ?_,
      fun i => sub_eq_zero.mpr (h2 i p q), congrFun (congrFun h3 p) q⟩⟩
  · exact Matrix.ext fun p q => (h p q).1 i j
  · exact Matrix.ext fun p q => (h p q).2.2
  · rw [h1]

end Equation

section Representations

variable {α β δ : Type} [Fintype δ] {L V M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V]
  [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] [AddCommGroup M] [Module ℂ M]
  [LieRingModule L M] [LieModule ℂ L M]

/-- The matrices of a representation in a basis, `ρ(x)^i_j = ⁅x, m_j⁆^i`. -/
def repMatrix (m : Module.Basis δ ℂ M) : L →ₗ[ℂ] Matrix δ δ ℂ :=
  (LinearMap.toMatrix m m).toLinearMap ∘ₗ (LieModule.toEnd ℂ L M : L →ₗ[ℂ] Module.End ℂ M)

theorem repMatrix_apply (m : Module.Basis δ ℂ M) (x : L) (i j : δ) :
    repMatrix m x i j = m.repr ⁅x, m j⁆ i := LinearMap.toMatrix_apply _ _ _ _ _

theorem repMatrix_mul (m : Module.Basis δ ℂ M) (x y : L) (i k : δ) :
    (repMatrix m x * repMatrix m y) i k = m.repr ⁅x, ⁅y, m k⁆⁆ i := by
  simp only [Matrix.mul_apply, repMatrix_apply]
  exact sum_coord m ((m.coord i).comp (LieModule.toEnd ℂ L M x)) ⁅y, m k⁆

/-- The matrices of a representation satisfy the commutation relations of the Lie algebra. -/
theorem repMatrix_lie (m : Module.Basis δ ℂ M) (x y : L) :
    repMatrix m ⁅x, y⁆ = repMatrix m x * repMatrix m y - repMatrix m y * repMatrix m x := by
  ext i k
  rw [Matrix.sub_apply, repMatrix_mul, repMatrix_mul, repMatrix_apply, lie_lie, map_sub,
    Finsupp.sub_apply]

theorem repMatrix_ne (m : Module.Basis δ ℂ M) {x : L} {v : M} (hv : (⁅x, v⁆ : M) ≠ 0) :
    repMatrix m x ≠ 0 := fun h0 => hv <| by
  have h1 : (LieModule.toEnd ℂ L M x : Module.End ℂ M) = 0 :=
    (LinearMap.toMatrix m m).injective (h0.trans (map_zero _).symm)
  exact LinearMap.congr_fun h1 v

/-- For some heights `l` the matrices `ρ(x)` are strictly triangular: `ρ(x)^i_j = 0` unless
`l j < l i`. This is so for `ρ = 0`, and for a nilpotent representation in a suitable basis
(`GaugeTheory.exists_triangular`). -/
def Triangular (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) : Prop :=
  ∃ l : δ → ℕ, ∀ x i j, ρ x i j ≠ 0 → l j < l i

variable (b : Module.Basis α ℂ L)

/-- A linear map which vanishes on the brackets of the vectors of a basis vanishes on all
brackets. -/
theorem lie_ext {A : Type*} [AddCommGroup A] [Module ℂ A] (l : L →ₗ[ℂ] A)
    (h : ∀ p q, l ⁅b p, b q⁆ = 0) (x y : L) : l ⁅x, y⁆ = 0 := by
  let f : L →ₗ[ℂ] L →ₗ[ℂ] A := LinearMap.mk₂ ℂ (fun x y => l ⁅x, y⁆)
    (fun x x' y => by rw [add_lie, map_add]) (fun c x y => by rw [smul_lie, map_smul])
    (fun x y y' => by rw [lie_add, map_add]) (fun c x y => by rw [lie_smul, map_smul])
  have hf : f = 0 := b.ext fun p => b.ext fun q => h p q
  exact LinearMap.congr_fun₂ hf x y

/-- For different odd letters `c^a` the operator `½ l([c, c])` is a total derivative, up to a
constant, if and only if the linear form `l` vanishes on the brackets. -/
theorem class_character {ι : Type} {H T : ℕ} [Fintype α] (G : PairingData ι H T) {g : α → ι}
    (hg : ∀ a, G.odd (g a) = true) (hi : Function.Injective g) (l : L →ₗ[ℂ] ℂ) :
    G.localClass (bilin (fun p q => (2 : ℂ)⁻¹ * l ⁅b p, b q⁆) (fun a => jet G.odd (g a) 0)
      (fun a => jet G.odd (g a) 0)) = 0 ↔ ∀ x y : L, l ⁅x, y⁆ = 0 := by
  refine (class_bilin_zero_iff G hg hi _).trans
    ⟨fun h2 => lie_ext b l fun p q => ?_, fun h2 p q => by rw [h2, h2]⟩
  have h3 := h2 p q
  rw [← lie_skew (b q) (b p), map_neg] at h3
  linear_combination h3

/-- The first condition of `linearMatrix_iff` for linear maps from the Lie algebra. -/
theorem commutator_iff {ρ ρ' τ : L →ₗ[ℂ] Matrix δ δ ℂ} :
    (∀ p q, (2 : ℂ)⁻¹ • τ ⁅b p, b q⁆ - ρ (b p) * ρ' (b q) =
      (2 : ℂ)⁻¹ • τ ⁅b q, b p⁆ - ρ' (b q) * ρ (b p)) ↔
      ∀ x y, τ ⁅x, y⁆ = ρ x * ρ' y - ρ' y * ρ x := by
  have h1 (x y : L) : τ ⁅y, x⁆ = -τ ⁅x, y⁆ := by rw [← lie_skew, map_neg]
  constructor
  · intro h
    let f : L →ₗ[ℂ] L →ₗ[ℂ] Matrix δ δ ℂ := LinearMap.mk₂ ℂ (fun x y => τ ⁅x, y⁆)
      (fun x x' y => by rw [add_lie, map_add]) (fun c x y => by rw [smul_lie, map_smul])
      (fun x y y' => by rw [lie_add, map_add]) (fun c x y => by rw [lie_smul, map_smul])
    let g : L →ₗ[ℂ] L →ₗ[ℂ] Matrix δ δ ℂ :=
      LinearMap.mk₂ ℂ (fun x y => ρ x * ρ' y - ρ' y * ρ x)
        (fun x x' y => by rw [map_add]; noncomm_ring)
        (fun c x y => by rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
        (fun x y y' => by rw [map_add]; noncomm_ring)
        (fun c x y => by rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    have hfg : f = g := b.ext fun p => b.ext fun q => by
      have h2 := h p q
      rw [h1 (b p) (b q)] at h2
      change τ ⁅b p, b q⁆ = ρ (b p) * ρ' (b q) - ρ' (b q) * ρ (b p)
      linear_combination (norm := module) h2
    exact fun x y => LinearMap.congr_fun₂ hfg x y
  · intro h p q
    rw [h1 (b p) (b q), h]
    module

variable [Fintype β] (e : Module.Basis β ℂ V)

/-- The second condition of `linearMatrix_iff` for linear maps from the Lie algebra: a matrix `N` of
polynomials on `V` is equivariant. -/
theorem equivariant_iff {ρ : L →ₗ[ℂ] Matrix δ δ ℂ} {N : Matrix δ δ (MvPolynomial β ℂ)} :
    (∀ p i k, linearDeriv (repMatrix e (b p)) (N i k) =
      ∑ j, (ρ (b p) i j • N j k - ρ (b p) j k • N i j)) ↔
      ∀ x i k, linearDeriv (repMatrix e x) (N i k) = ∑ j, (ρ x i j • N j k - ρ x j k • N i j) := by
  refine ⟨fun h x i k => ?_, fun h p => h (b p)⟩
  let g : L →ₗ[ℂ] MvPolynomial β ℂ :=
    { toFun := fun x => ∑ j, (ρ x i j • N j k - ρ x j k • N i j)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, Matrix.add_apply, Matrix.add_apply]
        module
      map_smul' := fun c x => by
        simp only [map_smul, Matrix.smul_apply, smul_assoc, ← smul_sub, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hfg : (linearDerivMap (N i k)).comp (repMatrix e) = g := b.ext fun p => h p i k
  exact LinearMap.congr_fun hfg x

section Blocks

/-- The action of `x ∈ L` on the sum of `V` and a space on which it acts by `ρ`. -/
def sumMatrix (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) : L →ₗ[ℂ] Matrix (β ⊕ δ) (β ⊕ δ) ℂ where
  toFun x := Matrix.fromBlocks (repMatrix e x) 0 0 (ρ x)
  map_add' x y := by rw [map_add, map_add, Matrix.fromBlocks_add, add_zero, add_zero]
  map_smul' c x := by
    rw [map_smul, map_smul, RingHom.id_apply, Matrix.fromBlocks_smul, smul_zero, smul_zero]

omit [Fintype δ] in
theorem sumMatrix_apply (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) (x : L) :
    sumMatrix e ρ x = Matrix.fromBlocks (repMatrix e x) 0 0 (ρ x) := rfl

/-- The matrices which map the first of two copies of a space to the second by `ρ(x)`. -/
def lowerMatrix (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) : L →ₗ[ℂ] Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ where
  toFun x := Matrix.fromBlocks 0 0 (ρ x) 0
  map_add' x y := by rw [map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' c x := by rw [map_smul, RingHom.id_apply, Matrix.fromBlocks_smul, smul_zero]

/-- The matrices `-ρ(x)ᵀ` of the dual of a representation. -/
def dualMatrix : L →ₗ[ℂ] Matrix β β ℂ where
  toFun x := -(repMatrix e x).transpose
  map_add' x y := by rw [map_add, Matrix.transpose_add, neg_add]
  map_smul' c x := by rw [map_smul, RingHom.id_apply, Matrix.transpose_smul, smul_neg]

end Blocks

end Representations

section Bulk

variable {H T : ℕ} {α β δ : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  (b : Module.Basis α ℂ L) (e : Module.Basis β ℂ V)

/-- The matrix `ρ(c) = ∑ ρ(b_a) c^a` of operators of the bulk. -/
def ghostMatrix (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) : Matrix δ δ (Alg (cotangentOdd H T (parity α β)) H) :=
  fun i j => ∑ a, ρ (b a) i j • ghost a

/-- The matrix `∑_(n ≤ m) σ_n(∂^n c) / n!`, where `n` runs over multi-indices for the holomorphic
directions of the bulk. -/
def taylorMatrix (σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ) (m : Fin H → ℕ) :
    Matrix δ δ (Alg (cotangentOdd H T (parity α β)) H) :=
  fun i j => ∑ n ∈ Finset.Iic m, ∑ a, σ n (b a) i j • taylor n (ghost a)

section Entries

omit [Fintype β]

omit [Fintype α] in
/-- An odd operator times an even entry of a graded matrix has the parity required for `A`. -/
theorem entry_parity {o : δ → Bool} {x : Alg (cotangentOdd H T (parity α β)) H} {z : ℂ} {i j : δ}
    (hx : Homogeneous _ 1 x) (hz : z ≠ 0 → o i = o j) :
    Homogeneous _ ((o i).toNat + (o j).toNat + 1) (z • x) := by
  by_cases h0 : z = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine (hx.congr ?_).smul _
    rw [hz h0]
    cases o j <;> norm_num

theorem ghostMatrix_base (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) (i j : δ) :
    ghostMatrix b ρ i j ∈ baseJets H T (parity α β) :=
  sum_mem fun a _ => Subalgebra.smul_mem _ (ghost_base a) _

theorem ghostMatrix_parity {o : δ → Bool} {ρ : L →ₗ[ℂ] Matrix δ δ ℂ}
    (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) (i j : δ) :
    Homogeneous (cotangentOdd H T (parity α β)) ((o i).toNat + (o j).toNat + 1)
      (ghostMatrix b ρ i j) :=
  Homogeneous.sum _ fun a _ => entry_parity (ghost_odd a) (hρ _ i j)

theorem taylorMatrix_base (σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ) (m : Fin H → ℕ) (i j : δ) :
    taylorMatrix b σ m i j ∈ baseJets H T (parity α β) := by
  refine sum_mem fun n _ => sum_mem fun a _ => Subalgebra.smul_mem _ ?_ _
  rw [ghost, taylor_jet]
  exact Subalgebra.smul_mem _ (baseJets_jet _ _) _

theorem taylorMatrix_parity {o : δ → Bool} {σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ} (m : Fin H → ℕ)
    (hσ : ∀ n x i j, σ n x i j ≠ 0 → o i = o j) (i j : δ) :
    Homogeneous (cotangentOdd H T (parity α β)) ((o i).toNat + (o j).toNat + 1)
      (taylorMatrix b σ m i j) :=
  Homogeneous.sum _ fun n _ => Homogeneous.sum _ fun a _ =>
    entry_parity (((ghost_odd a).iterD n).smul _) (hσ n _ i j)

omit [Fintype α] in
theorem polynomial_entry {o : δ → Bool} {N : Matrix δ δ (MvPolynomial β ℂ)}
    (hN : ∀ i j, N i j ≠ 0 → o i ≠ o j) (i j : δ) :
    Homogeneous (cotangentOdd H T (parity α β)) ((o i).toNat + (o j).toNat + 1)
      (polynomial (N i j)) := by
  by_cases h0 : N i j = 0
  · rw [h0, map_zero]
    exact Homogeneous.zero
  · refine (polynomial_even _).congr ?_
    have h1 := hN i j h0
    cases h2 : o i <;> cases h3 : o j <;> simp_all

end Entries

section Charges

omit [LieModule ℂ L V]

/-- The variation of a linear form in the ghosts, `𝒬 l(c) = ½ l([c, c])`. -/
theorem charge_ghosts (l : L →ₗ[ℂ] ℂ) : GaugeTheory.charge b e (H := H) (T := T)
    (∑ a, l (b a) • ghost a) = bilin (fun p q => (2 : ℂ)⁻¹ * l ⁅b p, b q⁆) ghost ghost := by
  have h1 (p q : α) := sum_coord b l ⁅b p, b q⁆
  simp only [map_sum, map_smul, charge_ghost, bilin, ← h1, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by rw [mul_left_comm]

/-- The indices of the letters `∂^n c^a / n!` with `n ≤ m`. -/
abbrev Index (α : Type) (m : Fin H → ℕ) : Type := {n // n ∈ Finset.Iic m} × α

/-- The letters `∂^n c^a / n!`. -/
abbrev letter (H T : ℕ) (α β : Type) (m : Fin H → ℕ) (I : Index α m) :
    Alg (cotangentOdd H T (parity α β)) H := taylor I.1 (ghost I.2)

/-- The variation of a linear form in the Taylor coefficients `c_n = ∂^n c / n!` of the ghosts,
`𝒬 ∑ l_n(c_n) = ½ ∑ l_(k+n)([c_k, c_n])`. -/
theorem charge_letters {m : Fin H → ℕ} (l : (Fin H → ℕ) → L →ₗ[ℂ] ℂ) (hl : ∀ n, ¬n ≤ m → l n = 0) :
    GaugeTheory.charge b e (∑ I : Index α m, l I.1 (b I.2) • letter H T α β m I) =
      bilin (fun I J : Index α m => (2 : ℂ)⁻¹ * l (I.1.val + J.1.val) ⁅b I.2, b J.2⁆)
        (letter H T α β m) (letter H T α β m) := by
  let c (n : Fin H → ℕ) (a : α) : Alg (cotangentOdd H T (parity α β)) H := taylor n (ghost a)
  have h1 (n : Fin H → ℕ) : ∑ a, l n (b a) • GaugeTheory.charge b e (c n a) =
      (2 : ℂ)⁻¹ • ∑ p, ∑ q, l n ⁅b p, b q⁆ • taylor n (ghost p * ghost q) := by
    have h2 (a : α) : GaugeTheory.charge b e (c n a) =
        taylor n (GaugeTheory.charge b e (ghost a)) := by
      have h3 : GaugeTheory.charge b e (T := T) (iterD _ n (ghost a)) =
          iterD _ n (GaugeTheory.charge b e (ghost a)) := MomentumData.charge_iterD _ _ _
      simp only [c, taylor, LinearMap.smul_apply, map_smul, h3]
    have h4 : ∑ a, l n (b a) • GaugeTheory.charge b e (c n a) =
        taylor n (GaugeTheory.charge b e (∑ a, l n (b a) • ghost a)) := by
      simp only [h2, map_sum, map_smul]
    rw [h4, charge_ghosts]
    simp only [bilin, map_sum, map_smul, mul_smul, Finset.smul_sum]
  have h5 (p q : α) : ∑ n ∈ Finset.Iic m, l n ⁅b p, b q⁆ • taylor (odd :=
      cotangentOdd H T (parity α β)) n (ghost p * ghost q) = ∑ k ∈ Finset.Iic m,
        ∑ n ∈ Finset.Iic m, l (k + n) ⁅b p, b q⁆ • (c k p * c n q) := by
    rw [Finset.sum_congr rfl fun n hn => by rw [taylor_mul _ _ n (Finset.mem_Iic.mp hn)]]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_Iic]
    split_ifs with h
    · rfl
    · rw [hl _ h, LinearMap.zero_apply, zero_smul]
  have h6 : bilin (fun I J : Index α m => (2 : ℂ)⁻¹ * l (I.1.val + J.1.val) ⁅b I.2, b J.2⁆)
      (letter H T α β m) (letter H T α β m) = (2 : ℂ)⁻¹ • ∑ k ∈ Finset.Iic m, ∑ p,
        ∑ n ∈ Finset.Iic m, ∑ q, l (k + n) ⁅b p, b q⁆ • (c k p * c n q) := by
    simp only [bilin, mul_smul, ← Finset.smul_sum]
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (Finset.Iic m)]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_)
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (Finset.Iic m)]
  simp only [map_sum, map_smul]
  rw [Fintype.sum_prod_type, Finset.sum_coe_sort (Finset.Iic m)
    (fun n => ∑ a, l n (b a) • GaugeTheory.charge b e (c n a)), h6]
  simp only [h1, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Iic m)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => h5 p q, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

end Charges

/-- The variation of a polynomial in the matter fields, `𝒬 w(X) = ∑ c^a (b_a X)^i ∂_i w(X)`. -/
theorem charge_polynomial_linear (w : MvPolynomial β ℂ) :
    GaugeTheory.charge b e (H := H) (T := T) (polynomial w) =
      ∑ a, ghost a * polynomial (linearDeriv (repMatrix e (b a)) w) := by
  simp only [charge_function, linearDeriv, derivAlong, repMatrix_apply, smul_eq_C_mul]

variable [Fintype δ] {o : δ → Bool}

omit [Fintype α] [Fintype β] in
theorem matter_injective : Function.Injective
    fun i : β => ((.inl (.inr i), 0) : Jet ((α ⊕ β) ⊕ (α ⊕ β)) H) :=
  fun _ _ h => Sum.inr.inj (Sum.inl.inj (Prod.ext_iff.mp h).1)

/-- **The Maurer–Cartan equation for `A = ρ(c) + N(X)`**: `ρ` is a representation, and `N` is
equivariant with `N² = 0`. -/
theorem ghostMatrix_iff {ρ : L →ₗ[ℂ] Matrix δ δ ℂ} {N : Matrix δ δ (MvPolynomial β ℂ)}
    (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) (hN : ∀ i j, N i j ≠ 0 → o i ≠ o j) :
    (∀ i k, GaugeTheory.charge b e (H := H) (T := T)
      ((ghostMatrix b ρ + N.map polynomial : Matrix δ δ _) i k) =
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) •
          ((ghostMatrix b ρ + N.map polynomial : Matrix δ δ _) i j *
            (ghostMatrix b ρ + N.map polynomial : Matrix δ δ _) j k)) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ x i k, linearDeriv (repMatrix e x) (N i k) = ∑ j, (ρ x i j • N j k - ρ x j k • N i j)) ∧
      N * N = 0 := by
  refine Iff.trans (linearMatrix_iff (odd := cotangentOdd H T (parity α β)) (u := ghost)
    (x := fun i : β => (.inl (.inr i), 0)) (fun _ => rfl) (S := fun a => ρ (b a)) (N := N)
    (fun a => hρ (b a)) hN (g := fun a => (.inl (.inl a), 0)) (fun _ => rfl)
    (fun a c h => Sum.inl.inj (Sum.inl.inj (Prod.ext_iff.mp h).1)) matter_injective
    (c := fun _ => 1) (fun _ => (one_smul ℂ _).symm) (fun _ => one_ne_zero)
    (GaugeTheory.charge b e) (K := fun p q => (2 : ℂ)⁻¹ • ρ ⁅b p, b q⁆)
    (P := fun a i k => linearDeriv (repMatrix e (b a)) (N i k)) (fun i k => ?_)
    fun i k => charge_polynomial_linear b e (N i k))
      (and_congr (commutator_iff b) (and_congr_left' (equivariant_iff b e)))
  exact charge_ghosts b e ((Matrix.entryLinearMap ℂ ℂ i k).comp ρ)

omit [LieModule ℂ L V] in
/-- **The Maurer–Cartan equation for `A = ∑ σ_n(∂^n c) / n!`**: the maps `x z^n ↦ σ_n(x)` define a
representation of the Lie algebra `L[z]` of polynomials with values in `L`. -/
theorem taylorMatrix_iff {σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ} {m : Fin H → ℕ}
    (hm : ∀ n, ¬n ≤ m → σ n = 0) (hσ : ∀ n x i j, σ n x i j ≠ 0 → o i = o j) :
    (∀ i k, GaugeTheory.charge b e (H := H) (T := T) (taylorMatrix b σ m i k) =
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) •
          (taylorMatrix b σ m i j * taylorMatrix b σ m j k)) ↔
      ∀ k n x y, σ (k + n) ⁅x, y⁆ = σ k x * σ n y - σ n y * σ k x := by
  have h1 : taylorMatrix (T := T) (β := β) b σ m = linearMatrix (letter H T α β m)
      (x := fun i : β => (.inl (.inr i), 0)) (fun _ => rfl) (fun I => σ I.1 (b I.2)) 0 := by
    funext i k
    refine Eq.trans ?_ ((congrArg _ (map_zero _)).trans (add_zero _)).symm
    rw [taylorMatrix, Fintype.sum_prod_type, ← Finset.sum_coe_sort (Finset.Iic m)]
  rw [h1]
  refine (linearMatrix_iff (odd := cotangentOdd H T (parity α β)) (u := letter H T α β m)
    (x := fun i : β => (.inl (.inr i), 0)) (fun _ => rfl) (S := fun I => σ I.1 (b I.2)) (N := 0)
    (fun I => hσ I.1 (b I.2)) (fun _ _ h => absurd rfl h)
    (g := fun I => (.inl (.inl I.2), I.1.val)) (fun _ => rfl) (fun I J h => ?_) matter_injective
    (fun I => taylor_jet I.1.val _) (fun I => factorials_ne I.1.val)
    (GaugeTheory.charge b e) (K := fun I J => (2 : ℂ)⁻¹ • σ (I.1.val + J.1.val) ⁅b I.2, b J.2⁆)
    (P := fun _ => 0) (fun i k => ?_) fun i k => ?_).trans ?_
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h
    exact Prod.ext (Subtype.ext h3) (Sum.inl.inj (Sum.inl.inj h2))
  · exact charge_letters b e (fun n => (Matrix.entryLinearMap ℂ ℂ i k).comp (σ n))
      fun n hn => by rw [hm n hn, LinearMap.comp_zero]
  · simp only [Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  · simp only [Matrix.zero_apply, smul_zero, sub_zero, Finset.sum_const_zero, implies_true,
      mul_zero, and_true]
    constructor
    · intro h k n
      by_cases hk : k ≤ m
      · by_cases hn : n ≤ m
        · refine (commutator_iff b).mp fun p q => ?_
          have h2 := h (⟨k, Finset.mem_Iic.mpr hk⟩, p) (⟨n, Finset.mem_Iic.mpr hn⟩, q)
          rwa [add_comm n k] at h2
        · intro x y
          rw [hm n hn, hm _ fun h' => hn (le_add_self.trans h')]
          simp
      · intro x y
        rw [hm k hk, hm _ fun h' => hk (le_self_add.trans h')]
        simp
    · intro h I J
      rw [add_comm J.1.val]
      exact (commutator_iff b).mpr (h I.1.val J.1.val) I.2 J.2

end Bulk

section Levels

variable {H T : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  (b : Module.Basis α ℂ L) (e : Module.Basis β ℂ V) (K : LinearMap.BilinForm ℂ L) (z : Fin H)

/-- The variation of the Chern–Simons term `½ K(c, ∂_z c)` for any bilinear form. -/
theorem charge_level : GaugeTheory.charge b e (H := H) (T := T) (chernSimons b K z) =
    trilin (fun p q r => (4 : ℂ)⁻¹ * K ⁅b p, b q⁆ (b r) - (2 : ℂ)⁻¹ * K (b p) ⁅b q, b r⁆)
      ghost ghost (fun r => (derivatives _ H).D z (ghost r)) := by
  let D := (derivatives (cotangentOdd H T (parity α β)) H).D z
  let d (r : α) : Alg (cotangentOdd H T (parity α β)) H := D (ghost r)
  have h1 (q : α) : GaugeTheory.charge b e (d q) = GaugeTheory.bracket b b ghost d q := by
    have h2 : D (GaugeTheory.bracket b b ghost ghost q) =
        (2 : ℂ) • GaugeTheory.bracket b b ghost d q := by
      have h3 := bracket_swap b (x := d) (y := ghost)
        (fun p r => anticommute ((ghost_odd p).derivative z) (ghost_odd r)) q
      rw [neg_neg, one_smul] at h3
      have h0 (p : α) : AlgHom.id ℂ (Alg (cotangentOdd H T (parity α β)) H) (ghost p) =
          (1 : ℂ) • ghost p := (one_smul ℂ _).symm
      refine (derivation_bilin D (AlgHom.id ℂ _) ((derivatives _ H).leibniz z) _ h0 ghost).trans ?_
      rw [one_smul, two_smul]
      exact congrArg (· + _) h3
    refine (GaugeTheory.charge_derivative b e z (ghost q)).trans ?_
    rw [charge_ghost, map_smul]
    exact (congrArg _ h2).trans (inv_smul_smul₀ two_ne_zero _)
  have h2 : bilin (fun p q => K (b p) (b q)) (GaugeTheory.bracket b b ghost ghost) d =
      trilin (fun p q r => K ⁅b p, b q⁆ (b r)) ghost ghost d :=
    (bilin_left _ _ _ _ _).trans (congrArg (fun k => trilin k ghost ghost d) (funext fun p =>
      funext fun q => funext fun r => sum_coord b (K.flip (b r)) ⁅b p, b q⁆))
  have h3 : bilin (fun p q => K (b p) (b q)) ghost (fun q => GaugeTheory.charge b e (d q)) =
      trilin (fun p q r => K (b p) ⁅b q, b r⁆) ghost ghost d := by
    simp only [h1]
    exact (bilin_right _ _ _ _ _).trans (congrArg (fun k => trilin k ghost ghost d) (funext fun p =>
      funext fun q => funext fun r => sum_coord b (K (b p)) ⁅b q, b r⁆))
  change GaugeTheory.charge b e ((2 : ℂ)⁻¹ • bilin _ ghost d) = trilin _ ghost ghost d
  rw [map_smul, charge_bilin, h2, h3]
  simp only [trilin, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  module

omit [Fintype β] in
/-- Up to a total derivative the Chern–Simons term depends only on the symmetric part of the
form. -/
theorem level_symmetric : chernSimons (T := T) (β := β) b K z =
    (2 : ℂ)⁻¹ • chernSimons b (K + K.flip) z + (4 : ℂ)⁻¹ • (derivatives _ H).D z
      (bilin (fun p q => K (b p) (b q)) ghost ghost) := by
  let D := (derivatives (cotangentOdd H T (parity α β)) H).D z
  let d (r : α) : Alg (cotangentOdd H T (parity α β)) H := D (ghost r)
  have h0 (p : α) : AlgHom.id ℂ (Alg (cotangentOdd H T (parity α β)) H) (ghost p) =
      (1 : ℂ) • ghost p := (one_smul ℂ _).symm
  have h1 : D (bilin (fun p q => K (b p) (b q)) ghost ghost) =
      bilin (fun p q => K (b p) (b q)) d ghost + bilin (fun p q => K (b p) (b q)) ghost d := by
    refine (derivation_bilin D (AlgHom.id ℂ _) ((derivatives _ H).leibniz z) _ h0 ghost).trans ?_
    rw [one_smul]
  have h2 : bilin (fun p q => K (b p) (b q)) d ghost =
      (-1 : ℂ) • bilin (fun p q => K (b q) (b p)) ghost d :=
    bilin_swap _ fun p q => anticommute ((ghost_odd p).derivative z) (ghost_odd q)
  have h3 : bilin (fun p q => (K + K.flip) (b p) (b q)) ghost d =
      bilin (fun p q => K (b p) (b q)) ghost d + bilin (fun p q => K (b q) (b p)) ghost d := by
    simp only [bilin, LinearMap.add_apply, LinearMap.BilinForm.flip_apply, add_smul, Finset.sum_add_distrib]
  change (2 : ℂ)⁻¹ • bilin (fun p q => K (b p) (b q)) ghost d = (2 : ℂ)⁻¹ • (2 : ℂ)⁻¹ •
    bilin (fun p q => (K + K.flip) (b p) (b q)) ghost d + (4 : ℂ)⁻¹ • D _
  rw [h1, h2, h3]
  module

omit [Fintype α] in
/-- The invariance of the symmetric part of a form can be checked on a basis. -/
theorem symmetric_ext (h : ∀ p q r, K ⁅b p, b q⁆ (b r) + K (b r) ⁅b p, b q⁆ =
    K (b p) ⁅b q, b r⁆ + K ⁅b q, b r⁆ (b p)) (x y u : L) :
    K ⁅x, y⁆ u + K u ⁅x, y⁆ = K x ⁅y, u⁆ + K ⁅y, u⁆ x := by
  let ad (x : L) : L →ₗ[ℂ] L := LieAlgebra.ad ℂ L x
  have h0 (x y u : L) : K ⁅x, y⁆ u = -K ⁅y, x⁆ u ∧ K u ⁅x, y⁆ = -K u ⁅y, x⁆ := by
    rw [← lie_skew x y, map_neg, map_neg]
    exact ⟨rfl, rfl⟩
  have h1 (q r : α) (x : L) : K ⁅x, b q⁆ (b r) + K (b r) ⁅x, b q⁆ =
      K x ⁅b q, b r⁆ + K ⁅b q, b r⁆ x := by
    have h2 : -((K.flip (b r)).comp (ad (b q)) + (K (b r)).comp (ad (b q))) =
        K.flip ⁅b q, b r⁆ + K ⁅b q, b r⁆ := b.ext fun p => by
      change -(K ⁅b q, b p⁆ (b r) + K (b r) ⁅b q, b p⁆) = K (b p) ⁅b q, b r⁆ + K ⁅b q, b r⁆ (b p)
      linear_combination h p q r - (h0 (b p) (b q) (b r)).1 - (h0 (b p) (b q) (b r)).2
    have h3 : -(K ⁅b q, x⁆ (b r) + K (b r) ⁅b q, x⁆) = K x ⁅b q, b r⁆ + K ⁅b q, b r⁆ x :=
      LinearMap.congr_fun h2 x
    linear_combination h3 + (h0 x (b q) (b r)).1 + (h0 x (b q) (b r)).2
  have h2 (r : α) (x y : L) : K ⁅x, y⁆ (b r) + K (b r) ⁅x, y⁆ = K x ⁅y, b r⁆ + K ⁅y, b r⁆ x := by
    have h3 : (K.flip (b r)).comp (ad x) + (K (b r)).comp (ad x) =
        -((K x).comp (ad (b r)) + (K.flip x).comp (ad (b r))) := b.ext fun q => by
      change K ⁅x, b q⁆ (b r) + K (b r) ⁅x, b q⁆ = -(K x ⁅b r, b q⁆ + K ⁅b r, b q⁆ x)
      linear_combination h1 q r x + (h0 (b q) (b r) x).1 + (h0 (b q) (b r) x).2
    have h4 : K ⁅x, y⁆ (b r) + K (b r) ⁅x, y⁆ = -(K x ⁅b r, y⁆ + K ⁅b r, y⁆ x) :=
      LinearMap.congr_fun h3 y
    linear_combination h4 - (h0 y (b r) x).1 - (h0 y (b r) x).2
  have h3 : K ⁅x, y⁆ + K.flip ⁅x, y⁆ = (K x).comp (ad y) + (K.flip x).comp (ad y) :=
    b.ext fun r => h2 r x y
  exact LinearMap.congr_fun h3 u

omit [Fintype α] [Fintype β] in
/-- An invariant form is symmetric on brackets, so its symmetric part is invariant. -/
theorem symmetric_of_invariant {K : LinearMap.BilinForm ℂ L}
    (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆) (x y u : L) :
    K ⁅x, y⁆ u + K u ⁅x, y⁆ = K x ⁅y, u⁆ + K ⁅y, u⁆ x := by
  have h1 (x y u : L) : K u ⁅x, y⁆ = K ⁅x, y⁆ u := by
    rw [hK x y u, ← lie_skew y u, map_neg, ← hK x u y, ← lie_skew x u, map_neg,
      LinearMap.neg_apply, neg_neg, hK u x y]
  rw [h1 x y u, hK x y u, h1 y u x]

end Levels

section Letters

variable {h t r s : ℕ} {α β δ : Type}

/-- The theory in the bulk: the ghosts `c^a`, the matter fields `X^i` and their momenta. -/
abbrev bulk (h t r s : ℕ) (α β : Type) : PairingData ((α ⊕ β) ⊕ (α ⊕ β)) (h+r) (t+s) :=
  cotangent (h+r) (t+s) (parity α β)

/-- The restriction of the operators of the bulk to the defect. -/
abbrev res (o : δ → Bool) : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r) →ₐ[ℂ]
    Alg (line (bulk h t r s α β) o).odd h := restrictOp (bulk h t r s α β) (cotangent h t o)

variable {o : δ → Bool}

/-- The field `Y^j` of the defect. -/
def defectField (j : δ) : Alg (line (bulk h t r s α β) o).odd h := jet _ (.inr (.inl j)) 0

/-- The momentum `b_j` of the field `Y^j`. -/
def defectMomentum (j : δ) : Alg (line (bulk h t r s α β) o).odd h := jet _ (.inr (.inr j)) 0

theorem res_ghost (a : α) : res (h := h) (t := t) (r := r) (s := s) (β := β) o (ghost a) =
    jet _ (.inl (.inl (.inl a), 0)) 0 := restrictOp_jet _ _ _ _

theorem res_derivative (z : Fin h) (a : α) : res (t := t) (r := r) (s := s) (β := β) o
    ((derivatives _ (h+r)).D (Fin.castAdd r z) (ghost a)) =
      (derivatives _ h).D z (jet _ (.inl (.inl (.inl a), 0)) 0) :=
  (restrictOp_derivative _ _ z _).trans (congrArg _ (res_ghost a))

section Ghosts

variable [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis α ℂ L)

/-- **The density `(-1)^(r+s) ∑ ρ(b_a)^i_j b_i c^a Y^j + U` on the defect.** -/
def matterDensity [Fintype δ] (ρ : L →ₗ[ℂ] Matrix δ δ ℂ)
    (U : Alg (line (bulk h t r s α β) o).odd h) : Alg (line (bulk h t r s α β) o).odd h :=
  (-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i *
    ∑ a, ∑ j, ρ (b a) i j • (res o (ghost a) * defectField j) + U

theorem matterDensity_eq [Fintype δ] (ρ : L →ₗ[ℂ] Matrix δ δ ℂ)
    (U : Alg (line (bulk h t r s α β) o).odd h) : matterDensity b ρ U =
      matrixDensity (bulk h t r s α β) o (ghostMatrix b ρ) U := by
  refine congrArg (fun x => (-1 : ℂ) ^ (r+s) • x + U) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (defectMomentum i * ·) ?_
  simp only [ghostMatrix, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

/-- The linear form `λ(c) = ∑ λ(b_a) c^a` in the ghosts on the defect. -/
def character (l : L →ₗ[ℂ] ℂ) : Alg (line (bulk h t r s α β) o).odd h :=
  ∑ a, l (b a) • res o (ghost a)

theorem character_base (l : L →ₗ[ℂ] ℂ) : character (o := o) b l ∈
    defectBase (bulk h t r s α β) o (Set.range Sum.inl) :=
  sum_mem fun a _ => Subalgebra.smul_mem _ (restrictOp_mem (ghost_base a)) _

theorem character_parity (hd : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) :
    Homogeneous (line (bulk h t r s α β) o).odd (h+t) (character b l) :=
  Homogeneous.sum _ fun a _ => ((restrictOp_homogeneous _ _ (ghost_odd a)).congr (by
    rw [pow_one, hd.neg_one_pow])).smul _

/-- The Chern–Simons terms `½ ∑_z K_z(c, ∂_z c)` for the holomorphic directions `z` along the
defect. -/
def levels (K : Fin h → LinearMap.BilinForm ℂ L) : Alg (line (bulk h t r s α β) o).odd h :=
  ∑ z, res o (chernSimons b (K z) (Fin.castAdd r z))

theorem levels_zero : levels (h := h) (t := t) (r := r) (s := s) (β := β) (o := o) b 0 = 0 :=
  Finset.sum_eq_zero fun z _ => by simp [chernSimons]

theorem levels_base (K : Fin h → LinearMap.BilinForm ℂ L) : levels (o := o) b K ∈
    defectBase (bulk h t r s α β) o (Set.range Sum.inl) :=
  sum_mem fun z _ => restrictOp_mem (chernSimons_base b (K z) _)

theorem levels_even (K : Fin h → LinearMap.BilinForm ℂ L) :
    Homogeneous (line (bulk h t r s α β) o).odd 2 (levels b K) :=
  Homogeneous.sum _ fun z _ => restrictOp_homogeneous _ _ (chernSimons_even b (K z) _)

end Ghosts

/-- The even matter fields on the defect: `X^i`, and `Y^j` if `o j = false`. The odd fields `Y^j`
are replaced by zero. -/
def evenField (o : δ → Bool) : β ⊕ δ → Alg (line (bulk h t r s α β) o).odd h :=
  Sum.elim (fun i => res o (matter i)) fun j => bif o j then 0 else defectField j

theorem evenField_even (i : β ⊕ δ) :
    Homogeneous (line (bulk h t r s α β) o).odd 0 (evenField o i) := by
  rcases i with i | j
  · exact restrictOp_homogeneous _ _ (matter_even i)
  · change Homogeneous _ 0 (bif o j then 0 else defectField j)
    cases hj : o j
    · refine (homogeneous_jet (line (bulk h t r s α β) o).odd (.inr (.inl j)) 0).congr ?_
      change (-1 : ℂ) ^ (o j).toNat = _
      rw [hj, Bool.toNat_false]
    · exact Homogeneous.zero

theorem evenField_commute (i j : β ⊕ δ) :
    evenField (h := h) (t := t) (r := r) (s := s) (α := α) o i * evenField o j =
      evenField o j * evenField o i := by
  simpa using even_central ⟨0, rfl⟩ (evenField_even (o := o) j) (evenField o i)

/-- A polynomial `w(X, Y)` in the matter fields of the bulk and the even fields of the defect. -/
def potential (o : δ → Bool) :
    MvPolynomial (β ⊕ δ) ℂ →ₐ[ℂ] Alg (line (bulk h t r s α β) o).odd h :=
  centralEval (evenField o) evenField_commute

theorem potential_mem (w : MvPolynomial (β ⊕ δ) ℂ) : potential (α := α) o w ∈
    defectBase (bulk h t r s α β) o (Set.range Sum.inl) := by
  refine Algebra.adjoin_le ?_ (centralEval_mem _ _ w)
  rintro _ ⟨i | j, rfl⟩
  · exact restrictOp_mem (matter_base i)
  · change (bif o j then 0 else defectField j) ∈ _
    cases o j
    · exact defectBase_field j 0
    · exact zero_mem _

theorem potential_even (w : MvPolynomial (β ⊕ δ) ℂ) :
    Homogeneous (line (bulk h t r s α β) o).odd 0 (potential o w) :=
  (fixed_centralEval _ evenField_commute (reflectFields _ h)
    (fun i => (evenField_even i).trans (one_smul ℂ _)) w).trans (one_smul ℂ _).symm

/-- If all fields `Y` are even, a polynomial `w(X, Y)` is a polynomial in different letters. -/
theorem evenField_letters : evenField (h := h) (t := t) (r := r) (s := s) (α := α) (β := β)
    (fun _ : δ => false) = fun i => jet (line (bulk h t r s α β) fun _ : δ => false).odd
      (Sum.elim (fun i => .inl (.inl (.inr i), 0)) (fun j => .inr (.inl j)) i) 0 := by
  funext i
  rcases i with i | i
  · exact restrictOp_jet _ _ _ _
  · rfl

end Letters

section Gauge

variable {h t r s : ℕ} {α β δ : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) {W : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}

variable (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
  (hB : (bulk h t r s α β).Consistent (density b e W)) (hc : 0 < r+s) {o : δ → Bool}

include hW in
/-- On the operators in the jets of `c` and `X` the vector field of the bulk density is `𝒬`. -/
theorem evolution_charge {x : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
    (hx : x ∈ baseJets (h+r) (t+s) (parity α β)) :
    (bulk h t r s α β).evolution (fieldVariation (bulk h t r s α β) (density b e W))
      (fieldVariation_parity (bulk h t r s α β) hc hB.homogeneous) x =
        GaugeTheory.charge b e x := by
  have hp := extra_parity b e hB
  revert hB
  rw [← density_data b e hW hp]
  exact fun hB => evolution_density (data b e hW hp) hc hB.homogeneous hx

variable [Fintype δ] (D : MatrixData (bulk h t r s α β) o (Set.range Sum.inl))

include hW in
/-- **The Maurer–Cartan equation of a defect in a gauge theory**, with a density `U`. -/
theorem maurerCartan_iff (hd : 0 < h+t) (ht : 1 ≤ t ∨ D.Triangular) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o D.A D.U) ↔
      (∀ i k, GaugeTheory.charge b e (D.A i k) =
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (D.A i j * D.A j k)) ∧
      (line (bulk h t r s α β) o).localClass (D.data.charge hc hB.homogeneous D.U) = 0 := by
  have h1 : TreeCoupled (bulk h t r s α β) (density b e W) (Set.range Sum.inl) := by
    rw [← density_data b e hW (extra_parity b e hB)]
    exact treeCoupled_density _ subset_rfl
  refine (D.consistent_iff hc hB hd h1 ht).trans (and_congr_left' ?_)
  exact forall_congr' fun i => forall_congr' fun k => by
    rw [evolution_charge b e hW hB hc (D.baseA i k)]

/-- The density with the matrix `A = ρ(c)` and a term `U` in the jets of `c`, `X` and `Y`. -/
def matterData {ρ : L →ₗ[ℂ] Matrix δ δ ℂ} (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)
    {U : Alg (line (bulk h t r s α β) o).odd h}
    (hU : U ∈ defectBase (bulk h t r s α β) o (Set.range Sum.inl)) (hU' : Homogeneous _ (h+t) U) :
    MatrixData (bulk h t r s α β) o (Set.range Sum.inl) :=
  ⟨ghostMatrix b ρ, U, ghostMatrix_base b ρ, hU, ghostMatrix_parity b hρ, hU'⟩

section Charge

include hW

/-- On the operators restricted from the bulk the total charge is `𝒬`. -/
theorem charge_res {x : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
    (hx : x ∈ baseJets (h+r) (t+s) (parity α β)) :
    D.data.charge hc hB.homogeneous (res o x) = res o (GaugeTheory.charge b e x) :=
  (D.data.charge_restrict hc hB.homogeneous x).trans
    (congrArg _ (evolution_charge b e hW hB hc hx))

/-- The variation `½ λ([c, c])` of `λ(c)` is a total derivative, up to a constant, if and only if
`λ` vanishes on the brackets. -/
theorem character_closed (l : L →ₗ[ℂ] ℂ) : (line (bulk h t r s α β) o).localClass
    (D.data.charge hc hB.homogeneous (character b l)) = 0 ↔ ∀ x y : L, l ⁅x, y⁆ = 0 := by
  have h1 : character (h := h) (t := t) (r := r) (s := s) (β := β) (o := o) b l =
      res o (∑ a, l (b a) • ghost a) := by simp only [character, map_sum, map_smul]
  rw [h1, charge_res b e hW hB hc D (sum_mem fun a _ => Subalgebra.smul_mem _ (ghost_base a) _),
    charge_ghosts, ← class_character b (line (bulk h t r s α β) o)
      (g := fun a => .inl (.inl (.inl a), 0)) (fun _ => rfl) (fun a c h => by simpa using h)]
  simp only [bilin, map_sum, map_smul, map_mul, res_ghost]

/-- If the symmetric parts of the forms are invariant, the variation of the Chern–Simons terms is a
total derivative. -/
theorem levels_closed {K : Fin h → LinearMap.BilinForm ℂ L}
    (hK : ∀ z x y u, K z ⁅x, y⁆ u + K z u ⁅x, y⁆ = K z x ⁅y, u⁆ + K z ⁅y, u⁆ x) :
    (line (bulk h t r s α β) o).localClass (D.data.charge hc hB.homogeneous (levels b K)) = 0 := by
  rw [levels, map_sum, map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [charge_res b e hW hB hc D (chernSimons_base b (K z) _), level_symmetric, map_add, map_smul,
    map_smul, GaugeTheory.charge_derivative, charge_chernSimons e (hK z), ← map_smul, ← map_smul,
    ← map_add]
  exact (congrArg _ (restrictOp_derivative _ _ z _)).trans (PairingData.localClass_derivative _ z _)

variable [LieModule ℂ L V] {ρ : L →ₗ[ℂ] Matrix δ δ ℂ}

/-- The variation of a polynomial, `𝒬 w(X, Y) = ∑ c^a (b_a w)(X, Y)`. -/
theorem potential_variation (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) (hD : D.A = ghostMatrix b ρ)
    (w : MvPolynomial (β ⊕ δ) ℂ) : D.data.charge hc hB.homogeneous (potential o w) =
      ∑ a, res o (ghost a) * potential o (linearDeriv (sumMatrix e ρ (b a)) w) := by
  refine derivation_linear (evenField o) evenField_commute (D.data.charge hc hB.homogeneous)
    (twist _ 1) (D.data.charge_mul hc hB.homogeneous) (D.data.charge_scalar hc hB.homogeneous)
    (fun i => ?_) (fun i a => ?_) (fun a => sumMatrix e ρ (b a)) (fun i => ?_) w
  · simpa using twist_homogeneous 1 (evenField_even i)
  · simpa using (even_central ⟨0, rfl⟩ (evenField_even i) (res o (ghost a))).symm
  · rcases i with i | i
    · refine (charge_res b e hW hB hc D (matter_base i)).trans ?_
      rw [charge_matter]
      simp only [bilin, map_sum, map_smul, map_mul, Fintype.sum_sum_type, sumMatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero, repMatrix_apply]
      rfl
    · change D.data.charge hc hB.homogeneous (bif o i then 0 else defectField i) = _
      have h1 (a : α) (j : δ) (h0 : ρ (b a) i j ≠ 0) : evenField (h := h) (t := t) (r := r) (s := s)
          (α := α) (β := β) o (.inr j) = bif o i then 0 else defectField j := by
        rw [hρ _ _ _ h0]
        rfl
      have h2 : bilin (fun a j => sumMatrix e ρ (b a) (.inr i) j) (fun a => res o (ghost a))
          (evenField (h := h) (t := t) (r := r) (s := s) (α := α) o) = ∑ a, ∑ j, ρ (b a) i j •
            (res o (ghost a) * bif o i then 0 else defectField j) := by
        simp only [bilin, Fintype.sum_sum_type, sumMatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : ρ (b a) i j = 0
        · rw [h0, zero_smul, zero_smul]
        · rw [h1 a j h0]
      rw [h2]
      cases o i
      · refine (D.charge_field hc hB.homogeneous i).trans ?_
        rw [hD]
        simp only [ghostMatrix, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
        exact Finset.sum_comm
      · simp only [Bool.cond_true, map_zero, mul_zero, smul_zero, Finset.sum_const_zero]

/-- If all fields `Y` are even, the variation of `w(X, Y) + ½ ∑_z K_z(c, ∂_z c)` is a total
derivative, up to a constant, if and only if `w` and the symmetric parts of the forms `K_z` are
invariant. -/
theorem potential_closed
    (D : MatrixData (bulk h t r s α β) (fun _ : δ => false) (Set.range Sum.inl))
    (hD : D.A = ghostMatrix b ρ) (w : MvPolynomial (β ⊕ δ) ℂ)
    (K : Fin h → LinearMap.BilinForm ℂ L) :
    (line (bulk h t r s α β) fun _ : δ => false).localClass
      (D.data.charge hc hB.homogeneous (potential _ w + levels b K)) = 0 ↔
        (∀ x, linearDeriv (sumMatrix e ρ x) w = 0) ∧
        ∀ z x y u, K z ⁅x, y⁆ u + K z u ⁅x, y⁆ = K z x ⁅y, u⁆ + K z ⁅y, u⁆ x := by
  let G := line (bulk h t r s α β) fun _ : δ => false
  let x : β ⊕ δ → Label ((α ⊕ β) ⊕ (α ⊕ β)) (δ ⊕ δ) r :=
    Sum.elim (fun i => .inl (.inl (.inr i), 0)) fun j => .inr (.inl j)
  have hx : Function.Injective x := by
    rintro (i | i) (j | j) h1 <;> simp_all [x]
  have hx' (i : β ⊕ δ) : G.odd (x i) = false := by
    rcases i with i | i <;> rfl
  have h1 := potential_variation b e hW hB hc D (fun _ _ _ _ => rfl) hD w
  constructor
  · intro h2
    have h3 (z : Fin h) (T : α → α → α → ℂ) : res (h := h) (t := t) (r := r) (s := s) (β := β)
        (fun _ : δ => false) (trilin T ghost ghost fun r =>
          (derivatives _ _).D (Fin.castAdd _ z) (ghost r)) = trilin T
            (fun a => jet G.odd (.inl (.inl (.inl a), 0)) 0)
            (fun a => jet G.odd (.inl (.inl (.inl a), 0)) 0)
            fun a => (derivatives G.odd h).D z (jet G.odd (.inl (.inl (.inl a), 0)) 0) := by
      simp only [trilin, map_sum, map_smul, map_mul, res_derivative, res_ghost]
      rfl
    rw [map_add, h1, levels, map_sum] at h2
    simp only [charge_res b e hW hB hc D (chernSimons_base b _ _), charge_level, h3, res_ghost,
      potential, centralEval_congr evenField_letters _
        (jets_commute (odd := G.odd) (x := fun j => (x j, 0)) hx')] at h2
    obtain ⟨h4, h5⟩ := class_cubic G (g := fun a => .inl (.inl (.inl a), 0)) (fun _ => rfl)
      (fun a c h => by simpa using h) hx' hx _ _ h2
    refine ⟨fun y => LinearMap.congr_fun
      (b.ext h4 : (linearDerivMap w).comp (sumMatrix e ρ) = 0) y, fun z => symmetric_ext b _ ?_⟩
    intro p q r
    have h6 := h5 z p q r
    have h7 (x y u : L) : K z ⁅x, y⁆ u = -K z ⁅y, x⁆ u ∧ K z u ⁅x, y⁆ = -K z u ⁅y, x⁆ := by
      rw [← lie_skew x y, map_neg, map_neg]
      exact ⟨rfl, rfl⟩
    linear_combination 2 * h6 + (1 / 2 : ℂ) * (h7 (b q) (b p) (b r)).1 -
      (1 / 2 : ℂ) * (h7 (b r) (b q) (b p)).1 + (h7 (b q) (b p) (b r)).2 -
        (h7 (b r) (b p) (b q)).2
  · rintro ⟨h2, h3⟩
    rw [map_add, map_add, levels_closed b e hW hB hc D h3, h1]
    simp only [h2, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

end Charge

end Gauge

end GaugeDefect

open GaugeDefect

section GaugeTheories

variable {h t r s : ℕ} {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {L V M : Type*}
  [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  (b : Module.Basis α ℂ L) (e : Module.Basis β ℂ V) (m : Module.Basis δ ℂ M)
  {W : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
  (hB : (bulk h t r s α β).Consistent (density b e W)) (hc : 0 < r+s) {o : δ → Bool}
  {ρ : L →ₗ[ℂ] Matrix δ δ ℂ} (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)

omit [LieModule ℂ L V] in
include hW hB hc in
/-- **The Maurer–Cartan equation of a defect in a gauge theory.** Let the density `F` of the bulk
define a theory, and let there be a topological direction along the defect. Let `A` be a matrix of
local operators of the bulk in the jets of the ghosts and the matter fields, where `A^i_j` has the
parity `1 + o i + o j`. Then `F` and `± ∑ b_i A^i_j Y^j` define a theory with a defect if and only
if `𝒬 A^i_k = ∑_j (-1)^(o i + o j) A^i_j A^j_k` for all `i` and `k`. -/
theorem gaugeDefect_maurerCartan_iff (ht : 1 ≤ t)
    {A : Matrix δ δ (Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r))}
    (hA : ∀ i j, A i j ∈ baseJets (h+r) (t+s) (parity α β))
    (hA' : ∀ i j, Homogeneous _ ((o i).toNat + (o j).toNat + 1) (A i j)) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o A 0) ↔
      ∀ i k, GaugeTheory.charge b e (A i k) =
        ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (A i j * A j k) :=
  (maurerCartan_iff b e hW hB hc ⟨A, 0, hA, zero_mem _, hA', Homogeneous.zero⟩
    (Nat.add_pos_right h ht) (.inl ht)).trans
      (and_iff_left ((congrArg _ (map_zero _)).trans (map_zero _)))

section Matter

variable (hd : 0 < h+t) (ht : 1 ≤ t ∨ Triangular ρ)

include hW hd ht in
/-- **Matter on a defect in a gauge theory, with any density `U`.** Let the density `F` of the bulk
define a theory. Let `ρ(b_a)` be arbitrary matrices which preserve the parity, and `U` any density
of the parity of `h+t` in the jets of `c`, `X` and `Y` on the defect. Let there be a topological
direction along the defect, or let the matrices be strictly triangular. Then `F` and
`± ∑ ρ(b_a)^i_j b_i c^a Y^j + U` define a theory with a defect if and only if `ρ` is a
representation of the gauge algebra and `𝒬 U` is a total derivative along the defect, up to a
constant. Here `𝒬 c = ½ [c, c]`, `𝒬 X = [c, X]` and `𝒬 Y = ρ(c) Y`. -/
theorem gaugeDefect_operator_iff {U : Alg (line (bulk h t r s α β) o).odd h}
    (hU : U ∈ defectBase (bulk h t r s α β) o (Set.range Sum.inl)) (hU' : Homogeneous _ (h+t) U) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W) (matterDensity b ρ U) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (line (bulk h t r s α β) o).localClass
        ((matterData b hρ hU hU').data.charge hc hB.homogeneous U) = 0 := by
  have h1 : 1 ≤ t ∨ (matterData b hρ hU hU').Triangular := by
    refine ht.imp_right fun ⟨l, hl⟩ => ⟨l, fun i j h0 => ?_⟩
    by_contra h1
    exact h0 (Finset.sum_eq_zero fun a _ => by
      rw [not_not.mp (mt (hl (b a) i j) h1), zero_smul])
  have h2 := ghostMatrix_iff (H := h+r) (T := t+s) b e hρ (N := 0) fun _ _ h => absurd rfl h
  rw [Matrix.map_zero _ (map_zero _), add_zero] at h2
  rw [matterDensity_eq]
  refine (maurerCartan_iff b e hW hB hc (matterData b hρ hU hU') hd h1).trans
    (and_congr_left' (h2.trans (and_iff_left ⟨fun x i k => ?_, zero_mul 0⟩)))
  simp [linearDeriv_zero]

include hW hB hc hρ hd ht in
/-- **Matter on a defect in a gauge theory.** Let the density `F` of the bulk define a theory. Let
`ρ(b_a)` be arbitrary matrices which preserve the parity. Let there be a topological direction along
the defect, or let the matrices be strictly triangular. Then `F` and `± ∑ ρ(b_a)^i_j b_i c^a Y^j`
define a theory with a defect if and only if `ρ` is a representation of the gauge algebra. -/
theorem gaugeDefect_iff :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W) (matterDensity b ρ 0) ↔
      ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := by
  rw [gaugeDefect_operator_iff b e hW hB hc hρ hd ht (zero_mem _) Homogeneous.zero, map_zero,
    map_zero, and_iff_left rfl]

end Matter

include hW hB hc in
/-- **Every representation gives matter on the defect.** Let `M` be a finite-dimensional
representation of the gauge algebra, with a basis for which the action preserves the parities of the
fields `Y^i`. If there is a topological direction along the defect, `F` and
`± ∑ b_i ⁅b_a, m_j⁆^i c^a Y^j` define a theory with a defect. -/
theorem gaugeDefect_matter (ht : 1 ≤ t) (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      ((-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i * ∑ a, ∑ j,
        m.repr ⁅b a, m j⁆ i • (res o (ghost a) * defectField j)) := by
  have h1 := (gaugeDefect_iff b e hW hB hc (ρ := repMatrix m) (o := o)
    (fun x i j => by rw [repMatrix_apply]; exact ho x i j) (Nat.add_pos_right h ht) (.inl ht)).mpr
      (repMatrix_lie m)
  simpa only [matterDensity, add_zero, repMatrix_apply] using h1

/-- **Wilson lines** in BF theory with matter in `V`: a line `ℝ` with fields in a representation `M`
and their momenta, for every bulk `ℂ^r × ℝ^(1+s)` with `r+s ≥ 1`. The fields in `M` and their
momenta form a quantum mechanics on the line. This is not a single Wilson line in `M`, see the
header. -/
theorem gaugeDefect_wilsonLine {r s : ℕ} (hc : 0 < r+s)
    (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) :
    Consistent (bulk 0 1 r s α β) (cotangent 0 1 o) (density b e 0)
      ((-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i * ∑ a, ∑ j,
        m.repr ⁅b a, m j⁆ i • (res o (ghost a) * defectField j)) :=
  gaugeDefect_matter b e m (zero_mem _) (gauge_matter b e (Nat.le_add_right 1 s)) hc le_rfl ho

variable {b e} in
/-- **Wilson lines in gauge theories with a superpotential and Chern–Simons levels**: the same
fields on the line as in `gaugeDefect_wilsonLine`. The dimension `(H,T) = (r, 1+s)` of the bulk is
even, `w` is an invariant polynomial on `V`, and the `K_z` are invariant bilinear forms on `L`. -/
theorem gaugeDefect_wilsonLine_superpotential {r s : ℕ} (hc : 0 < r+s) (he : Even (0+r+(1+s)))
    {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    {K : Fin (0+r) → LinearMap.BilinForm ℂ L} (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆)
    (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) :
    Consistent (bulk 0 1 r s α β) (cotangent 0 1 o)
      (density b e (polynomial w + ∑ z, chernSimons b (K z) z))
      ((-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i * ∑ a, ∑ j,
        m.repr ⁅b a, m j⁆ i • (res o (ghost a) * defectField j)) :=
  gaugeDefect_matter b e m (potential_base b w K)
    (gauge_superpotential (Nat.le_add_right 1 s) he hw hK) hc le_rfl ho

include hW hB hc in
/-- **The strength of the coupling is not a free parameter.** Let there be a topological direction
along the defect. Let `M` be a representation in which some bracket `⁅x, y⁆` does not act by zero.
The matrices `z ρ_M(b_a)` define a theory with a defect if and only if `z = 0` or `z = 1`. -/
theorem gaugeDefect_scaled_iff (ht : 1 ≤ t)
    (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) {x y : L} {v : M}
    (hv : (⁅⁅x, y⁆, v⁆ : M) ≠ 0) (z : ℂ) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matterDensity b (z • repMatrix m) 0) ↔ z = 0 ∨ z = 1 := by
  have h0 (x : L) (i j : δ) (h1 : (z • repMatrix m : L →ₗ[ℂ] Matrix δ δ ℂ) x i j ≠ 0) :
      o i = o j := by
    refine ho x i j fun h2 => h1 ?_
    rw [LinearMap.smul_apply, Matrix.smul_apply, repMatrix_apply, h2, smul_zero]
  have h1 (x y : L) : (z • repMatrix m : L →ₗ[ℂ] Matrix δ δ ℂ) x * (z • repMatrix m) y -
      (z • repMatrix m : L →ₗ[ℂ] Matrix δ δ ℂ) y * (z • repMatrix m) x =
        (z * z) • repMatrix m ⁅x, y⁆ := by
    rw [repMatrix_lie, smul_sub]
    simp only [LinearMap.smul_apply, smul_mul_smul_comm]
  rw [gaugeDefect_iff b e hW hB hc h0 (Nat.add_pos_right h ht) (.inl ht)]
  simp only [h1]
  constructor
  · intro h2
    have h4 : (z - z * z) • repMatrix m ⁅x, y⁆ = 0 := by
      rw [sub_smul, ← h2 x y, LinearMap.smul_apply, sub_self]
    have h5 : z * (1 - z) = 0 := by
      linear_combination (smul_eq_zero.mp h4).resolve_right (repMatrix_ne m hv)
    exact (mul_eq_zero.mp h5).imp_right fun h6 => (sub_eq_zero.mp h6).symm
  · rintro (rfl | rfl) x y <;> simp

/-- **Nilpotent matter on defects of any dimension.** Every finite-dimensional nilpotent
representation `M` has a basis for which matter in `M`, with only even or only odd fields, defines a
theory on every defect of dimension at least one, also without topological directions along it. -/
theorem exists_gaugeDefect_nilpotent (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
    (hB : (bulk h t r s α β).Consistent (density b e W)) (hc : 0 < r+s) (hd : 0 < h+t) (M : Type*)
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]
    [LieModule.IsNilpotent L M] (q : Bool) : ∃ (n : ℕ) (m : Module.Basis (Fin n) ℂ M),
      Consistent (bulk h t r s α β) (cotangent h t fun _ : Fin n => q) (density b e W)
        (matterDensity b (repMatrix m) 0) := by
  obtain ⟨n, m, l, hl⟩ := exists_triangular L M
  exact ⟨n, m, (gaugeDefect_iff b e hW hB hc (fun _ _ _ _ => rfl) hd (.inr ⟨l, fun x i j h0 =>
    hl x i j (by rwa [repMatrix_apply] at h0)⟩)).mpr (repMatrix_lie m)⟩

section Operators

include hW hB hc hρ in
/-- **A character of the gauge algebra on a defect of odd dimension.** Let `λ` be a linear form on
`L`. Then `F` and `± ∑ ρ(b_a)^i_j b_i c^a Y^j + λ(c)` define a theory with a defect if and only if
`ρ` is a representation and `λ` vanishes on the brackets. For triangular `ρ`, in particular for
`ρ = 0`, this holds also without topological directions along the defect. -/
theorem gaugeDefect_character_iff (hd : Odd (h+t)) (ht : 1 ≤ t ∨ Triangular ρ) (l : L →ₗ[ℂ] ℂ) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matterDensity b ρ (character b l)) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x y : L, l ⁅x, y⁆ = 0 := by
  rw [gaugeDefect_operator_iff b e hW hB hc hρ hd.pos ht (character_base b l)
    (character_parity b hd l), character_closed b e hW hB hc]

include hW hB hc hρ in
/-- **A potential and Chern–Simons terms on a defect of even dimension.** Let there be a topological
direction along the defect, or let the matrices `ρ(b_a)` be strictly triangular. Let `ρ` be a
representation, `w` an invariant polynomial in the matter fields `X` of the bulk and the even fields
`Y` of the defect, and `K_z` invariant bilinear forms on `L`, one for each holomorphic direction `z`
along the defect. Then `F` and `± ∑ ρ(b_a)^i_j b_i c^a Y^j + w(X, Y) + ½ ∑_z K_z(c, ∂_z c)` define a
theory with a defect. -/
theorem gaugeDefect_potential (hd : 0 < h+t) (he : Even (h+t)) (ht : 1 ≤ t ∨ Triangular ρ)
    (hr : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) {w : MvPolynomial (β ⊕ δ) ℂ}
    (hw : ∀ x, linearDeriv (sumMatrix e ρ x) w = 0) {K : Fin h → LinearMap.BilinForm ℂ L}
    (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matterDensity b ρ (potential o w + levels b K)) := by
  have hU' : Homogeneous (line (bulk h t r s α β) o).odd (h+t) (potential o w + levels b K) :=
    ((potential_even w).congr (by rw [pow_zero, he.neg_one_pow])).add
      ((levels_even b K).congr (by rw [even_two.neg_one_pow, he.neg_one_pow]))
  rw [gaugeDefect_operator_iff b e hW hB hc hρ hd ht (add_mem (potential_mem w) (levels_base b K))
    hU']
  refine ⟨hr, ?_⟩
  rw [map_add, map_add, levels_closed b e hW hB hc _ fun z => symmetric_of_invariant (hK z),
    potential_variation b e hW hB hc _ hρ rfl]
  simp only [hw, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

/-- **The criterion for a potential and Chern–Simons terms.** Let there be a topological direction
along the defect, or let the matrices `ρ(b_a)` be strictly triangular. Let the defect have even
dimension and even fields `Y`, let `w` be a polynomial in the matter fields `X` and `Y` and `K_z`
any bilinear forms on `L`, one for each holomorphic direction `z` along the defect. Then `F` and
`± ∑ ρ(b_a)^i_j b_i c^a Y^j + w(X, Y) + ½ ∑_z K_z(c, ∂_z c)` define a theory with a defect if and
only if `ρ` is a representation, `w` is invariant and the symmetric parts of the `K_z` are
invariant. The antisymmetric parts contribute total derivatives. -/
theorem gaugeDefect_potential_iff (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
    (hB : (bulk h t r s α β).Consistent (density b e W)) (hc : 0 < r+s) (hd : 0 < h+t)
    (he : Even (h+t)) (ht : 1 ≤ t ∨ Triangular ρ) (w : MvPolynomial (β ⊕ δ) ℂ)
    (K : Fin h → LinearMap.BilinForm ℂ L) :
    Consistent (bulk h t r s α β) (cotangent h t fun _ : δ => false) (density b e W)
      (matterDensity b ρ (potential _ w + levels b K)) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ x, linearDeriv (sumMatrix e ρ x) w = 0) ∧
        ∀ z x y u, K z ⁅x, y⁆ u + K z u ⁅x, y⁆ = K z x ⁅y, u⁆ + K z ⁅y, u⁆ x := by
  have hU' : Homogeneous (line (bulk h t r s α β) fun _ : δ => false).odd (h+t)
      (potential _ w + levels b K) :=
    ((potential_even w).congr (by rw [pow_zero, he.neg_one_pow])).add
      ((levels_even b K).congr (by rw [even_two.neg_one_pow, he.neg_one_pow]))
  rw [gaugeDefect_operator_iff b e hW hB hc (fun _ _ _ _ => rfl) hd ht
    (add_mem (potential_mem w) (levels_base b K)) hU', potential_closed b e hW hB hc _ rfl]

end Operators

section Couplings

include hW hB hc hρ in
/-- **Complexes on the defect.** Let there be a topological direction along the defect. Let `N(X)`
be a matrix of polynomials in the matter fields of the bulk, which maps fields of one parity to
fields of the other. The density `± ∑ b_i (ρ(c)^i_j + N(X)^i_j) Y^j` defines a theory with a defect
if and only if `ρ` is a representation, `N` is equivariant and `N² = 0`. -/
theorem gaugeDefect_complex_iff (ht : 1 ≤ t) {N : Matrix δ δ (MvPolynomial β ℂ)}
    (hN : ∀ i j, N i j ≠ 0 → o i ≠ o j) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o (ghostMatrix b ρ + N.map polynomial) 0) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ x i k, linearDeriv (repMatrix e x) (N i k) =
        ∑ j, (ρ x i j • N j k - ρ x j k • N i j)) ∧ N * N = 0 :=
  (gaugeDefect_maurerCartan_iff b e hW hB hc ht
    (fun i j => add_mem (ghostMatrix_base b ρ i j) (polynomial_base _))
    fun i j => (ghostMatrix_parity b hρ i j).add (polynomial_entry hN i j)).trans
      (ghostMatrix_iff b e hρ hN)

omit [LieModule ℂ L V] in
include hW hB hc in
/-- **Representations of the Lie algebra of jets.** Let there be a topological direction along the
defect. Let the linear maps `σ_n` from `L` to the matrices, for the multi-indices `n` of the
holomorphic directions of the bulk, vanish unless `n ≤ m`. The density `± ∑ b_i A^i_j Y^j` with
`A = ∑_n σ_n(∂^n c) / n!` defines a theory with a defect if and only if `x z^n ↦ σ_n(x)` is a
representation of the Lie algebra `L[z]` of polynomials with values in `L`. -/
theorem gaugeDefect_taylor_iff (ht : 1 ≤ t) {σ : (Fin (h+r) → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ}
    {m : Fin (h+r) → ℕ} (hm : ∀ n, ¬n ≤ m → σ n = 0)
    (hσ : ∀ n x i j, σ n x i j ≠ 0 → o i = o j) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o (taylorMatrix b σ m) 0) ↔
      ∀ k n x y, σ (k + n) ⁅x, y⁆ = σ k x * σ n y - σ n y * σ k x :=
  (gaugeDefect_maurerCartan_iff b e hW hB hc ht (taylorMatrix_base b σ m)
    (taylorMatrix_parity b m hσ)).trans (taylorMatrix_iff b e hm hσ)

omit [LieModule ℂ L V] in
include hW hB hc hρ in
/-- **Coupling to the first derivative of the ghosts.** Let there be a topological direction along
the defect. Let `z` be a holomorphic direction of the bulk, for example a direction normal to the
defect. The density `± ∑ b_i A^i_j Y^j` with `A = ρ(c) + ρ'(∂_z c)` defines a theory with a defect
if and only if `x + y z ↦ ρ(x) + ρ'(y)` is a representation of the Lie algebra `L[z]/(z²)`. -/
theorem gaugeDefect_derivative_iff (ht : 1 ≤ t) (z : Fin (h+r)) {ρ' : L →ₗ[ℂ] Matrix δ δ ℂ}
    (hρ' : ∀ x i j, ρ' x i j ≠ 0 → o i = o j) :
    Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o (fun i j => ∑ a, (ρ (b a) i j • ghost a +
        ρ' (b a) i j • (derivatives _ (h+r)).D z (ghost a))) 0) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ x y, ρ' ⁅x, y⁆ = ρ x * ρ' y - ρ' y * ρ x) ∧ ∀ x y, ρ' x * ρ' y = ρ' y * ρ' x := by
  let ε : Fin (h+r) → ℕ := Pi.single z 1
  let σ (n : Fin (h+r) → ℕ) : L →ₗ[ℂ] Matrix δ δ ℂ := if n = 0 then ρ else if n = ε then ρ' else 0
  have hε : ε ≠ 0 := fun h0 => by simpa [ε] using congrFun h0 z
  have h0 : σ 0 = ρ := ite_eq_left rfl
  have h1 : σ ε = ρ' := (ite_eq_right hε).trans (ite_eq_left rfl)
  have hm (n : Fin (h+r) → ℕ) (hn : ¬n ≤ ε) : σ n = 0 := by
    rw [le_single, not_or] at hn
    exact (ite_eq_right hn.1).trans (ite_eq_right hn.2)
  have h2 : σ (ε + ε) = 0 := hm _ fun h => by simpa [ε] using h z
  have hσ (n : Fin (h+r) → ℕ) (x : L) (i j : δ) (hn : σ n x i j ≠ 0) : o i = o j := by
    by_cases h3 : n ≤ ε
    · rcases le_single.mp h3 with rfl | rfl
      · exact hρ x i j (by rwa [h0] at hn)
      · exact hρ' x i j (by rwa [h1] at hn)
    · rw [hm n h3] at hn
      exact absurd rfl hn
  have hA : taylorMatrix (T := t+s) (β := β) b σ ε = fun i j => ∑ a, (ρ (b a) i j • ghost a +
      ρ' (b a) i j • (derivatives _ (h+r)).D z (ghost a)) := by
    have h3 : Finset.Iic ε = {0, ε} := by
      ext n
      rw [Finset.mem_Iic, le_single, Finset.mem_insert, Finset.mem_singleton]
    funext i j
    rw [taylorMatrix, h3, Finset.sum_pair hε.symm, h0, h1, ← Finset.sum_add_distrib]
    simp only [taylor_zero, ε, taylor_single]
  rw [← hA, gaugeDefect_taylor_iff b e hW hB hc ht hm hσ]
  constructor
  · intro h3
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simpa only [add_zero, h0] using h3 0 0 x y
    · simpa only [zero_add, h0, h1] using h3 0 ε x y
    · have h4 := h3 ε ε x y
      rw [h2, h1] at h4
      exact sub_eq_zero.mp h4.symm
  · rintro ⟨h3, h4, h5⟩ k n x y
    by_cases hk : k ≤ ε
    · by_cases hn : n ≤ ε
      · rcases le_single.mp hk with rfl | rfl <;> rcases le_single.mp hn with rfl | rfl
        · simpa only [add_zero, h0] using h3 x y
        · rw [zero_add, h0, h1, h4]
        · rw [add_zero, h0, h1, ← lie_skew, map_neg, h4, neg_sub]
        · rw [h2, h1, h5 x y, sub_self]
          rfl
      · rw [hm n hn, hm _ fun h' => hn (le_add_self.trans h')]
        simp
    · rw [hm k hk, hm _ fun h' => hk (le_self_add.trans h')]
      simp

end Couplings

section Examples

omit [LieModule ℂ L V] in
include hW hB hc in
/-- **A matter field and its first derivative.** Let there be a topological direction along the
defect, and let `M` be a representation. Two copies `Y_0` and `Y_1` of the fields of `M` with
`𝒬 Y_0 = c Y_0` and `𝒬 Y_1 = c Y_1 + (∂_z c) Y_0` define a theory with a defect. These are the
variations of the value and of the first derivative in the direction `z` of a field which is defined
near the defect. -/
theorem gaugeDefect_firstJet (ht : 1 ≤ t) (z : Fin (h+r))
    (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) :
    Consistent (bulk h t r s α β) (cotangent h t (Sum.elim o o)) (density b e W)
      (matrixDensity (bulk h t r s α β) (Sum.elim o o)
        (fun i j => ∑ a, (sumMatrix m (repMatrix m) (b a) i j • ghost a +
          lowerMatrix (repMatrix m) (b a) i j • (derivatives _ (h+r)).D z (ghost a))) 0) := by
  have h0 (x : L) (i j : δ) (h1 : repMatrix m x i j ≠ 0) : o i = o j :=
    ho x i j (by rwa [repMatrix_apply] at h1)
  refine (gaugeDefect_derivative_iff b e hW hB hc ?_ ht z ?_).mpr ⟨fun x y => ?_, fun x y => ?_,
    fun x y => ?_⟩
  · rintro x (i | i) (j | j) h1
    · exact h0 x i j h1
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact h0 x i j h1
  · rintro x (i | i) (j | j) h1
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact h0 x i j h1
    · exact absurd rfl h1
  · simp [sumMatrix_apply, repMatrix_lie, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  · change Matrix.fromBlocks 0 0 (repMatrix m ⁅x, y⁆) 0 =
      sumMatrix m (repMatrix m) x * Matrix.fromBlocks 0 0 (repMatrix m y) 0 -
        Matrix.fromBlocks 0 0 (repMatrix m y) 0 * sumMatrix m (repMatrix m) x
    simp [sumMatrix_apply, repMatrix_lie, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  · change Matrix.fromBlocks 0 0 (repMatrix m x) 0 * Matrix.fromBlocks 0 0 (repMatrix m y) 0 =
      Matrix.fromBlocks 0 0 (repMatrix m y) 0 * Matrix.fromBlocks 0 0 (repMatrix m x) 0
    simp [Matrix.fromBlocks_multiply]

omit [LieModule ℂ L V] in
include hW hB hc in
/-- **A coupling to the derivatives of the ghosts alone.** Let there be a topological direction
along the defect. If a bracket acts on `M` with `⁅⁅x, y⁆, v⁆ ≠ 0`, the coupling `A = ρ_M(∂_z c)`,
without a term in `c`, does not define a theory with a defect. -/
theorem gaugeDefect_derivative_not (ht : 1 ≤ t) (z : Fin (h+r))
    (ho : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) {x y : L} {v : M}
    (hv : (⁅⁅x, y⁆, v⁆ : M) ≠ 0) :
    ¬Consistent (bulk h t r s α β) (cotangent h t o) (density b e W)
      (matrixDensity (bulk h t r s α β) o (fun i j => ∑ a, repMatrix m (b a) i j •
        (derivatives _ (h+r)).D z (ghost a)) 0) := by
  have h1 := gaugeDefect_derivative_iff b e hW hB hc (ρ := 0) (o := o) (fun _ _ _ h => absurd rfl h)
    ht z (ρ' := repMatrix m) fun x i j h => ho x i j (by rwa [repMatrix_apply] at h)
  simp only [LinearMap.zero_apply, Matrix.zero_apply, zero_smul, zero_add] at h1
  rw [h1]
  rintro ⟨-, h2, -⟩
  exact repMatrix_ne m hv (by rw [h2]; simp)

include hW hB hc in
/-- **Matter in the dual representation.** Let the defect have even dimension and a topological
direction. Let the fields `Y_i` be even, in the dual of the representation `V` of the bulk matter,
with the potential `∑ q^i_j Y_i X^j`. This is a theory with a defect if and only if the matrix `q`
commutes with the action of `L` on `V`, for example if it is the unit matrix. -/
theorem gaugeDefect_dual_iff (ht : 1 ≤ t) (he : Even (h+t)) (q : Matrix β β ℂ) :
    Consistent (bulk h t r s α β) (cotangent h t fun _ : β => false) (density b e W)
      (matterDensity b (dualMatrix e)
        (potential _ (∑ i, ∑ j, q i j • (X (.inr i) * X (.inl j))))) ↔
      ∀ x : L, q * repMatrix e x = repMatrix e x * q := by
  let w : MvPolynomial (β ⊕ β) ℂ := ∑ i, ∑ j, q i j • (X (.inr i) * X (.inl j))
  have h0 := gaugeDefect_potential_iff b e hW hB hc (ρ := dualMatrix e) (Nat.add_pos_right h ht) he
    (.inl ht) w 0
  rw [levels_zero, add_zero, and_iff_left (b := ∀ z x y u, _) fun _ _ _ _ => by simp] at h0
  refine h0.trans ((and_iff_right fun x y => ?_).trans (forall_congr' fun x => ?_))
  · change -(repMatrix e ⁅x, y⁆).transpose = -(repMatrix e x).transpose *
      -(repMatrix e y).transpose - -(repMatrix e y).transpose * -(repMatrix e x).transpose
    rw [repMatrix_lie, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub,
      neg_mul_neg, neg_mul_neg]
  · have h1 : linearDeriv (sumMatrix e (dualMatrix e) x) w = ∑ i, ∑ j,
        (q * repMatrix e x - repMatrix e x * q) i j • (X (.inr i) * X (.inl j)) := by
      have h2 (k : β) : pderiv (.inl k) w = ∑ i, q i k • X (.inr i) := by
        simp [w, pderiv_X, Pi.single_apply]
      have h3 (k : β) : pderiv (.inr k) w = ∑ j, q k j • X (.inl j) := by
        simp [w, pderiv_X, Pi.single_apply]
      have h4 (i j : β) : dualMatrix e x i j = -repMatrix e x j i := rfl
      simp only [linearDeriv, derivAlong, Fintype.sum_sum_type, h2, h3, sumMatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
        zero_add, h4, neg_smul, Finset.sum_neg_distrib, neg_mul, Finset.sum_mul_sum,
        smul_mul_smul_comm, Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_smul,
        Finset.sum_sub_distrib]
      rw [← sub_eq_add_neg]
      refine congrArg₂ (fun a c : MvPolynomial (β ⊕ β) ℂ => a - c) ?_ ?_
      · rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          rw [mul_comm (q i k), mul_comm (X (Sum.inr i))]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h1]
    refine ⟨fun h2 => sub_eq_zero.mp (Matrix.ext fun i j => ?_), fun h2 => ?_⟩
    · have h3 := congrArg (eval (Sum.elim (Pi.single j 1) (Pi.single i 1))) h2
      simpa [Pi.single_apply, smul_eval] using h3
    · rw [h2, sub_self]
      simp

end Examples

end GaugeTheories

section Superpotentials

variable {h t r s : ℕ} {β δ : Type} [Fintype β] [Fintype δ] {o : δ → Bool}

section Any

variable {q : β → Bool} {W : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) q) (hp : Homogeneous _ (h+r+(t+s)) W)

include hW hp in
/-- **Defects in theories with a superpotential.** The bulk has fields `X^i` of any parities, with
their momenta, and any operator `W` in the jets of the fields `X` as its density. Let there be a
topological direction along the defect. Let `A` be a matrix of operators in the jets of the fields
`X`. The density `± ∑ b_i A^i_j Y^j` defines a theory with a defect if and only if
`∑_j ± A^i_j A^j_k = 0`, with the signs of a graded matrix. The condition does not depend on `W`. -/
theorem superpotentialDefect_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    {A : Matrix δ δ (Alg (cotangentOdd (h+r) (t+s) q) (h+r))}
    (hA : ∀ i j, A i j ∈ baseJets (h+r) (t+s) q)
    (hA' : ∀ i j, Homogeneous _ ((o i).toNat + (o j).toNat + 1) (A i j)) :
    Consistent (cotangent (h+r) (t+s) q) (cotangent h t o) W
      (matrixDensity (cotangent (h+r) (t+s) q) o A 0) ↔
      ∀ i k, ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (A i j * A j k) = 0 := by
  let D : MatrixData (cotangent (h+r) (t+s) q) o (Set.range Sum.inl) :=
    ⟨A, 0, hA, zero_mem _, hA', Homogeneous.zero⟩
  have hm : TreeCoupled (cotangent (h+r) (t+s) q) W (Set.range Sum.inl) := by
    rw [← potentialData_density hW hp]
    exact treeCoupled_density _ subset_rfl
  have hB := superpotential (Defect.dim_pos hc) hW hp
  have h3 {W' : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hW' : W' = (potentialData hW hp).density)
      (hF : Homogeneous (cotangent (h+r) (t+s) q).odd (h+r+(t+s)) W')
      {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
      (cotangent (h+r) (t+s) q).evolution (fieldVariation (cotangent (h+r) (t+s) q) W')
        (fieldVariation_parity (cotangent (h+r) (t+s) q) hc hF) x = 0 := by
    subst hW'
    exact (evolution_density _ hc hF hx).trans (potentialData_charge hW hp x)
  refine (D.consistent_iff hc hB (Nat.add_pos_right h ht) hm (.inl ht)).trans
    ((and_iff_left ?_).trans (forall_congr' fun i => forall_congr' fun k => ?_))
  · exact (congrArg _ (map_zero _)).trans (map_zero _)
  · rw [h3 (potentialData_density hW hp).symm hB.homogeneous (hA i k), eq_comm]

end Any

section Even

variable {W : Alg (cotangentOdd (h+r) (t+s) fun _ : β => false) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) fun _ : β => false) (hp : Homogeneous _ (h+r+(t+s)) W)

include hW hp in
/-- **Complexes on defects in theories of chiral multiplets.** Let the fields `X^i` of the bulk be
even, with any superpotential `W`, and let there be a topological direction along the defect. Let
`N(X)` be a matrix of polynomials which maps fields of one parity to fields of the other. The
density `± ∑ b_i N(X)^i_j Y^j` defines a theory with a defect if and only if `N² = 0`. -/
theorem superpotentialDefect_complex_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    {N : Matrix δ δ (MvPolynomial β ℂ)} (hN : ∀ i j, N i j ≠ 0 → o i ≠ o j) :
    Consistent (cotangent (h+r) (t+s) fun _ : β => false) (cotangent h t o) W
      (matrixDensity _ o (N.map (evenPolynomial (h+r) (t+s))) 0) ↔ N * N = 0 := by
  let n : MvPolynomial β ℂ →ₐ[ℂ] Alg (cotangentOdd (h+r) (t+s) fun _ : β => false) (h+r) :=
    evenPolynomial (h+r) (t+s)
  have h1 (w : MvPolynomial β ℂ) : n w ∈ baseJets (h+r) (t+s) fun _ : β => false := by
    refine Algebra.adjoin_mono ?_ (centralEval_mem _ even_commute w)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, 0, rfl⟩
  have h2 (w : MvPolynomial β ℂ) (h0 : n w = 0) : w = 0 := by
    have h3 := toPolynomial_central (H := h+r)
      (odd := cotangentOdd (h+r) (t+s) fun _ : β => false) (x := fun i => (.inl i, 0))
      (fun _ => rfl) (fun i j h => Sum.inl.inj (Prod.ext_iff.mp h).1) w
    exact h3.symm.trans ((congrArg _ h0).trans (map_zero _))
  have h3 (w : MvPolynomial β ℂ) : Homogeneous (cotangentOdd (h+r) (t+s) fun _ : β => false) 0
      (n w) :=
    (fixed_centralEval _ even_commute (reflectFields _ (h+r)) (fun i => (reflect_jet _ _ _).trans
      (one_smul ℂ _)) w).trans (one_smul ℂ _).symm
  have h4 (i j : δ) (h0 : N i j ≠ 0) : (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) = -1 := by
    have h5 := hN i j h0
    cases h6 : o i <;> cases h7 : o j <;> simp_all
  have h5 (i j : δ) : Homogeneous (cotangentOdd (h+r) (t+s) fun _ : β => false)
      ((o i).toNat + (o j).toNat + 1) (n (N i j)) := by
    by_cases h0 : N i j = 0
    · rw [h0, map_zero]
      exact Homogeneous.zero
    · exact (h3 _).congr (by rw [pow_succ, h4 i j h0]; norm_num)
  have h6 (i k : δ) : ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (n (N i j) * n (N j k)) =
      -n ((N * N) i k) := by
    rw [Matrix.mul_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : N i j = 0
    · simp [h0]
    · rw [h4 i j h0, neg_one_smul, map_mul]
  refine (superpotentialDefect_iff hW hp hc ht (A := N.map n) (fun i j => h1 _) h5).trans
    ⟨fun h0 => Matrix.ext fun i k => h2 _ ?_, fun h0 i k => (h6 i k).trans ?_⟩
  · exact neg_eq_zero.mp ((h6 i k).symm.trans (h0 i k))
  · rw [h0, Matrix.zero_apply, map_zero, neg_zero]

include hW hp in
/-- **Matrix factorizations.** Let the defect have a topological direction, one even field `Y^0` and
one odd field `Y^1`, and let `f` and `g` be polynomials in the fields `X` of the bulk. The density
`± (b_0 f(X) Y^1 + b_1 g(X) Y^0)` defines a theory with a defect if and only if `f = 0` or `g = 0`.
This holds for every superpotential `W`. So if `W = f g ≠ 0`, this density, with nothing added to
it, does not define a theory with a defect. -/
theorem superpotentialDefect_factorization_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    (f g : MvPolynomial β ℂ) :
    Consistent (cotangent (h+r) (t+s) fun _ : β => false) (cotangent h t ![false, true]) W
      (matrixDensity _ ![false, true] (!![0, f; g, 0].map (evenPolynomial (h+r) (t+s))) 0) ↔
      f = 0 ∨ g = 0 := by
  rw [superpotentialDefect_complex_iff hW hp hc ht]
  · constructor
    · intro h0
      have h1 := congrFun (congrFun h0 0) 0
      simpa [Matrix.mul_apply] using h1
    · intro h0
      have h1 : f * g = 0 := mul_eq_zero.mpr h0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h1, mul_comm g]
  · intro i j h0
    fin_cases i <;> fin_cases j <;> simp_all

end Even

end Superpotentials

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {α β n : Type} [Fintype α] [Fintype β] [Fintype n] {V : Type*} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (Matrix n n ℂ) V] [LieModule ℂ (Matrix n n ℂ) V]
  (b : Module.Basis α ℂ (Matrix n n ℂ)) (e : Module.Basis β ℂ V) {r s : ℕ}

/-- **Fields in the fundamental representation of `gl_n` on a line.** Let `n ≥ 2` and let `n` even
fields `Y^i` with their momenta on a line be coupled to BF theory with the gauge algebra `gl_n` and
any matter in the bulk by `± z ∑ b_i c^i_j Y^j`. This is a theory with a defect if and only if
`z = 0` or `z = 1`. -/
theorem gaugeDefect_gl_iff [Nontrivial n] (hc : 0 < r+s) (z : ℂ) :
    Consistent (bulk 0 1 r s α β) (cotangent 0 1 fun _ : n => false) (density b e 0)
      (matterDensity b (z • LinearMap.id) 0) ↔ z = 0 ∨ z = 1 := by
  rw [gaugeDefect_iff b e (zero_mem _) (gauge_matter b e (Nat.le_add_right 1 s)) hc
    (fun _ _ _ _ => rfl) one_pos (.inl le_rfl)]
  constructor
  · intro h0
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have h1 := congrFun (congrFun (h0 (Matrix.single i j 1) (Matrix.single j j 1)) i) j
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Ring.lie_def, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.single_mul_single_same, smul_mul_smul_comm,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_apply_same, mul_one,
      Matrix.zero_apply, sub_zero, smul_eq_mul, smul_zero] at h1
    have h2 : z * (1 - z) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).imp_right fun h3 => (sub_eq_zero.mp h3).symm
  · rintro (rfl | rfl) x y <;> simp [Ring.lie_def]

/-- **Characters of `gl_n` on a Wilson line.** The line of `gaugeDefect_gl_iff` with `z = 1` and the
additional term `Tr(q c)`, for a matrix `q`, is a theory with a defect if and only if `q` is a
multiple of the unit matrix. -/
theorem gaugeDefect_gl_trace_iff (hc : 0 < r+s) (q : Matrix n n ℂ) :
    Consistent (bulk 0 1 r s α β) (cotangent 0 1 fun _ : n => false) (density b e 0)
      (matterDensity b LinearMap.id
        (character b ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ q)))) ↔
      ∃ k : ℂ, Matrix.scalar n k = q := by
  refine (gaugeDefect_character_iff b e (zero_mem _) (gauge_matter b e (Nat.le_add_right 1 s)) hc
    (fun _ _ _ _ => rfl) odd_one (.inl le_rfl) _).trans ((and_iff_right fun x y => rfl).trans ?_)
  have h1 (x y : Matrix n n ℂ) : (Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ q) ⁅x, y⁆ =
      ((q * x - x * q) * y).trace := by
    change (q * (x * y - y * x)).trace = _
    rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_comm (q * y) x, ← mul_assoc]
  simp only [h1]
  constructor
  · intro h0
    refine Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => ?_
    have h2 : q * Matrix.single i j 1 - Matrix.single i j 1 * q = 0 :=
      Matrix.ext_iff_trace_mul_right.mpr fun y => by rw [h0, zero_mul, Matrix.trace_zero]
    exact (sub_eq_zero.mp h2).symm
  · rintro ⟨k, rfl⟩ x y
    rw [(Matrix.scalar_commute k (fun c => mul_comm k c) x).eq, sub_self, zero_mul,
      Matrix.trace_zero]

end GeneralLinear

end HTProof.Pairing.Examples
end
