module

public import HTProof.Examples.GhostOperators

/-!
# The fields of a theory of Chern–Simons type as ghosts, and local operators

Layer D, for the examples of statements D8 and D9 of `SPEC.md`. The bulk is a theory of Chern–Simons
type of `ChernSimons.lean`, with odd fields `c^a` for a basis of a Lie algebra `L` and the density
`F = (1/6) B([c, c], c)`. As in gauge theory the fields have the variations `𝒬 c = ½ [c, c]`, so
they are ghosts (`chernSimons_ghosts`), and `𝒬` does not depend on the form `B`
(`evolution_ghosts`).

Let at least two topological directions be normal to a defect without fields of its own. An even
operator `O` at a point defines a theory if and only if `𝒬 O = 0` (`chernSimons_point`, and
`chernSimons_operator` for any defect). For `½ ω(c, c)`, `λ(c)` and the cubic density of an
invariant form the results are those of `GhostOperators.lean` (`chernSimons_twoForm`,
`chernSimons_character`, `chernSimons_threeForm`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open scoped Classical

namespace LocalOperator

section ChernSimons

variable {α : Type} [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {B : LinearMap.BilinForm ℂ L} {h t r s : ℕ}

/-- The odd derivation of the operators in odd fields `c^a` which commutes with the holomorphic
derivatives and has the values `𝒬 c^a = ½ [c, c]^a`. -/
def ghostCharge (H : ℕ) (b : Module.Basis α ℂ L) :
    Alg (fun _ : α => true) H →ₗ[ℂ] Alg (fun _ : α => true) H :=
  derivation _ 1 (fun a p => iterD _ p ((2 : ℂ)⁻¹ •
    GaugeTheory.bracket b b (ChernSimons.ghost H) (ChernSimons.ghost H) a)) fun _ p =>
      ((bilin_homogeneous (k := 1) (l := 1) _ (fun q => homogeneous_jet _ q 0) fun q =>
        homogeneous_jet _ q 0).smul _).iterD p

variable (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
  (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L)

include hsymm hi

/-- The fields `c^a` of a theory of Chern–Simons type are ghosts. -/
theorem chernSimons_ghosts :
    Ghosts (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b) b id where
  injective := Function.injective_id
  odd _ := rfl
  variation a := by
    have h1 (u : L) : ∑ j, (ChernSimons.free ho hB b).pair j a * B u (b j) = b.repr u a := by
      have h2 : ∑ j, (ChernSimons.free ho hB b).pair j a • LinearMap.flip B (b j) = b.coord a :=
        b.ext fun p => by
          have h3 := ChernSimons.free_inverse ho hB b a p
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
            Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          rw [← h3]
          exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (hsymm.eq _ _)
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
        Module.Basis.coord_apply] using LinearMap.congr_fun h2 u
    change ∑ j, (ChernSimons.free ho hB b).pair j a •
      Operator.euler (fun _ => true) j (ChernSimons.density (h+r) B b) = _
    simp only [ChernSimons.euler_density hsymm hi, smul_comm _ (2 : ℂ)⁻¹, ← Finset.smul_sum]
    refine congrArg _ ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_smul, h1]
    rfl

/-- The charge of a theory of Chern–Simons type does not depend on the form `B`. -/
theorem evolution_ghosts (hc : 0 < r+s)
    (hF : Homogeneous (ChernSimons.free ho hB b).odd (h+r+(t+s)) (ChernSimons.density (h+r) B b)) :
    (ChernSimons.free ho hB b).evolution
      ((ChernSimons.free ho hB b).fieldVariation (ChernSimons.density (h+r) B b))
      (PairingData.fieldVariation_parity _ (dim_pos hc) hF) = ghostCharge (h+r) b := by
  have h1 (V V' : α → (Fin (h+r) → ℕ) → Alg (fun _ : α => true) (h+r)) (hV hV') (h0 : V = V') :
      derivation (fun _ : α => true) 1 V hV = derivation _ 1 V' hV' := by
    subst h0
    rfl
  exact h1 _ _ _ _ (funext fun a => congrArg (fun x p => iterD (fun _ : α => true) p x)
    ((chernSimons_ghosts ho hB hsymm hi b).variation a))

variable (hs : 2 ≤ s)

include hs

/-- **Densities on a defect in a theory of Chern–Simons type.** Let there be at least two
topological directions normal to the defect. A density `O` in the jets of the fields `c^a` on the
defect `ℂ^h × ℝ^t`, without fields of its own, defines a theory if and only if `𝒬 O` is a total
derivative along the defect, up to a constant. Here `𝒬 c = ½ [c, c]`. -/
theorem chernSimons_operator {O : Alg (fun _ : α => true) (h+r)}
    (hO : Homogeneous (fun _ : α => true) (h+t) O) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ O) ↔
      (labels (ChernSimons.free ho hB b).odd h t r).localClass
        (restrictOp (ChernSimons.free ho hB b) (ghostCharge (h+r) b O)) = 0 := by
  have hc : 0 < r+s := by omega
  have h1 := chernSimons (by omega) ho hB hsymm hi b
  rw [consistent_iff hc h1.compatible h1.homogeneous (restrictOp_homogeneous _ hO) (.inl hs),
    and_iff_right h1, bulkCharge_restrict, evolution_ghosts ho hB hsymm hi b hc h1.homogeneous]

/-- **Local operators in a theory of Chern–Simons type.** Let there be at least two topological
directions normal to the defect. An even operator `O` in the jets of the fields `c^a` at a point, or
such a density on a defect `ℝ^t` with `t` even, defines a theory if and only if `𝒬 O = 0`, where
`𝒬 c = ½ [c, c]`. (With fields `c^a` without derivatives `O` is an interaction on the point, but not
a local operator of the gauge theory.) -/
theorem chernSimons_point {t : ℕ} (ht : Even t) (ho : Odd (0+r+(t+s)))
    {O : Alg (fun _ : α => true) (0+r)} (hO : Homogeneous (fun _ : α => true) 0 O) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (0+r) B b)
        (restrictOp _ O) ↔ ghostCharge (0+r) b O = 0 := by
  have hc : 0 < r+s := by omega
  have h1 := chernSimons (by omega) ho hB hsymm hi b
  rw [consistent_point ht hc h1.compatible h1.homogeneous
    (hO.congr (by rw [pow_zero, zero_add, ht.neg_one_pow])) (.inl hs), and_iff_right h1,
    evolution_ghosts ho hB hsymm hi b hc h1.homogeneous]

/-- **Two-forms of the ghosts in a theory of Chern–Simons type**, as in `gauge_twoForm` of
`LocalOperator.lean`. Let there be at least two topological directions normal to the defect. On a
defect of even dimension, for example at a point, `½ ∑ ω(b_p, b_q) c^p c^q` defines a theory if and
only if the antisymmetric form `ω` is a cocycle of `L`. -/
theorem chernSimons_twoForm (hp : Even (h+t)) {ω : LinearMap.BilinForm ℂ L}
    (hω : ∀ x y, ω x y = -ω y x) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ ((2 : ℂ)⁻¹ • ∑ p, ∑ q, ω (b p) (b q) •
          (ChernSimons.ghost (h+r) p * ChernSimons.ghost (h+r) q))) ↔
      ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 :=
  (chernSimons_ghosts ho hB hsymm hi b).twoForm_iff (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp hω (.inl hs)

/-- **Characters in a theory of Chern–Simons type**, as in `gauge_character` of
`LocalOperator.lean`. Let there be at least two topological directions normal to the defect. On a
defect of odd dimension, for example a line, `λ(c)` defines a theory if and only if `λ` vanishes on
`[L, L]`. -/
theorem chernSimons_character (hp : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ (∑ a, l (b a) • ChernSimons.ghost (h+r) a)) ↔ ∀ x y : L, l ⁅x, y⁆ = 0 :=
  (chernSimons_ghosts ho hB hsymm hi b).linear_iff (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp l (.inl hs)

/-- **The cubic form in a theory of Chern–Simons type**, as in `gauge_threeForm` of
`LocalOperator.lean`. Let there be at least two topological directions normal to the defect. On a
defect of odd dimension `B'(c, [c, c])` defines a theory for every invariant form `B'` on `L`. -/
theorem chernSimons_threeForm (hp : Odd (h+t)) {B' : LinearMap.BilinForm ℂ L}
    (hi' : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
      (restrictOp _ (form b B' (ChernSimons.ghost (h+r))
        (GaugeTheory.bracket b b (ChernSimons.ghost (h+r)) (ChernSimons.ghost (h+r))))) :=
  (chernSimons_ghosts ho hB hsymm hi b).threeForm (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp hi' (.inl hs)

end ChernSimons

end LocalOperator

end HTProof.Pairing.Examples
end
