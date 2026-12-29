module

public import HTProof.Examples.GaugeOperators
public import HTProof.Examples.MatrixDefect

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
up to a constant, where `𝒬 Y^i = ∑ A^i_j Y^j` (`GaugeDefect.maurerCartan_iff`). This is a case of
the criterion in `MatrixDefect.lean`, where the sources of the equation are. The solutions here are
the following.

* `A = ρ(c)` with arbitrary matrices `ρ(b_a)` which preserve the parity: a theory if and only if `ρ`
  is a representation of `L` (`gaugeDefect_iff`; for a line see Costello–Paquette, arXiv:2001.02177,
  section 6.2.1, and Paquette–Williams, arXiv:2110.10257, section 3.2). So every finite-dimensional
  representation, with even and odd fields, gives matter on the defect (`gaugeDefect_matter`). The
  strength of the coupling is fixed (`gaugeDefect_scaled_iff`).
* `A = ρ(c) + N(X)` with a matrix `N` of polynomials which exchanges the parities: if and only if
  `ρ` is a representation, `N` is equivariant and `N² = 0` (`gaugeDefect_complex_iff`). So `N` is
  the differential of a complex of trivial equivariant bundles on `V`, graded by the parity. Without
  a gauge algebra and with any superpotential in the bulk the condition is `N² = 0`
  (`superpotentialDefect_complex_iff` in `SuperpotentialDefect.lean`).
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
`gaugeDefect_gl_iff`, `gaugeDefect_gl_trace_iff`, `gaugeDefect_dual_iff` and
`gaugeDefect_derivative_not`.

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
defect. Equivalences between different densities, and products of defects. Couplings `b_i c^a
V_a^i(Y)` which are not linear in `Y` are in `ActionDefect.lean` (`gaugeDefect_action_iff`). Matter
on defects without topological directions, for which graphs with a loop can contribute, is in
`ChiralDefect.lean`. Defects without fields of their own are in `LocalOperator.lean`.

**The proofs.** The Maurer–Cartan equation is solved in `GaugeOperators.lean`, by comparing the
coefficients of the products of ghosts (`GaugeDefect.linearMatrix_iff` in `LinearActions.lean`), for
jets with the Leibniz rule for Taylor coefficients (`Operator.taylor_mul`). Total derivatives of the
form `c c ∂c` are recognized by their variational derivatives (`Coefficients.class_cubic`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial GaugeTheory Coefficients
open Defect.Intrinsic hiding polynomial
open scoped Classical

namespace GaugeDefect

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
    (bulk h t r s α β).evolution ((bulk h t r s α β).fieldVariation (density b e W))
      ((bulk h t r s α β).fieldVariation_parity (Defect.dim_pos hc) hB.homogeneous) x =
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
