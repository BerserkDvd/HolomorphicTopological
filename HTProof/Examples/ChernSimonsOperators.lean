module

public import HTProof.Examples.ChernSimonsGhosts
public import HTProof.Examples.DefectTransfer
public import HTProof.Examples.GaugeDefect

/-!
# Operators on a defect in a theory of Chern–Simons type

Layer D, for the examples of statement D9 of `SPEC.md`. The bulk is a theory of Chern–Simons type as
in `ChernSimons.lean`, with odd fields `c^a` for a basis `b_a` of a Lie algebra `L` and the density
`(1/6) B([c, c], c)`. The defect has fields `Y^j` and their momenta.

* **Comparison with BF theory.** The vector field on the `c^a` is `𝒬 c = ½ [c, c]`, as for the
  ghosts of a gauge theory of BF type with the same Lie algebra. So by `DefectTransfer.lean` the
  same densities on the defect define theories (`ChernSimonsDefect.consistent_gauge`).
* **The operators on the defect** (`ChernSimonsDefect.Ops`): the restriction of `c^a`, the fields
  `Y^j` and their momenta, polynomials in the even fields (`potential`), the linear forms `λ(c)`
  (`character`), the terms `B'(c, [c, c])` (`cubic`) and `½ ∑_z K_z(c, ∂_z c)` (`levels`), and the
  matter density `(-1)^(r+s) ∑ ρ(b_a)^i_j b_i c^a Y^j + U` (`matterDensity`).
* **The total charge** for this density (`ChernSimonsDefect.charge`): `𝒬 c = ½ [c, c]`,
  `𝒬 Y = ρ(c) Y` and `𝒬 b = 0`. For an invariant form `B'` the operator `B'(c, [c, c])` is closed
  (`charge_cubic`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial Defect.Intrinsic Coefficients
open scoped Classical

namespace ChernSimonsDefect

section Gauge

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  {B : LinearMap.BilinForm ℂ L} {h t r s : ℕ} (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate)
  (hsymm : B.IsSymm) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- The field `c^a` as a field of a gauge theory of BF type. -/
abbrev ghostLabel (β : Type) (a : α) : (α ⊕ β) ⊕ (α ⊕ β) := .inl (.inl a)

omit [Fintype α] [Fintype β] in
theorem ghostLabel_injective : Function.Injective (ghostLabel (α := α) β) :=
  fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

variable (β) in
/-- The operators in the jets of the fields `c^a` as operators of a gauge theory of BF type. -/
abbrev toGauge (H T : ℕ) : Alg (fun _ : α => true) H →ₐ[ℂ]
    Alg (cotangentOdd H T (GaugeTheory.parity α β)) H :=
  mapLetters (odd' := cotangentOdd H T (GaugeTheory.parity α β)) (f := ghostLabel β) fun _ => rfl

variable (β) in
/-- The operators on a defect in a theory of Chern–Simons type as operators on a defect in a gauge
theory of BF type. -/
abbrev toGaugeDefect (o : κ → Bool) : Alg (line (ChernSimons.free ho hB b) o).odd h →ₐ[ℂ]
    Alg (line (GaugeDefect.bulk h t r s α β) o).odd h :=
  transfer (G := ChernSimons.free ho hB b) (G' := GaugeDefect.bulk h t r s α β)
    (f := ghostLabel β) (fun _ => rfl) o

omit [Fintype α] [Fintype β] in
theorem toGauge_ghost (H T : ℕ) (a : α) :
    toGauge β H T (ChernSimons.ghost H a) = GaugeTheory.ghost a := mapLetters_jet _ _ _

include hsymm hi

/-- The variations of the fields `c^a` in the two theories are the same, `½ [c, c]`. -/
theorem variation_gauge {W : Alg (cotangentOdd (h+r) (t+s) (GaugeTheory.parity α β)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (GaugeTheory.parity α β)) (hp : Homogeneous _ (h+r+(t+s)) W)
    (a : α) : (GaugeDefect.bulk h t r s α β).fieldVariation (GaugeTheory.density b e W)
      (ghostLabel β a) = toGauge β (h+r) (t+s) ((ChernSimons.free ho hB b).fieldVariation
        (ChernSimons.density (h+r) B b) a) := by
  rw [← GaugeTheory.density_data b e hW hp]
  refine (fieldVariation_density _ _).trans ?_
  have h1 := (LocalOperator.chernSimons_ghosts ho hB hsymm hi b).variation a
  refine Eq.trans ?_ (congrArg (toGauge β (h+r) (t+s)) h1).symm
  have h2 (p : α) : toGauge β (h+r) (t+s) (LocalOperator.letters (ChernSimons.free ho hB b) id p) =
      GaugeTheory.ghost p := toGauge_ghost _ _ p
  simp only [GaugeTheory.bracket, GaugeTheory.bilin, map_smul, map_sum, map_mul, h2]
  rfl

/-- **Theories of Chern–Simons type and of BF type have the same defects.** Let at least two
topological directions be normal to the defect. Let there be a topological direction along it, or
let the `R^α` in `E = (-1)^(r+s) ∑ b_α R^α + U` lower a height (`DefectData.Lowering`). Consider in
the same dimensions a gauge theory of BF type with the same Lie algebra `L`, any matter and any
density `W` for which it is a theory. Let a density on the defect contain the fields `c^a` of the
bulk, the fields of the defect and their momenta, and let it be linear in the momenta. It defines a
theory together with the density `(1/6) B([c, c], c)` in the bulk if and only if it does so together
with `½ b[c, c] + b[c, X] + W`. -/
theorem consistent_gauge (hs : 2 ≤ s) (hd : 0 < h+t)
    {W : Alg (cotangentOdd (h+r) (t+s) (GaugeTheory.parity α β)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (GaugeTheory.parity α β))
    (hG : (GaugeDefect.bulk h t r s α β).Consistent (GaugeTheory.density b e W)) {o : κ → Bool}
    (D : DefectData (ChernSimons.free ho hB b) o Set.univ) (ht : 1 ≤ t ∨ D.Lowering) :
    Consistent (ChernSimons.free ho hB b) (cotangent h t o) (ChernSimons.density (h+r) B b)
      D.density ↔ Consistent (GaugeDefect.bulk h t r s α β) (cotangent h t o)
        (GaugeTheory.density b e W) (toGaugeDefect β ho hB b o D.density) := by
  have hp := GaugeTheory.extra_parity b e hG
  refine consistent_transfer (B' := Set.range Sum.inl) _ ghostLabel_injective
    (fun a _ => ⟨.inl a, rfl⟩) D (by omega) (variation_gauge ho hB hsymm hi b e hW hp)
    (chernSimons (by omega) ho hB hsymm hi b) hG hd (.inl hs) ?_ ht
  rw [← GaugeTheory.density_data b e hW hp]
  exact treeCoupled_density _ subset_rfl

omit [Fintype α] hsymm hi in
variable (L) in
/-- The basis of the zero representation, for a gauge theory without matter. -/
abbrev noMatter : Module.Basis Empty ℂ (⊥ : LieSubmodule ℂ L L) := Module.Basis.empty _

/-- The same for the density `± ∑ b_i A^i_j Y^j + U` with a matrix `A` of operators in the jets of
the fields `c^a`, and for BF theory without matter. -/
theorem consistent_matrix (hs : 2 ≤ s) (hd : 0 < h+t) {o : κ → Bool}
    (D : GaugeDefect.MatrixData (ChernSimons.free ho hB b) o Set.univ)
    (ht : 1 ≤ t ∨ D.Triangular) :
    Consistent (ChernSimons.free ho hB b) (cotangent h t o) (ChernSimons.density (h+r) B b)
      (GaugeDefect.matrixDensity (ChernSimons.free ho hB b) o D.A D.U) ↔
      Consistent (GaugeDefect.bulk h t r s α Empty) (cotangent h t o)
        (GaugeTheory.density b (noMatter L) 0)
        (GaugeDefect.matrixDensity (GaugeDefect.bulk h t r s α Empty) o
          (D.A.map (toGauge Empty (h+r) (t+s))) (toGaugeDefect Empty ho hB b o D.U)) :=
  (consistent_gauge ho hB hsymm hi b (noMatter L) hs hd (zero_mem _)
    (gauge_matter b (noMatter L) (by omega)) D.data (ht.imp_right D.lowering)).trans
      (iff_of_eq (congrArg _ (transfer_matrixDensity _ o D.A D.U)))

end Gauge

section Densities

variable {α δ : Type} {h t r : ℕ} {o : δ → Bool}

/-- The operators on the defect: the polynomials in the jets of the restrictions of the fields `c^a`
with their normal derivatives, of the fields `Y^j` with the parities `o j` and of their momenta. -/
abbrev Ops (α : Type) (h t r : ℕ) (o : δ → Bool) : Type :=
  Alg (Defect.Intrinsic.theory (fun _ : α => true) (cotangent h t o) r).odd h

/-- The restriction of the field `c^a` to the defect. -/
def defectGhost (a : α) : Ops α h t r o := jet _ (.inl (a, 0)) 0

/-- The field `Y^j` of the defect. -/
def defectField (j : δ) : Ops α h t r o := jet _ (.inr (.inl j)) 0

/-- The momentum `b_j` of the field `Y^j`. -/
def defectMomentum (j : δ) : Ops α h t r o := jet _ (.inr (.inr j)) 0

/-- The even fields of the defect. The odd ones are replaced by zero. -/
def evenField (o : δ → Bool) (j : δ) : Ops α h t r o := bif o j then 0 else defectField j

theorem evenField_commute (i j : δ) : evenField (α := α) (h := h) (t := t) (r := r) o i *
    evenField o j = evenField o j * evenField o i := by
  unfold evenField
  cases h1 : o i <;> cases h2 : o j <;>
    simp only [Bool.cond_true, Bool.cond_false, mul_zero, zero_mul]
  refine (commute _ _ _ _ _).trans ?_
  rw [exchange, ite_eq_right fun h3 => absurd (h1.symm.trans h3.1) (by decide), one_smul]
  rfl

/-- A polynomial `w(Y)` in the even fields of the defect. -/
def potential (o : δ → Bool) : MvPolynomial δ ℂ →ₐ[ℂ] Ops α h t r o :=
  centralEval (evenField o) evenField_commute

variable [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis α ℂ L)

/-- **The density `(-1)^(r+s) ∑ ρ(b_a)^i_j b_i c^a Y^j + U` on the defect.** -/
def matterDensity [Fintype δ] (s : ℕ) (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) (U : Ops α h t r o) :
    Ops α h t r o :=
  (-1 : ℂ) ^ (r+s) • ∑ i, defectMomentum i *
    ∑ a, ∑ j, ρ (b a) i j • (defectGhost a * defectField j) + U

/-- The linear form `λ(c) = ∑ λ(b_a) c^a` on the defect. -/
def character (l : L →ₗ[ℂ] ℂ) : Ops α h t r o := ∑ a, l (b a) • defectGhost a

/-- The density `B'(c, [c, c])` on the defect, for a bilinear form `B'` on `L`. -/
def cubic (B' : LinearMap.BilinForm ℂ L) : Ops α h t r o :=
  GaugeTheory.form b B' defectGhost (GaugeTheory.bracket b b defectGhost defectGhost)

theorem cubic_parity (B' : LinearMap.BilinForm ℂ L) (hd : Odd (h+t)) :
    Homogeneous _ (h+t) (cubic (h := h) (t := t) (r := r) (o := o) b B') := by
  have h1 (a : α) : Homogeneous _ 1 (defectGhost (h := h) (t := t) (r := r) (o := o) a) :=
    homogeneous_jet _ (Sum.inl (a, 0)) 0
  refine (GaugeTheory.bilin_homogeneous (k := 1) (l := 2) _ h1 fun a =>
    GaugeTheory.bilin_homogeneous (k := 1) (l := 1) _ h1 h1).congr ?_
  rw [hd.neg_one_pow]
  norm_num

/-- The Chern–Simons terms `½ ∑_z K_z(c, ∂_z c)` for the holomorphic directions `z` along the
defect. -/
def levels (K : Fin h → LinearMap.BilinForm ℂ L) : Ops α h t r o := ∑ z, (2 : ℂ)⁻¹ • ∑ p, ∑ q,
  K z (b p) (b q) • (defectGhost p * (derivatives _ h).D z (defectGhost q))

/-- The density `B'(c, [c, c])` in the bulk. -/
def bulkCubic (H : ℕ) (B' : LinearMap.BilinForm ℂ L) : Alg (fun _ : α => true) H :=
  GaugeTheory.form b B' (ChernSimons.ghost H)
    (GaugeTheory.bracket b b (ChernSimons.ghost H) (ChernSimons.ghost H))

/-- The matrix `ρ(c) = ∑ ρ(b_a) c^a` of operators of the bulk. -/
def ghostMatrix (H : ℕ) (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) : Matrix δ δ (Alg (fun _ : α => true) H) :=
  fun i j => ∑ a, ρ (b a) i j • ChernSimons.ghost H a

/-- The matrix `∑_(n ≤ m) σ_n(∂^n c) / n!` of operators of the bulk, where `n` runs over
multi-indices for the holomorphic directions of the bulk. -/
def taylorMatrix (H : ℕ) (σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ) (m : Fin H → ℕ) :
    Matrix δ δ (Alg (fun _ : α => true) H) :=
  fun i j => ∑ n ∈ Finset.Iic m, ∑ a, σ n (b a) i j • Operator.taylor n (ChernSimons.ghost H a)

end Densities

section Images

variable {h t r s : ℕ} {α δ : Type} [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {B : LinearMap.BilinForm ℂ L} (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate)
  (b : Module.Basis α ℂ L) {o : δ → Bool}

theorem restrict_ghost (a : α) : restrictOp (ChernSimons.free ho hB b) (cotangent h t o)
    (ChernSimons.ghost (h+r) a) = defectGhost a := restrictOp_jet _ _ _ _

theorem restrict_cubic (B' : LinearMap.BilinForm ℂ L) : restrictOp (ChernSimons.free ho hB b)
    (cotangent h t o) (bulkCubic b (h+r) B') = cubic b B' := by
  simp only [cubic, bulkCubic, GaugeTheory.form, GaugeTheory.bracket, GaugeTheory.bilin, map_sum,
    map_smul, map_mul, restrict_ghost ho hB b]

theorem cubic_base (B' : LinearMap.BilinForm ℂ L) :
    cubic b B' ∈ defectBase (ChernSimons.free ho hB b) o Set.univ :=
  restrict_cubic ho hB b (o := o) B' ▸ restrictOp_mem (adjoin_jets _ _)

/-- An operator contains no momenta if and only if this is so for its image in BF theory. -/
theorem image_base {U : Ops α h t r o} : toGaugeDefect Empty ho hB b o U ∈
    defectBase (GaugeDefect.bulk h t r s α Empty) o (Set.range Sum.inl) ↔
      U ∈ defectBase (ChernSimons.free ho hB b) o Set.univ := by
  have h1 : defectLabel (κ := δ) (r := r) (ghostLabel (α := α) Empty) ⁻¹'
      baseLetters (Set.range Sum.inl) = baseLetters Set.univ := by
    ext (c | c)
    · exact iff_of_true ⟨.inl c.1, rfl⟩ trivial
    · rfl
  refine (mapLetters_adjoin_iff _ (defectLabel_injective ghostLabel_injective)).trans ?_
  rw [h1]
  rfl

theorem image_parity {k : ℕ} {U : Ops α h t r o} :
    Homogeneous _ k (toGaugeDefect Empty ho hB b o U) ↔ Homogeneous _ k U :=
  mapLetters_homogeneous _ (defectLabel_injective ghostLabel_injective)

theorem image_ghost (a : α) : toGaugeDefect Empty ho hB b o (defectGhost a) =
    GaugeDefect.res o (GaugeTheory.ghost a) :=
  (mapLetters_jet _ _ _).trans (GaugeDefect.res_ghost a).symm

theorem image_field (j : δ) : toGaugeDefect Empty ho hB b o (defectField j) =
    GaugeDefect.defectField j := mapLetters_jet _ _ _

theorem image_character (l : L →ₗ[ℂ] ℂ) :
    toGaugeDefect Empty ho hB b o (character b l) = GaugeDefect.character b l := by
  simp only [character, GaugeDefect.character, map_sum, map_smul, image_ghost]

theorem image_levels (K : Fin h → LinearMap.BilinForm ℂ L) :
    toGaugeDefect Empty ho hB b o (levels b K) = GaugeDefect.levels b K := by
  have h1 (z : Fin h) (a : α) : GaugeDefect.res (t := t) (s := s) (β := Empty) o
      ((derivatives _ (h+r)).D (Fin.castAdd r z) (GaugeTheory.ghost a)) =
        (derivatives _ h).D z (GaugeDefect.res o (GaugeTheory.ghost a)) :=
    restrictOp_derivative _ _ _ _
  simp only [levels, GaugeDefect.levels, GaugeTheory.chernSimons, map_sum, map_smul, map_mul,
    mapLetters_derivative, image_ghost, h1]

theorem image_potential (w : MvPolynomial δ ℂ) : toGaugeDefect Empty ho hB b o (potential o w) =
    GaugeDefect.potential o (MvPolynomial.rename Sum.inr w) := by
  have h1 : (toGaugeDefect Empty ho hB b o).comp (potential o) =
      (GaugeDefect.potential o).comp (MvPolynomial.rename Sum.inr) :=
    MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, potential, GaugeDefect.potential,
        centralEval_X, centralEval_X]
      change toGaugeDefect Empty ho hB b o (bif o j then 0 else defectField j) =
        bif o j then 0 else GaugeDefect.defectField j
      cases o j
      · exact image_field ho hB b j
      · exact map_zero _
  exact DFunLike.congr_fun h1 w

omit [Fintype α] in
/-- A polynomial in the fields of the defect only is transformed only by the matrices `ρ`. -/
theorem linearDeriv_rename [Fintype δ] (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) (x : L) (w : MvPolynomial δ ℂ) :
    GaugeDefect.linearDeriv (GaugeDefect.sumMatrix (noMatter L) ρ x)
      (MvPolynomial.rename Sum.inr w) =
        MvPolynomial.rename Sum.inr (GaugeDefect.linearDeriv (ρ x) w) := by
  simp only [GaugeDefect.linearDeriv, GaugeDefect.derivAlong, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, GaugeDefect.sumMatrix_apply,
    Matrix.fromBlocks_apply₂₂, pderiv_rename Sum.inr_injective, map_sum, map_mul, map_smul,
    rename_X]

theorem ghost_matrix (H T : ℕ) (ρ : L →ₗ[ℂ] Matrix δ δ ℂ) :
    (ghostMatrix b H ρ).map (toGauge Empty H T) = GaugeDefect.ghostMatrix b ρ := by
  ext i j
  simp only [ghostMatrix, GaugeDefect.ghostMatrix, Matrix.map_apply, map_sum, map_smul,
    toGauge_ghost]

theorem taylor_matrix (H T : ℕ) (σ : (Fin H → ℕ) → L →ₗ[ℂ] Matrix δ δ ℂ) (m : Fin H → ℕ) :
    (taylorMatrix b H σ m).map (toGauge Empty H T) = GaugeDefect.taylorMatrix b σ m := by
  have h1 (n : Fin H → ℕ) (a : α) : toGauge Empty H T (Operator.taylor n
      (ChernSimons.ghost H a)) = Operator.taylor n (GaugeTheory.ghost a) :=
    (map_smul _ _ _).trans (congrArg _ ((mapLetters_iterD _ n _).trans
      (congrArg _ (toGauge_ghost H T a))))
  ext i j
  simp only [taylorMatrix, GaugeDefect.taylorMatrix, Matrix.map_apply, map_sum, map_smul, h1]

end Images

section Data

variable {h t r s : ℕ} {α δ : Type} [Fintype α] [Fintype δ] {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] {B : LinearMap.BilinForm ℂ L} (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate)
  (b : Module.Basis α ℂ L) {o : δ → Bool} {ρ : L →ₗ[ℂ] Matrix δ δ ℂ}
  (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)

include hρ in
omit [Fintype δ] in
theorem ghostMatrix_parity (H : ℕ) (i j : δ) : Homogeneous (fun _ : α => true)
    ((o i).toNat + (o j).toNat + 1) (ghostMatrix b H ρ i j) := by
  have h1 := GaugeDefect.ghostMatrix_parity (H := H) (T := 0) (β := Empty) b hρ i j
  rw [← ghost_matrix] at h1
  exact (mapLetters_homogeneous _ ghostLabel_injective).mp h1

theorem matterDensity_eq (U : Ops α h t r o) : matterDensity b s ρ U =
    GaugeDefect.matrixDensity (ChernSimons.free ho hB b) o (ghostMatrix b (h+r) ρ) U := by
  refine congrArg (fun x => (-1 : ℂ) ^ (r+s) • x + U) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (defectMomentum i * ·) ?_
  simp only [ghostMatrix, map_sum, map_smul, restrict_ghost ho hB b, Finset.sum_mul,
    smul_mul_assoc]
  exact Finset.sum_comm

section Matrix

variable {U : Ops α h t r o} (hU : U ∈ defectBase (ChernSimons.free ho hB b) o Set.univ)
  (hU' : Homogeneous _ (h+t) U)

/-- The data of the matter on the defect with the matrix `A = ρ(c)` and a density `U` which
contains no momenta. -/
def matterData : GaugeDefect.MatrixData (ChernSimons.free ho hB b) o Set.univ :=
  ⟨ghostMatrix b (h+r) ρ, U, fun _ _ => adjoin_jets _ _, hU, ghostMatrix_parity b hρ _, hU'⟩

omit [Fintype δ] in
theorem matterData_triangular (hl : GaugeDefect.Triangular ρ) :
    (matterData ho hB b hρ hU hU').Triangular := by
  obtain ⟨l, hl⟩ := hl
  refine ⟨l, fun i j h0 => ?_⟩
  by_contra h1
  exact h0 (Finset.sum_eq_zero fun a _ => by rw [not_not.mp (mt (hl (b a) i j) h1), zero_smul])

end Matrix

section Charge

variable (hc : 0 < r+s)

/-- **The total charge** `𝒬` on the operators of the defect: the odd derivation which commutes with
the derivatives along the defect, with the values `𝒬 c = ½ [c, c]`, `𝒬 Y = ρ(c) Y` and `𝒬 b = 0`
(`charge_ghost`, `charge_field`, `charge_momentum`). On the restriction of an operator of the bulk
it is the restriction of its variation (`charge_restrict`). So it does not depend on the form
`B`. -/
def charge : Ops α h t r o →ₗ[ℂ] Ops α h t r o :=
  (matterData ho hB b hρ (zero_mem _) Homogeneous.zero).data.charge hc
    (F := ChernSimons.density (h+r) B b) (ChernSimons.density_parity ho b)

theorem charge_mul (x y : Ops α h t r o) : charge ho hB b hρ hc (x * y) =
    charge ho hB b hρ hc x * y + twist _ 1 x * charge ho hB b hρ hc y :=
  DefectData.charge_mul _ _ _ _ _

theorem charge_iterD (p : Fin h → ℕ) (x : Ops α h t r o) :
    charge ho hB b hρ hc (iterD _ p x) = iterD _ p (charge ho hB b hρ hc x) :=
  DefectData.charge_iterD _ _ _ _ _

theorem charge_momentum (i : δ) : charge ho hB b hρ hc (defectMomentum i) = 0 :=
  DefectData.charge_momentum _ _ _ _ _

theorem charge_field (i : δ) : charge ho hB b hρ hc (defectField i) =
    ∑ a, ∑ j, ρ (b a) i j • (defectGhost a * defectField j) := by
  refine (GaugeDefect.MatrixData.charge_field _ _ _ i).trans ?_
  simp only [matterData, ghostMatrix, map_sum, map_smul, restrict_ghost ho hB b, Finset.sum_mul,
    smul_mul_assoc]
  exact Finset.sum_comm

variable (hsymm : B.IsSymm) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)

include hsymm hi

theorem charge_restrict (x : Alg (fun _ : α => true) (h+r)) :
    charge ho hB b hρ hc (restrictOp (ChernSimons.free ho hB b) (cotangent h t o) x) =
      restrictOp (ChernSimons.free ho hB b) (cotangent h t o)
        (LocalOperator.ghostCharge (h+r) b x) := by
  rw [← LocalOperator.evolution_ghosts ho hB hsymm hi b hc (ChernSimons.density_parity ho b)]
  exact (matterData ho hB b hρ (zero_mem _) Homogeneous.zero).data.charge_restrict hc
    (ChernSimons.density_parity ho b) x

theorem charge_ghost (a : α) : charge ho hB b hρ hc (defectGhost a) =
    (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (defectGhost p * defectGhost q) := by
  have h1 : LocalOperator.ghostCharge (h+r) b (ChernSimons.ghost (h+r) a) = (2 : ℂ)⁻¹ • ∑ p, ∑ q,
      b.repr ⁅b p, b q⁆ a • (ChernSimons.ghost (h+r) p * ChernSimons.ghost (h+r) q) :=
    (derivation_jet _ _ _ _ _ _).trans (iterD_zero _ _)
  rw [← restrict_ghost ho hB b, charge_restrict ho hB b hρ hc hsymm hi, h1]
  simp only [map_smul, map_sum, map_mul, restrict_ghost ho hB b]

omit [Fintype δ] in
include ho hB hc in
/-- `𝒬 B'(c, [c, c]) = 0` in the bulk, for an invariant form `B'`. -/
theorem bulkCubic_closed {B' : LinearMap.BilinForm ℂ L}
    (hi' : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆) :
    LocalOperator.ghostCharge (h+r) b (bulkCubic b (h+r) B') = 0 := by
  have h1 := (LocalOperator.chernSimons_ghosts ho hB hsymm hi b).charge_threeForm hc
    (ChernSimons.density_parity ho b) hi'
  rwa [LocalOperator.evolution_ghosts ho hB hsymm hi b hc (ChernSimons.density_parity ho b)] at h1

theorem charge_cubic {B' : LinearMap.BilinForm ℂ L} (hi' : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆) :
    charge ho hB b hρ hc (cubic b B') = 0 := by
  rw [← restrict_cubic ho hB b, charge_restrict ho hB b hρ hc hsymm hi,
    bulkCubic_closed ho hB b hc hsymm hi hi', map_zero]

end Charge

end Data

end ChernSimonsDefect

end HTProof.Pairing.Examples
end
