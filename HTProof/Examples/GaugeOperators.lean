module

public import HTProof.Examples.CubicTerms
public import HTProof.Examples.LinearActions
public import HTProof.Fields.TaylorCoefficients

/-!
# Matrices of ghosts in a gauge theory, and Chern–Simons terms

Layer D, for the examples of statement D9 of `SPEC.md`. The theory is the gauge theory of BF type of
`GaugeTheory.lean`, with ghosts `c^a` for a basis `b_a` of a Lie algebra `L`, matter fields `X` in a
representation `V`, and the BRST charge `𝒬 c = ½ [c, c]`, `𝒬 X = [c, X]`.

* `ghostMatrix ρ` is the matrix `ρ(c) = ∑ ρ(b_a) c^a` for a linear map `ρ` from `L` to matrices.
  With a matrix `N(X)` of polynomials, `A = ρ(c) + N(X)` satisfies `𝒬 A = A²` if and only if `ρ` is
  a representation, `N` is equivariant and `N² = 0` (`ghostMatrix_iff`).
* `taylorMatrix σ m` is the matrix `∑_(n ≤ m) σ_n(∂^n c) / n!`. It satisfies this equation if and
  only if `x z^n ↦ σ_n(x)` is a representation of `L[z]` (`taylorMatrix_iff`).
* The variation of the Chern–Simons term `½ K(c, ∂_z c)` for any bilinear form `K` on `L`
  (`charge_level`). Up to a total derivative the term depends only on the symmetric part of `K`
  (`level_symmetric`). Its variation is a total derivative only if this part is invariant
  (`symmetric_ext` is the algebra behind this).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.GaugeDefect

open Operator MvPolynomial GaugeTheory Coefficients
open scoped Classical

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

end HTProof.Pairing.Examples.GaugeDefect
end
