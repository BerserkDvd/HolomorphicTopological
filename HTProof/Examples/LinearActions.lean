module

public import HTProof.Examples.Coefficients

/-!
# Matrices of ghosts and polynomials

Layer D, for the examples of statement D9 of `SPEC.md`. Let `u_i` be odd letters and `x_j` even
letters.

* `linearDeriv M w` is the derivative of a polynomial `w` along the linear vector field
  `∑ M^i_j X_j ∂_i`. An odd derivation which acts on the letters `x` by matrices of odd letters acts
  on polynomials in `x` by such derivatives (`derivation_linear`).
* `linearMatrix` is the matrix `A = ∑ S_i u_i + N(x)` with constant matrices `S_i`, which preserve
  the parity, and a matrix `N` of polynomials, which exchanges the parities. For a vector field `𝒬`
  with `𝒬 u = ½ K(u, u)` the equation `𝒬 A = A²`, with the signs of a graded matrix, is a set of
  equations for `S`, `N` and `N²` (`linearMatrix_iff`).
* For the matrices `ρ(b_a)` of a Lie algebra `L` these are the equations of a representation
  (`commutator_iff`) and of an equivariant map (`equivariant_iff`). `repMatrix` is the matrix of a
  representation in a basis.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.GaugeDefect

open Operator MvPolynomial GaugeTheory Coefficients
open scoped Classical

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

end HTProof.Pairing.Examples.GaugeDefect
end
