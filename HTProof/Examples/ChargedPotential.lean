module

public import HTProof.Examples.Consistency
public import Mathlib.Algebra.DualNumber

/-!
# An abelian gauge theory with a superpotential

Layer D, statement D6 of `SPEC.md`. Let `H+T` be even and `T ≥ 1`. Even fields `X^i` with charges
`q_i` and a polynomial superpotential `w` are coupled to an odd gauge field `c` by the density

  `F = ∑ q_i b_i c X^i + w(X)`   (`chargedDensity`),

where `b_i` is the momentum of `X^i`. Let `P = ∑ q_i X_i ∂_i w` be the variation of `w` under the
gauge transformation `δX_i = q_i X_i`. Over every parameter algebra

  `η(F ⊗ r) = [c P(X)] ⊗ r²`   (`charged_eta`),

and the class `[c P(X)]` is zero only if `P = 0` (`Charged.class_eq_zero_iff`). So `F` defines a
theory if and only if the superpotential is neutral, `P = 0` (`charged_iff`).

For `(H,T) = (1,1)`, integral charges and `∑ q_i²` even this is the holomorphic-topological twist of
three-dimensional `N=2` gauge theory with gauge group `U(1)`, chiral multiplets of charges `q_i` and
superpotential `w`, without a Chern–Simons term (Costello–Dimofte–Gaiotto, arXiv:2005.00083, section
3.3, in the formalism of Aganagic–Costello–McNamara–Vafa, arXiv:1706.09977). If `∑ q_i²` is odd, the
Chern–Simons level cannot be zero (Aharony–Hanany–Intriligator–Seiberg–Strassler, hep-th/9703110,
section 2.4), but perturbation theory does not see this. For `(0,2)` it is a gauged Landau–Ginzburg
B-model. The twists are not formalized.

Three fields of charges `1, -1, 0` with `w = X_0 X_1 X_2` define a theory (`charged_xyz`). For
`(H,T) = (1,1)` it is the twist of `N=4` SQED with one hypermultiplet (Garner, arXiv:2204.02997,
equation (4.1)). One field of charge one with `w = X` does not define a theory (`charged_chiral`),
because its eta is not zero (`charged_eta_ne`).

Classes are detected by algebra maps which annihilate the total derivatives: they send operators of
class zero to scalars (`Detection.map_class_zero`).

The last theorem is about a gauge theory without matter in every dimension `H+T ≥ 1`, also without
topological directions: BF theory of the Heisenberg algebra (`heisenberg`). For `(H,T) = (2,0)` it
is holomorphic BF theory on `ℂ²`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial TensorProduct
open scoped Classical DualNumber

namespace Detection

variable {ι A : Type} [Ring A] [Algebra ℂ A] {H T : ℕ}

/-- An algebra map which annihilates the derivatives of the fields annihilates all total
derivatives. -/
theorem map_derivative {odd : ι → Bool} (Φ : Alg odd H →ₐ[ℂ] A)
    (h : ∀ i p, p ≠ 0 → Φ (jet odd i p) = 0) (a : Fin H) (x : Alg odd H) :
    Φ ((derivatives odd H).D a x) = 0 := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero]
  | j i p =>
    rw [step]
    exact h i _ fun h0 => by simpa using congrFun h0 a
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- An algebra map which annihilates the total derivatives sends every operator of class zero to a
scalar, the constant term of the operator. -/
theorem map_class_zero (G : PairingData ι H T) (Φ : Alg G.odd H →ₐ[ℂ] A)
    (h : ∀ a x, Φ ((derivatives G.odd H).D a x) = 0) {x : Alg G.odd H}
    (hx : G.localClass x = 0) : Φ x = algebraMap ℂ A (constant G.odd H x) := by
  have hle : totalsOp G.odd H ≤ LinearMap.ker (Φ.toLinearMap ∘ₗ (positive G.odd H).subtype) := by
    refine iSup_le fun a => ?_
    rintro _ ⟨y, rfl⟩
    exact h a y.val
  have h0 : Φ (x - algebraMap ℂ _ (constant G.odd H x)) = 0 :=
    hle ((Submodule.Quotient.mk_eq_zero _).mp hx)
  rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h0

end Detection

namespace Charged

variable (H T : ℕ) (β : Type)

/-- The gauge field `c` is odd and the matter fields `X^i` are even. -/
def odd : Unit ⊕ β → Bool := Sum.elim (fun _ => true) fun _ => false

/-- The operators in the fields `c`, `X^i` and their momenta. -/
abbrev Ops : Type := Alg (cotangentOdd H T (odd β)) H

/-- The gauge field `c`. -/
def gauge : Ops H T β := jet _ (.inl (.inl ())) 0

variable {β}

/-- The matter field `X^i`. -/
def matter (i : β) : Ops H T β := jet _ (.inl (.inr i)) 0

/-- The momentum `b_i` of the matter field `X^i`. -/
def momentum (i : β) : Ops H T β := jet _ (.inr (.inr i)) 0

variable {H T}

theorem gauge_parity : Homogeneous _ 1 (gauge H T β) := homogeneous_jet _ _ _

theorem matter_parity (i : β) : Homogeneous _ 0 (matter H T i) := homogeneous_jet _ _ _

theorem gauge_sq : gauge H T β * gauge H T β = 0 := by
  have h : gauge H T β * gauge H T β = (-1 : ℂ) • (gauge H T β * gauge H T β) := commute _ _ _ _ _
  linear_combination (norm := module) (2⁻¹ : ℂ) • h

theorem matter_commute (i j : β) :
    matter H T i * matter H T j = matter H T j * matter H T i :=
  (commute _ _ _ _ _).trans (one_smul ℂ _)

theorem matter_gauge (i : β) : matter H T i * gauge H T β = gauge H T β * matter H T i :=
  (commute _ _ _ _ _).trans (one_smul ℂ _)

variable (H T) in
/-- A polynomial in the matter fields, without derivatives. -/
def polynomial : MvPolynomial β ℂ →ₐ[ℂ] Ops H T β := centralEval (matter H T) matter_commute

theorem polynomial_X (i : β) : polynomial H T (X i) = matter H T i := centralEval_X _ _ i

/-- The values of the jets in the dual numbers over the polynomials: `c ↦ ε`, `X^i ↦ X_i`, and
zero for the momenta and all derivatives. -/
def symbol (a : (Unit ⊕ β) ⊕ (Unit ⊕ β)) (p : Fin H → ℕ) : (MvPolynomial β ℂ)[ε] :=
  if p = 0 then
    Sum.elim (Sum.elim (fun _ => ε) fun i => TrivSqZeroExt.inl (X i)) (fun _ => 0) a
  else 0

theorem symbol_commute (a b : (Unit ⊕ β) ⊕ (Unit ⊕ β)) (p q : Fin H → ℕ) :
    symbol a p * symbol b q =
      exchange (cotangentOdd H T (odd β)) a b • (symbol b q * symbol a p) := by
  unfold exchange
  split_ifs with h
  · have h0 : symbol a p * symbol b q = 0 := by
      rcases a with (_ | i) | a <;> rcases b with (_ | j) | b <;>
        simp_all [symbol, cotangentOdd, odd]
    rw [mul_comm (symbol b q), h0, smul_zero]
  · rw [one_smul, mul_comm]

variable (H T β) in
/-- The algebra map to the dual numbers which detects the operators `c P(X)`. -/
def detector : Ops H T β →ₐ[ℂ] (MvPolynomial β ℂ)[ε] := Operator.lift _ symbol symbol_commute

theorem detector_jet (a : (Unit ⊕ β) ⊕ (Unit ⊕ β)) (p : Fin H → ℕ) :
    detector H T β (jet _ a p) = symbol a p := lift_jet _ _ _ _ _

theorem detector_polynomial (P : MvPolynomial β ℂ) :
    detector H T β (polynomial H T P) = TrivSqZeroExt.inl P := by
  have h : (detector H T β).comp (polynomial H T) =
      TrivSqZeroExt.inlAlgHom ℂ (MvPolynomial β ℂ) (MvPolynomial β ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, polynomial_X]
    exact (detector_jet _ _).trans (ite_eq_left rfl)
  exact DFunLike.congr_fun h P

/-- An operator `c P(X)` is a total derivative, up to a constant, only if `P = 0`. -/
theorem class_eq_zero_iff (P : MvPolynomial β ℂ) :
    (cotangent H T (odd β)).localClass (gauge H T β * polynomial H T P) = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, mul_zero, map_zero]⟩
  have h1 := Detection.map_class_zero _ (detector H T β) (Detection.map_derivative _ fun a p hp =>
    (detector_jet a p).trans (ite_eq_right hp)) h
  have h2 : detector H T β (gauge H T β) = ε := (detector_jet _ _).trans (ite_eq_left rfl)
  rw [map_mul, h2, detector_polynomial] at h1
  simpa [TrivSqZeroExt.algebraMap_eq_inl'] using congrArg TrivSqZeroExt.snd h1

/-- The data of the theory: `𝒬 c = 0`, `𝒬 X^i = q_i c X^i` and the superpotential `w(X)`. -/
def data (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ) : MomentumData H T (odd β) where
  Q := Sum.elim (fun _ => 0) fun i => q i • (gauge H T β * matter H T i)
  W := polynomial H T w
  baseQ a := by
    rcases a with _ | i
    · exact zero_mem _
    · exact Subalgebra.smul_mem _ (mul_mem (baseJets_jet _ _) (baseJets_jet _ _)) _
  baseW := by
    refine Algebra.adjoin_mono ?_ (centralEval_mem _ matter_commute w)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨.inr i, rfl⟩, 0, rfl⟩
  parityQ a := by
    rcases a with _ | i
    · exact Homogeneous.zero
    · exact (gauge_parity.mul (matter_parity i)).smul _
  parityW := by
    refine Homogeneous.congr (k := 0) (by rw [pow_zero, he.neg_one_pow]) ?_
    change reflectFields _ H _ = _
    rw [pow_zero, one_smul]
    exact fixed_centralEval _ matter_commute (reflectFields _ H)
      (fun i => (reflect_jet _ _ _).trans (one_smul ℂ _)) w

variable (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ)

theorem charge_gauge : (data he q w).charge (gauge H T β) = 0 :=
  ((data he q w).charge_jet _ _).trans (map_zero _)

theorem charge_matter (i : β) :
    (data he q w).charge (matter H T i) = q i • (gauge H T β * matter H T i) :=
  ((data he q w).charge_jet _ _).trans (iterD_zero _ _)

/-- `𝒬² = 0` on the fields, because `c c = 0`. -/
theorem charge_sq (a : Unit ⊕ β) : (data he q w).charge ((data he q w).Q a) = 0 := by
  rcases a with _ | i
  · exact map_zero _
  · change (data he q w).charge (q i • (gauge H T β * matter H T i)) = 0
    rw [map_smul, MomentumData.charge_mul, charge_gauge, charge_matter,
      twist_homogeneous 1 gauge_parity, mul_smul_comm, smul_mul_assoc, ← mul_assoc, gauge_sq]
    simp

variable [Fintype β]

/-- The variation of the superpotential, `𝒬 w(X) = c ∑ q_i X^i ∂_i w(X)`. -/
theorem charge_polynomial : (data he q w).charge (polynomial H T w) =
    gauge H T β * polynomial H T (∑ i, C (q i) * X i * pderiv i w) := by
  refine (derivation_centralEval (matter H T) matter_commute (data he q w).charge (twist _ 1)
    (data he q w).charge_mul (data he q w).charge_scalar
    (fun i => by rw [twist_homogeneous 1 (matter_parity i)]; simp) (fun i j => by
      rw [charge_matter, mul_smul_comm, smul_mul_assoc, ← mul_assoc, matter_gauge, mul_assoc,
        mul_assoc, matter_commute]) w).trans ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charge_matter, map_mul, map_mul, polynomial_X, ← algebraMap_eq, AlgHom.commutes,
    ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rfl

end Charged

section Abelian

variable {H T : ℕ} {β : Type} [Fintype β]

variable (H T) in
/-- The density `∑ q_i b_i c X^i + w(X)` of matter fields of charges `q_i` with superpotential `w`,
coupled to an abelian gauge field `c`. -/
def chargedDensity (q : β → ℂ) (w : MvPolynomial β ℂ) : Charged.Ops H T β :=
  ∑ i, q i • (Charged.momentum H T i * Charged.gauge H T β * Charged.matter H T i) +
    Charged.polynomial H T w

theorem Charged.density_eq (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ) :
    (data he q w).density = chargedDensity H T q w := by
  rw [MomentumData.density, chargedDensity, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => mul_zero _)
    (Finset.sum_congr rfl fun i _ => ?_)).trans (zero_add _)) rfl
  exact (mul_smul_comm _ _ _).trans (congrArg _ (mul_assoc _ _ _).symm)

theorem Charged.density_parity (hT : 1 ≤ T) (he : Even (H + T)) (q : β → ℂ)
    (w : MvPolynomial β ℂ) : Homogeneous _ (H + T) (chargedDensity H T q w) := by
  rw [← density_eq he]
  exact MomentumData.density_parity _ (Nat.add_pos_right H hT)

/-- Eta of an abelian gauge theory with a superpotential, `[c ∑ q_i X^i ∂_i w(X)] ⊗ r²`. -/
theorem charged_eta (hT : 1 ≤ T) (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ)
    (hF : Homogeneous _ (H + T) (chargedDensity H T q w)) {R : Type} [Ring R] [Algebra ℂ R]
    (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (hp : P.parity r = r) :
    ((cotangent H T (Charged.odd β)).eta (Nat.add_pos_right H hT) (cotangent_compatible H T _) P
      ((cotangent H T _).coupling P hF hr hp)).val =
      (cotangent H T _).localClass (Charged.gauge H T β *
        Charged.polynomial H T (∑ i, C (q i) * X i * pderiv i w)) ⊗ₜ[ℂ] (r * r) := by
  revert hF
  rw [← Charged.density_eq he]
  intro _
  refine (MomentumData.eta_momentum _ hT P hr hp).trans ?_
  rw [he.neg_one_pow, one_smul, MomentumData.charge_density _ (Charged.charge_sq he q w)]
  exact congrArg (fun x => (cotangent H T _).localClass x ⊗ₜ[ℂ] (r * r))
    (Charged.charge_polynomial he q w)

/-- **An abelian gauge theory with a superpotential** and a topological direction defines a
perturbative theory if and only if the superpotential is neutral. -/
theorem charged_iff (hT : 1 ≤ T) (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ) :
    (cotangent H T (Charged.odd β)).Consistent (chargedDensity H T q w) ↔
      ∑ i, C (q i) * X i * pderiv i w = 0 := by
  rw [← Charged.density_eq he, MomentumData.consistent_iff _ hT,
    MomentumData.charge_density _ (Charged.charge_sq he q w), ← Charged.class_eq_zero_iff,
    ← Charged.charge_polynomial he]
  rfl

/-- If the superpotential is not neutral, eta is not zero over `ℂ[r, ħ]/(r, ħ)^3`. -/
theorem charged_eta_ne (hT : 1 ≤ T) (he : Even (H + T)) (q : β → ℂ) (w : MvPolynomial β ℂ)
    (h : ∑ i, C (q i) * X i * pderiv i w ≠ 0) :
    (cotangent H T (Charged.odd β)).eta (Nat.add_pos_right H hT) (cotangent_compatible H T _)
      (Parameters.truncated 3) ((cotangent H T _).coupling _ (Charged.density_parity hT he q w)
        (Parameters.coupling_mem 3) rfl) ≠ 0 := by
  intro h0
  have h1 := (charged_eta hT he q w _ (Parameters.truncated 3) (Parameters.coupling_mem 3)
    rfl).symm.trans (congrArg Subtype.val h0)
  exact h ((Charged.class_eq_zero_iff _).mp
    (PairingData.class_zero_of_tmul _ one_ne_zero ((one_smul ℂ _).trans h1)))

/-- One matter field `X` of charge one with the superpotential `X` does not define a theory, for
example for `(H,T) = (1,1)`. -/
theorem charged_chiral (hT : 1 ≤ T) (he : Even (H + T)) :
    ¬(cotangent H T (Charged.odd (Fin 1))).Consistent (chargedDensity H T (fun _ => 1) (X 0)) := by
  rw [charged_iff hT he]
  simp

/-- Matter fields of charges `1, -1, 0` with the superpotential `X_0 X_1 X_2` define a theory. -/
theorem charged_xyz (hT : 1 ≤ T) (he : Even (H + T)) :
    (cotangent H T (Charged.odd (Fin 3))).Consistent
      (chargedDensity H T ![1, -1, 0] (X 0 * X 1 * X 2)) := by
  rw [charged_iff hT he, Fin.sum_univ_three]
  simp
  ring

end Abelian

section Heisenberg

variable {H T : ℕ}

/-- The data of BF theory of the Heisenberg algebra: `𝒬 c^0 = 𝒬 c^1 = 0` and `𝒬 c^2 = c^0 c^1`. -/
def heisenbergData (H T : ℕ) : MomentumData H T (fun _ : Fin 3 => true) where
  Q := ![0, 0, jet _ (.inl 0) 0 * jet _ (.inl 1) 0]
  W := 0
  baseQ a := by
    fin_cases a
    · exact zero_mem _
    · exact zero_mem _
    · exact mul_mem (baseJets_jet _ _) (baseJets_jet _ _)
  baseW := zero_mem _
  parityQ a := by
    fin_cases a
    · exact Homogeneous.zero
    · exact Homogeneous.zero
    · exact (homogeneous_jet _ _ _).mul (homogeneous_jet _ _ _)
  parityW := Homogeneous.zero

/-- **BF theory of the Heisenberg algebra** `[x, y] = z`, with the density `b_2 c^0 c^1`, exists in
every dimension `H+T ≥ 1`, also without topological directions. -/
theorem heisenberg (hd : 0 < H + T) : (cotangent H T fun _ : Fin 3 => true).Consistent
    (jet _ (.inr 2) 0 * jet _ (.inl 0) 0 * jet _ (.inl 1) 0) := by
  have h0 : (heisenbergData H T).charge (jet _ (.inl 0) 0) = 0 :=
    (MomentumData.charge_jet _ _ _).trans (map_zero _)
  have h1 : (heisenbergData H T).charge (jet _ (.inl 1) 0) = 0 :=
    (MomentumData.charge_jet _ _ _).trans (map_zero _)
  have h := (heisenbergData H T).consistent_lowering hd ![0, 0, 1] ?_ ?_ ?_
  · rw [MomentumData.density, Fin.sum_univ_three] at h
    simpa [heisenbergData, mul_assoc] using h
  · intro a
    fin_cases a
    · exact zero_mem _
    · exact zero_mem _
    · exact mul_mem (Algebra.subset_adjoin ⟨_, ⟨0, by simp, rfl⟩, 0, rfl⟩)
        (Algebra.subset_adjoin ⟨_, ⟨1, by simp, rfl⟩, 0, rfl⟩)
  · intro a
    fin_cases a
    · exact map_zero _
    · exact map_zero _
    · refine (MomentumData.charge_mul _ _ _).trans ?_
      rw [h0, h1, zero_mul, mul_zero, add_zero]
  · exact (congrArg _ (map_zero _)).trans (map_zero _)

end Heisenberg

end HTProof.Pairing.Examples
end
