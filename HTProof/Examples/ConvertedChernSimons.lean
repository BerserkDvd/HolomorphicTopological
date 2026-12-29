module

public import HTProof.Examples.ChernSimons
public import HTProof.Examples.HolomorphicGaugeExact
public import HTProof.Fields.ConvertedDirections
public import HTProof.Fields.Solutions.LetterMapAlgebra

/-!
# Chern–Simons theories with two topological directions as a holomorphic one

Layer D, for statement D22 of `SPEC.md`. Let `L` be a finite-dimensional Lie algebra with a
nondegenerate symmetric invariant form `B`. The theory of Chern–Simons type on `ℂ^H × ℝ^T`, `H+T`
odd, has the density `F = ⅙ B([c, c], c)` in one odd field `c` (`ChernSimons.density`). Convert two
topological directions into a holomorphic direction `z` (`PairingData.converted`). The result is the
gauge theory without matter on `ℂ^(H+1) × ℝ^(T-2)` with a Chern–Simons term,

  `½ b[c, c] + (κ/2) B(c, ∂_z c)`

(`ChernSimons.converted_density`). It defines a theory for every number `κ`, also for `T = 2`, where
no topological direction is left (`ChernSimons.converted_exists`). For example, Chern–Simons theory
on `ℝ³` becomes this theory on `ℂ × ℝ`, and four-dimensional Chern–Simons theory on `ℂ × ℝ²` becomes
it on `ℂ²`. These are the theories of the bulk in `GaugeInterface.lean` and `SourcedLevel.lean`, in
which a surface along `z` carries chiral matter.

**Sources.** On `ℂ × ℝ` this form of Chern–Simons theory is in Aganagic–Costello–McNamara–Vafa
(arXiv:1706.09977, section 2.3), Gwilliam–Williams (arXiv:1910.05230, section 1.1) and
Costello–Dimofte–Gaiotto (arXiv:2005.00083, section "Twisted superfields"). Gwilliam–Williams prove
existence in Costello's formalism (Theorem 5.1). On `ℂ²` Costello (arXiv:1303.2632, section 5.1) has
four-dimensional Chern–Simons theory in this form, and proves for semisimple Lie algebras that there
is a unique quantization with certain symmetries (Theorem 5.2.1). In five and six real dimensions
this form is in Zeng (arXiv:2607.09486, equations (6.23) and (6.48)).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.ChernSimons

open Operator Operator.PairingData
open scoped Classical

variable {α β : Type} [Fintype α] {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V]
  [Module ℂ V] [LieRingModule L V] {B : LinearMap.BilinForm ℂ L} {H T H' T' : ℕ}
  (ho : Odd (H + T)) (hB : B.Nondegenerate) (hs : B.IsSymm) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
  (b : Module.Basis α ℂ L)

include hs in
/-- Contraction of the pairing with the matrix of `B`. -/
theorem free_contract (a p : α) :
    ∑ i, (free ho hB b).pair a i * B (b i) (b p) = if p = a then 1 else 0 :=
  (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hs.eq (b p) (b i)).symm).trans
    (free_inverse ho hB b a p)

/-- **The matrix of the kinetic term** is the matrix of the form `B`. -/
def kinetic : (free ho hB b).Kinetic where
  matrix a p := B (b a) (b p)
  inverse k j := by
    have h1 : (-1 : ℂ) ^ (((free ho hB b).odd k).toNat * (H + T + 1)) = 1 := by
      rw [show ((free ho hB b).odd k).toNat = 1 from rfl, one_mul, ho.add_one.neg_one_pow]
    rw [h1, free_contract ho hB hs b k j]
    exact if_congr eq_comm rfl rfl

include hs hi in
/-- **The BRST variation of the field** is `½ [c, c]`. -/
theorem fieldVariation_density (a : α) : (free ho hB b).fieldVariation (density H B b) a =
    (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost H p * ghost H q) := by
  have h1 (v : L) : ∑ i, (free ho hB b).pair i a * B v (b i) = b.repr v a := by
    have h2 (m : α) : ∑ i, (free ho hB b).pair i a * B (b m) (b i) = if m = a then 1 else 0 := by
      rw [← free_inverse ho hB b a m]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hs.eq _ _)
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm _ (b.repr v _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have h2 (i : α) : (free ho hB b).pair i a • Operator.euler (free ho hB b).odd i (density H B b) =
      (2 : ℂ)⁻¹ • ∑ p, ∑ q, ((free ho hB b).pair i a * B ⁅b p, b q⁆ (b i)) •
        (ghost H p * ghost H q) := by
    rw [euler_density hs hi, Fintype.sum_prod_type, smul_comm]
    simp only [Finset.smul_sum, smul_smul]
  rw [fieldVariation, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.smul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_smul, h1]

variable (α β H' T') in
/-- The fields `c^a` and their momenta as fields of a gauge theory with matter. -/
def intoGauge : LetterMap (cotangentOdd H' T' fun _ : α => true)
    (cotangentOdd H' T' (GaugeTheory.parity α β)) :=
  ⟨Sum.map .inl .inl, fun _ => 1, by rintro (a | a) <;> rfl⟩

variable [Fintype β] [IsEmpty β] (e : Module.Basis β ℂ V)

include hi in
/-- **The converted theory of Chern–Simons type** is the gauge theory without matter with a
Chern–Simons term, `½ b[c, c] + (κ/2) B(c, ∂_z c)`. -/
theorem converted_density (hd : H' + T' + 1 = H + T) (u : Fin H ↪ Fin H') (z : Fin H') (κ : ℂ) :
    (intoGauge α β H' T').alg (PairingData.converted (kinetic ho hB hs b) u z hd
      (density_parity (B := B) ho b) κ).density =
        GaugeTheory.density b e (κ • GaugeTheory.chernSimons b B z) := by
  have h1 (a : α) : (intoGauge α β H' T').alg (intoConverted (free ho hB b).odd u T'
      (ghost H a)) = GaugeTheory.ghost a := by
    rw [intoConverted_jet, newOrder_zero, LetterMap.alg_jet]
    exact one_smul _ _
  rw [GaugeTheory.density, Finset.univ_eq_empty (α := β), Finset.sum_empty, add_zero,
    MomentumData.density, map_add, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · rw [LetterMap.alg_jet_mul]
    refine (one_smul _ _).trans (congrArg (GaugeTheory.antighost a * ·) ?_)
    change (intoGauge α β H' T').alg
      (intoConverted _ u T' ((free ho hB b).fieldVariation _ a)) = _
    simp only [fieldVariation_density ho hB hs hi b, map_smul, map_sum, map_mul, h1]
  · change (intoGauge α β H' T').alg (κ • kineticTerm (kinetic ho hB hs b) z T') = _
    have h2 (a : α) : (intoGauge α β H' T').alg (jet _ (.inl a) 0) = GaugeTheory.ghost a := by
      rw [LetterMap.alg_jet]
      exact one_smul _ _
    rw [map_smul, GaugeTheory.chernSimons, kineticTerm]
    simp only [map_smul, map_sum, map_mul, LetterMap.alg_derivative, h2]
    rfl

include ho hB hi in
/-- **The converted theory exists** in all dimensions, also for `T = 2`. Then there is no
topological direction left, and the anomaly at one loop vanishes because the odd powers of `ad x`
have trace zero. -/
theorem converted_exists [LieModule ℂ L V] (hd : H' + T' + 1 = H + T) (z : Fin H') (κ : ℂ) :
    (cotangent H' T' (GaugeTheory.parity α β)).Consistent
      (GaugeTheory.density b e (κ • GaugeTheory.chernSimons b B z)) := by
  have h1 : (cotangent H' T' (GaugeTheory.parity α β)).localClass
      (GaugeTheory.charge b e (κ • GaugeTheory.chernSimons b B z)) = 0 := by
    rw [map_smul, map_smul, GaugeTheory.charge_chernSimons e hi, PairingData.localClass_derivative,
      smul_zero]
  have h2 := Subalgebra.smul_mem _ (GaugeTheory.chernSimons_base (H := H') (T := T') (β := β) b B z)
    κ
  have he : Even (H' + T') := by
    rw [← hd] at ho
    exact Nat.not_odd_iff_even.mp fun h => (Nat.not_odd_iff_even.mpr h.add_one) ho
  have h3 : Homogeneous (cotangentOdd H' T' (GaugeTheory.parity α β)) (H' + T')
      (κ • GaugeTheory.chernSimons b B z) := ((GaugeTheory.chernSimons_even b B z).smul κ).congr
        (by rw [even_two.neg_one_pow, he.neg_one_pow])
  rcases Nat.eq_zero_or_pos T' with rfl | hT
  · have := b.finiteDimensional_of_finite
    refine (holomorphicGauge_exact b e z.pos h2 h3).mpr ⟨h1, fun x => ?_⟩
    have h4 : LieModule.toEnd ℂ L V x = 0 := e.ext fun i => isEmptyElim i
    rw [h4, zero_pow (Nat.succ_ne_zero _), map_zero, trace_ad_odd hB (fun x y z => by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hi]) (by simpa using he.add_one) x]
  · exact (gauge_iff b e hT h2 h3).mpr h1

end HTProof.Pairing.Examples.ChernSimons
end
