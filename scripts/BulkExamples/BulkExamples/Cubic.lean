module

public import BulkExamples.Model
public import HTProof.Examples.CubicOdd
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Chern-Simons theories of odd fields

The Jacobi criterion applies to an arbitrary invariant skew bracket. Its
specialization to the cross product gives nonabelian examples in (0,3)
and (1,2). The form on ℂ³ is bilinear, without complex conjugation.
-/

@[expose] public section
noncomputable section
namespace BulkExamples
open HTProof.Pairing Operator Examples
open scoped Classical

section Criterion
variable {α : Type} [Fintype α] {H T : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B : LinearMap.BilinForm ℂ V} (b : Module.Basis α ℂ V) (ho : Odd (H + T))
  (hB : B.Nondegenerate) (hs : B.IsSymm) {m : V →ₗ[ℂ] V →ₗ[ℂ] V}
  (hm : ∀ x y, m y x = -m x y) (hi : ∀ x y z, B (m x y) z = B x (m y z))
  (hT : 2 ≤ T)

include hs hm hi hT in
theorem cubic_iff :
    Family (CubicOdd.free ho hB b) (CubicOdd.density H B b m) ↔
      ∀ x y z, m x (m y z) + m y (m z x) + m z (m x y) = 0 :=
  family_iff.trans (CubicOdd.cubicOdd_iff b ho hB hs hm hi hT)

include hm hi hT in
/-- The converse can be read from the graph equation at a single scale. -/
theorem cubic_test (L : ℝ) (hL : 0 < L) :
    let G := CubicOdd.free ho hB b
    Master G (by omega) (CubicOdd.free_compatible ho hB b hs)
      (Parameters.truncated 3) (G.coupling _ (CubicOdd.density_parity (B := B) (m := m) b ho)
        (Parameters.coupling_mem 3) rfl) L ↔
      ∀ x y z, m x (m y z) + m y (m z x) + m z (m x y) = 0 := by
  dsimp only
  exact (family_iff_truncated hT _ _ _ L hL).symm.trans (cubic_iff b ho hB hs hm hi hT)

end Criterion

namespace Cross
abbrev V := Fin 3 → ℂ
def B : LinearMap.BilinForm ℂ V := dotProductBilin ℂ ℂ
theorem B_apply (x y : V) : B x y = dotProduct x y := rfl
abbrev basis := Pi.basisFun ℂ (Fin 3)

theorem symm : B.IsSymm := ⟨fun x y => dotProduct_comm x y⟩

theorem nondegenerate : B.Nondegenerate := by
  constructor
  · intro x hx
    ext i
    simpa only [B_apply, dotProduct_single, mul_one, Pi.zero_apply] using
      hx (Pi.single i 1)
  · intro y hy
    ext i
    simpa only [B_apply, single_dotProduct, one_mul, Pi.zero_apply] using
      hy (Pi.single i 1)

theorem invariant (x y z : V) : B (crossProduct x y) z = B x (crossProduct y z) :=
  (dotProduct_comm _ z).trans (triple_product_permutation z x y)

theorem skew (x y : V) : crossProduct y x = -crossProduct x y := (cross_anticomm x y).symm

/-- The coefficient of the three distinct ghost letters survives integration. -/
theorem nonzero {H T : ℕ} (ho : Odd (H + T)) :
    (CubicOdd.free ho nondegenerate basis).localClass
      (CubicOdd.density H B basis crossProduct) ≠ 0 := by
  apply detect _ 0 1 2
  rw [CubicOdd.euler_density basis symm skew invariant]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, basis, Pi.basisFun_apply,
    B_apply, dotProduct_single, mul_one]
  norm_num [cross_apply, Pi.single_apply, CubicOdd.letter, partialJet_mul, partialJet_jet,
    twist, reflect_jet, fieldSign]

end Cross

def chernSimons (H T : ℕ) (ho : Odd (H + T)) (hT : 2 ≤ T) : Model H T where
  letters := Fin 3
  G := CubicOdd.free ho Cross.nondegenerate Cross.basis
  F := CubicOdd.density H Cross.B Cross.basis crossProduct
  nonzero := Cross.nonzero ho
  consistent := (CubicOdd.cubicOdd_iff Cross.basis ho Cross.nondegenerate Cross.symm
    Cross.skew Cross.invariant hT).mpr jacobi_cross

end BulkExamples
