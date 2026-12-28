module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Recognizing polynomial identities in the loop variable

Layers F and D, statements F2 and D1. The values of a polynomial
with vector coefficients at complex scalars determine the tensor,
even in an infinite dimensional quotient space.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.LoopPolynomial

open Polynomial TensorProduct

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def component (φ : M →ₗ[ℂ] ℂ) : M ⊗[ℂ] N →ₗ[ℂ] N :=
  (TensorProduct.lid ℂ N).toLinearMap.comp (φ.rTensor N)

theorem component_tmul (φ : M →ₗ[ℂ] ℂ) (x : M) (y : N) :
    component φ (x ⊗ₜ[ℂ] y) = φ x • y := by
  simp [component]

private theorem finite_expansion {ι : Type} (b : Module.Basis ι ℂ M) (z : M ⊗[ℂ] N) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      ∑ i ∈ t, b i ⊗ₜ[ℂ] component (b.coord i) z = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨(b.repr x).support,fun t ht => ?_⟩
    simp only [component_tmul,Module.Basis.coord_apply,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul',← TensorProduct.sum_tmul]
    congr 1
    rw [← Finset.sum_subset ht (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_smul])]
    exact b.linearCombination_repr x
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun u hu => ?_⟩
    simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,
      hs u (Finset.union_subset_iff.mp hu).1,ht u (Finset.union_subset_iff.mp hu).2]

theorem component_ext (z : M ⊗[ℂ] N) (h : ∀ φ : M →ₗ[ℂ] ℂ, component φ z = 0) : z = 0 := by
  obtain ⟨s,hs⟩ := finite_expansion (Module.Free.chooseBasis ℂ M) z
  exact (hs s (by rfl)).symm.trans (by simp [h])

def values (M : Type) [AddCommGroup M] [Module ℂ M] :
    M ⊗[ℂ] ℂ[X] →ₗ[ℂ] (ℂ → M) :=
  LinearMap.pi fun c => (TensorProduct.rid ℂ M).toLinearMap.comp
    ((aeval c).toLinearMap.lTensor M)

theorem values_tmul (x : M) (p : ℂ[X]) (c : ℂ) :
    values M (x ⊗ₜ[ℂ] p) c = p.eval c • x := by
  simp [values]

theorem values_component (φ : M →ₗ[ℂ] ℂ) (z : M ⊗[ℂ] ℂ[X]) (c : ℂ) :
    (component φ z).eval c = φ (values M z c) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul x p =>
    rw [component_tmul,values_tmul,← coe_aeval_eq_eval,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_comm]

theorem values_ker (M : Type) [AddCommGroup M] [Module ℂ M] : (values M).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun z hz => component_ext z fun φ => ?_
  exact Polynomial.funext fun c => by rw [values_component,hz]; simp

theorem values_injective (M : Type) [AddCommGroup M] [Module ℂ M] :
    Function.Injective (values M) := LinearMap.ker_eq_bot.mp (values_ker M)

variable {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

/-- Extend an operation to an input with a coefficient. The new
coefficient is multiplied on the left of the old one. -/
def carry (f : M →ₗ[ℂ] N ⊗[ℂ] R) : M ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R :=
  ((LinearMap.mul' ℂ R).lTensor N).comp
    ((TensorProduct.assoc ℂ N R R).toLinearMap.comp (f.rTensor R))

def times (r : R) : N ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R :=
  (LinearMap.mulRight ℂ r).lTensor N

theorem times_tmul (x : N) (r s : R) : times r (x ⊗ₜ[ℂ] s) = x ⊗ₜ[ℂ] (s * r) := rfl

theorem carry_tmul (f : M →ₗ[ℂ] N ⊗[ℂ] R) (x : M) (r : R) :
    carry f (x ⊗ₜ[ℂ] r) = times r (f x) := by
  rw [carry,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.rTensor_tmul]
  generalize f x = z
  induction z using TensorProduct.inductionOn with
  | tmul x s => rfl
  | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,ha,hb,map_add]

theorem times_map (φ : R →ₐ[ℂ] S) (r : R) (z : N ⊗[ℂ] R) :
    φ.toLinearMap.lTensor N (times r z) = times (φ r) (φ.toLinearMap.lTensor N z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x s => simp [times_tmul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem values_times (p : ℂ[X]) (z : N ⊗[ℂ] ℂ[X]) (c : ℂ) :
    values N (times p z) c = p.eval c • values N z c := by
  induction z using TensorProduct.inductionOn with
  | tmul x q => rw [times_tmul,values_tmul,values_tmul,eval_mul,mul_comm,mul_smul]
  | add a b ha hb => simp only [map_add,Pi.add_apply,ha,hb,smul_add]

end HTProof.Pairing.LoopPolynomial
end
