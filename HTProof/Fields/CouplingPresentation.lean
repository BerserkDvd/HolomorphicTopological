module

public import HTProof.Fields.HomogeneousWords

/-!
# Every homogeneous coupling admits a presentation

Layer F, statement F2. Project onto total parity d on the tensor
product. On a single word this projects its coefficient onto the
complementary parity. The coefficient stays in the parameter
ideal if that ideal is invariant under the parity involution.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (τ : R →ₐ[ℂ] R) (I : Ideal R) (d : ℕ)

/-- Twice the parity projection. -/
def paritySum : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  LinearMap.id + (-1 : ℂ)^d • TensorProduct.map (reflectIn G.odd H) τ.toLinearMap

variable (hτ : Function.Involutive τ) (hi : ∀ r ∈ I, τ r ∈ I)

theorem paritySum_tmul (x : JetWord ι H) (r : R) : G.paritySum τ d (G.wordClass x ⊗ₜ[ℂ] r) =
    G.wordClass x ⊗ₜ[ℂ] (r + (-1 : ℂ)^(d+degree G.odd x) • τ r) := by
  rw [paritySum,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    TensorProduct.map_tmul,wordClass,G.reflect_class,AlgHom.toLinearMap_apply,
    ← TensorProduct.smul_tmul',smul_smul,TensorProduct.tmul_add,
    TensorProduct.tmul_smul,pow_add]
  rfl

include hτ hi in
theorem paritySum_word (x : JetWord ι H) (r : R) (hr : r ∈ I) :
    G.Presented τ I d (G.paritySum τ d (G.wordClass x ⊗ₜ[ℂ] r)) := by
  let f := degree G.odd x
  rw [paritySum_tmul]
  apply G.presented_single τ I d x (d+f)
  · change (-1 : ℂ)^(f+(d+f)) = _
    rw [show f+(d+f) = d+(f+f) by omega,pow_add,pow_add,negOne_sq,mul_one]
  · rw [Algebra.smul_def]
    exact add_mem hr (Ideal.mul_mem_left _ _ (hi r hr))
  · rw [map_add,map_smul,hτ r,smul_add,smul_smul,negOne_sq,one_smul,add_comm]

include hτ hi in
theorem paritySum_class (x : In G.odd H) (r : R) (hr : r ∈ I) :
    G.Presented τ I d (G.paritySum τ d (x ⊗ₜ[ℂ] r)) := by
  refine G.wordClass_induction (fun y => G.Presented τ I d
    (G.paritySum τ d (y ⊗ₜ[ℂ] r))) ?_ ?_ ?_ ?_ x
  · rw [TensorProduct.zero_tmul,map_zero]
    exact G.presented_zero τ I d
  · exact fun y => G.paritySum_word τ I d hτ hi y r hr
  · intro y z hy hz
    rw [TensorProduct.add_tmul,map_add]
    exact G.presented_add τ I d hy hz
  · intro s y hy
    rw [← TensorProduct.smul_tmul',map_smul]
    exact G.presented_smul τ I d s hy

/-- On the elements of the total parity `d` the parity sum is the multiplication by two. -/
theorem paritySum_coupling {g : In G.odd H ⊗[ℂ] R} (hg : g ∈ couplings τ G.odd H I d) :
    G.paritySum τ d g = (2 : ℂ) • g := by
  change g+(-1 : ℂ)^d • TensorProduct.map _ _ g = _
  rw [sub_eq_zero.mp (LinearMap.mem_ker.mp hg.2)]
  exact (congrArg (g+·) (smul_smul _ _ g)).trans (by rw [negOne_sq,one_smul,two_smul])

include hτ hi in
theorem coupling_presentation {g : In G.odd H ⊗[ℂ] R} (hg : g ∈ couplings τ G.odd H I d) :
    G.Presented τ I d g := by
  have hs : G.Presented τ I d (G.paritySum τ d g) := by
    obtain ⟨y,hy⟩ := hg.1
    rw [← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul x r =>
      rw [LinearMap.lTensor_tmul]
      exact G.paritySum_class τ I d hτ hi x r.val r.prop
    | add x y hx hy =>
      rw [map_add,map_add]
      exact G.presented_add τ I d hx hy
  have h := G.presented_smul τ I d (2 : ℂ)⁻¹ hs
  rwa [G.paritySum_coupling τ I d hg,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h

include hτ hi in
theorem coupling_iff_presented (g : In G.odd H ⊗[ℂ] R) :
    g ∈ couplings τ G.odd H I d ↔ G.Presented τ I d g :=
  ⟨G.coupling_presentation τ I d hτ hi,G.presented_mem τ I d⟩

end HTProof.Pairing.Operator.PairingData
end
