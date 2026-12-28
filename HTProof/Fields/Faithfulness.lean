module

public import HTProof.Fields.ProbeExpansion
public import HTProof.Fields.DefectZeros

/-!
# Faithfulness and the criterion for consistency

Layer F, F3 and layer D, D4. It suffices to test scalar local
classes on the single-field probes with conserved momentum.
The result extends to arbitrary coefficient spaces. The leading
variation argument then detects the zeros of eta at any one scale.
The defect is without the sign `χ'` of `SPEC.md`, section 4.3, and eta is
taken at the loop parameter `ħ`. With this sign the criterion is
`wick_consistency`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Probe TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)

theorem eq_zero_of_samples (x : In G.odd H)
    (hx : ∀ i p, Conserved p → sample G i p x = 0) : x = 0 := by
  obtain ⟨A,U,_,he,hr⟩ := Probe.expansion G x
  refine hr.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have ht : U i ∈ totals _ H :=
    (mem_totals_iff _).mpr fun p hp => (he i p hp).symm.trans (hx i p hp)
  have hz : jetClass _ _ (U i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ht
  rw [restore,LinearMap.smul_apply,LinearMap.comp_apply,hz,map_zero,smul_zero]

theorem faithfulTests : G.FaithfulTests := by
  intro x hx
  refine G.eq_zero_of_samples x fun i p _ => ?_
  simp only [sample,LinearMap.smul_apply,LinearMap.comp_apply,hx,map_zero,smul_zero]

theorem integratedClass_eq_zero_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : In G.odd H ⊗[ℂ] V) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd H T σ J), (G.integratedClass φ).rTensor V x = 0) ↔ x = 0 := by
  refine ⟨G.integratedClass_injective G.faithfulTests x,?_⟩
  rintro rfl σ J _ _ _ φ
  exact map_zero _

variable (P : Parameters R) (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible) (hd : 0 < H+T)

theorem consistency_at (L : ℝ) (hL : 0 < L) :
    G.eta hd hG P g = 0 ↔ G.defectVanishes P g hG hd L :=
  G.eta_zero_iff_defect P g hG hd L G.faithfulTests hL

theorem consistency_one :
    G.eta hd hG P g = 0 ↔ ∃ L : ℝ, 0 < L ∧ G.defectVanishes P g hG hd L :=
  G.eta_zero_iff_one_scale P g hG hd G.faithfulTests

theorem consistency_all :
    G.eta hd hG P g = 0 ↔ ∀ L : ℝ, 0 < L → G.defectVanishes P g hG hd L :=
  G.eta_zero_iff_all_scales P g hG hd G.faithfulTests

end HTProof.Pairing.Operator.PairingData
end
