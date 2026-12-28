module

public import HTProof.Fields.LeadingVariation
public import HTProof.Fields.ParameterCoefficient

/-!
# Detecting zeros of eta at one scale

Layer D, D4. Assume only scalar faithfulness in F3. The leading
part of a variation detects the direction one ideal power at a
time, at a fixed positive scale. Nilpotence ends the induction.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)

/-- The nontrivial implication of F3, for interactions over ℂ. It is proved in `faithfulTests`. -/
def FaithfulTests : Prop :=
  ∀ x : In G.odd H, (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J), G.integratedClass φ x = 0) → x = 0

/-- Scalar faithfulness suffices for arbitrary coefficient spaces. -/
theorem integratedClass_injective (hf : G.FaithfulTests)
    {V : Type} [AddCommGroup V] [Module ℂ V] (x : In G.odd H ⊗[ℂ] V)
    (hx : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd H T σ J), (G.integratedClass φ).rTensor V x = 0) : x = 0 := by
  refine parameterCoeff_ext fun p => hf _ ?_
  intro σ J _ _ _ φ
  rw [parameterCoeff_map,hx φ,map_zero]

variable (P : Parameters R) (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible) (hd : 0 < H+T)
  (z : G.SpaceAt P (H+T+1)) (L : ℝ) (hL : 0 < L) (hf : G.FaithfulTests)

/-- The defect without the signs `χ'` of Wick's theorem vanishes on all test fields at the scale
`L`. The condition with these signs is `Bulk.Master`. -/
def defectVanishes : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
    G.quantumDefect φ P g hG hd L = 0

theorem defectVanishes_of_eta_zero (hL : 0 < L) (he : G.eta hd hG P g = 0) :
    G.defectVanishes P g hG hd L := by
  intro σ J _ _ _ φ
  exact G.quantumDefect_of_eta_zero φ P g hG hd L hL he

section

variable (hz : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J), G.actionVariation φ P g hG hd z L = 0)

include hL hf hz

theorem variation_deeper {m : ℕ} (hm : 0 < m)
    (hmz : z.val ∈ couplings P.parity G.odd H (P.ideal^m) (H+T+1)) :
    z.val ∈ couplings P.parity G.odd H (P.ideal^(m+1)) (H+T+1) := by
  rw [couplings,Submodule.mem_inf] at hmz ⊢
  refine ⟨parameterCoeff_range _ (fun p hp => hf _ ?_),hmz.2⟩
  intro σ J _ _ _ φ
  have h := G.actionVariation_mod φ P g hG hd z L hL hm hmz p hp
  rw [hz φ,map_zero] at h
  rw [parameterCoeff_map,parameterCoeff,LinearMap.comp_apply,← h,map_zero]

theorem variation_injective_at_zero : z = 0 := by
  have hm (k : ℕ) : z.val ∈ couplings P.parity G.odd H (P.ideal^(k+1)) (H+T+1) := by
    induction k with
    | zero =>
      rw [Nat.zero_add,Submodule.pow_one]
      exact z.prop
    | succ k ih =>
      exact G.variation_deeper P g hG hd z L hL hf hz (Nat.succ_pos k) ih
  have hb := P.nil_of_le P.bound.le_succ
  obtain ⟨β,_,X,v,c,_,hc,_,he⟩ :=
    G.coupling_presentation P.parity _ _ P.invol (OddExtension.map_ideal_power _ P.stable _)
      (hm P.bound)
  have hc' (i) : c i = 0 := Ideal.mem_bot.mp (hb ▸ hc i)
  apply Subtype.ext
  rw [← he]
  simp [present,hc']

end

include hf

theorem eta_zero_iff_defect (hL : 0 < L) :
    G.eta hd hG P g = 0 ↔ G.defectVanishes P g hG hd L := by
  refine ⟨G.defectVanishes_of_eta_zero P g hG hd L hL,fun hz =>
    G.variation_injective_at_zero P g hG hd _ L hL hf ?_⟩
  intro σ J _ _ _ φ
  rw [← G.ward_class φ P g hG hd L hL,hz φ]

theorem eta_zero_iff_one_scale :
    G.eta hd hG P g = 0 ↔ ∃ L : ℝ, 0 < L ∧ G.defectVanishes P g hG hd L := by
  constructor
  · exact fun h => ⟨1,one_pos,G.defectVanishes_of_eta_zero P g hG hd 1 one_pos h⟩
  · rintro ⟨L,hL,h⟩
    exact (G.eta_zero_iff_defect P g hG hd L hf hL).mpr h

theorem eta_zero_iff_all_scales :
    G.eta hd hG P g = 0 ↔ ∀ L : ℝ, 0 < L → G.defectVanishes P g hG hd L :=
  ⟨fun h L hL => G.defectVanishes_of_eta_zero P g hG hd L hL h,
    fun h => (G.eta_zero_iff_defect P g hG hd 1 hf one_pos).mpr (h 1 one_pos)⟩

end HTProof.Pairing.Operator.PairingData
end
