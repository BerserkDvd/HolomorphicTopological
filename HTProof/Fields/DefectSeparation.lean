module

public import HTProof.Fields.DefectRestriction

/-!
# Separating bulk and defect interactions

Section 7, F3. Remove the component carrying the volume form from
each bulk probe. In positive codimension this preserves every normal
jet on the defect but kills the multilinear coefficient that recovers
the bulk class. Hence the sum detects both classes separately.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator Probe TensorProduct
open scoped Classical

variable {ι : Type} {h t r s H T k : ℕ}

section RemoveVolume

variable (G : PairingData ι H T) (a : Fin (k+1) → ι) (p : Fin (k+1) × Fin H → ℂ)

def withoutVolume : TestField G.odd H T (Tags (k+1)) (Fin (k+1)) where
  fn b j := if j = 0 then 0 else (field G.odd a T p).fn b j
  smooth b j := by split; exact contDiff_const; exact (field G.odd a T p).smooth b j
  compact b j := by split; exact HasCompactSupport.zero; exact (field G.odd a T p).compact b j
  forms := (field G.odd a T p).forms
  params := (field G.odd a T p).params
  parity b j hn := by
    split at hn
    · exact (hn rfl).elim
    · exact (field G.odd a T p).parity b j hn

theorem removed (x : In G.odd H) :
    Grassmann.coeff (detector G.odd a H T).K (G.integratedClass (withoutVolume G a p) x) = 0 := by
  let φ := withoutVolume G a p
  let D := detector G.odd a H T
  refine LinearMap.congr_fun (f := (Grassmann.coeff D.K).comp (G.integratedClass φ)) (g := 0)
    (G.wordClass_ext fun w => ?_) x
  rw [LinearMap.comp_apply,LinearMap.zero_apply,PairingData.integratedClass_word,
    TestField.integrateWord_eq,TestField.integrateJets_apply,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Function.Bijective j
  · obtain ⟨i,hi⟩ := hj.2 0
    have hz := φ.separated_zero w.label j i (by simp [φ,withoutVolume,hi])
    have ha := φ.separated_regular w.label w.pos j
    rw [hz] at ha ⊢
    have he := vertexJet_move (Equiv.refl _) ha 0 (by simpa using ha) (tensorJets w.jet)
    have hh : Prod.map (⇑(Equiv.refl (Fin w.len))) (id : Fin H → Fin H) = id := rfl
    simp only [zero_smul,zero_mul,hh,MvPolynomial.rename_id,AlgHom.id_apply] at he
    rw [he,zero_smul,map_zero]
  · have hv : Grassmann.coeff D.K (φ.coefficient w.label j) = 0 := D.vanish p w.label j hj
    rw [map_smul,hv,smul_zero]

end RemoveVolume

variable (G : PairingData ι (h+r) (t+s))

theorem restrict_withoutVolume (hc : 0 < r+s)
    (a : Fin (k+1) → ι) (p : Fin (k+1) × Fin (h+r) → ℂ) :
    restrict G.odd h t r s (withoutVolume G a p) =
      restrict G.odd h t r s (field G.odd a (t+s) p) := by
  refine (TestField.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_,rfl,rfl⟩
  funext b j
  by_cases hj : j = 0
  · have hn : (Finset.univ : Finset (Directions (h+r) (t+s))) ∉
        Set.range (Finset.map (tangent h t r s)) := by
      rintro ⟨A,hA⟩
      have he := congrArg Finset.card hA
      have hl := Finset.card_le_univ A
      simp [Directions] at he hl
      omega
    simp [withoutVolume,field,forms,hj,hn]
  · simp [withoutVolume,hj]

theorem separate_bulk (hc : 0 < r+s) (x : In G.odd (h+r)) (y : Local G.odd h r)
    (he : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J),
      G.integratedClass φ x + integral G.odd h t r s φ y = 0) : x = 0 := by
  refine G.eq_zero_of_samples x fun i p _ => ?_
  have h₀ := he (withoutVolume G i.2 p)
  have h₁ := he (field G.odd i.2 (t+s) p)
  rw [integral,restrict_withoutVolume G hc] at h₀
  rw [integral] at h₁
  have h₂ := add_right_cancel (h₁.trans h₀.symm)
  unfold sample
  dsimp only
  rw [LinearMap.smul_apply,LinearMap.comp_apply,h₂,removed,smul_zero]

theorem sum_eq_zero_iff (hc : 0 < r+s) {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : In G.odd (h+r) ⊗[ℂ] V) (y : Local G.odd h r ⊗[ℂ] V) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J),
      (G.integratedClass φ).rTensor V x + (integral G.odd h t r s φ).rTensor V y = 0) ↔
    x = 0 ∧ y = 0 := by
  constructor
  · intro he
    have hx : x = 0 := by
      refine parameterCoeff_ext fun p =>
        separate_bulk G hc (parameterCoeff p x) (parameterCoeff p y) ?_
      intro σ J _ _ _ φ
      rw [parameterCoeff_map,parameterCoeff_map,← map_add,he φ,map_zero]
    refine ⟨hx,(integral_eq_zero_iff G.odd t s y).mp ?_⟩
    intro σ J _ _ _ φ
    simpa only [hx,map_zero,zero_add] using he φ
  · rintro ⟨rfl,rfl⟩ σ J _ _ _ φ
    rw [map_zero,map_zero,zero_add]

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- The bulk and defect vertices have their respective integration
parities, with the same parameters and the same bulk test field. -/
def combined (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) : Grassmann σ ⊗[ℂ] R :=
  (G.integratedClass φ).rTensor R g.val + interaction G.odd P h t r s δ φ

theorem combined_eq_iff (hc : 0 < r+s) (g g' : G.SpaceAt P (h+r+(t+s)))
    (δ δ' : Coupling G.odd P h t r) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J), combined G P g δ φ = combined G P g' δ' φ) ↔
    g = g' ∧ δ = δ' := by
  constructor
  · intro he
    suffices hz : g.val - g'.val = 0 ∧ δ.val - δ'.val = 0 from
      ⟨Subtype.ext (sub_eq_zero.mp hz.1),Subtype.ext (sub_eq_zero.mp hz.2)⟩
    apply (sum_eq_zero_iff G hc _ _).mp
    intro σ J _ _ _ φ
    erw [map_sub,map_sub,sub_add_sub_comm]
    exact sub_eq_zero.mpr (he φ)
  · rintro ⟨rfl,rfl⟩ σ J _ _ _ φ
    rfl

end HTProof.Pairing.Defect
end
