module

public import HTProof.Fields.DefectRestriction

/-!
# Interactions in the bulk and on the defect are independent

Layer F, for statement F3 of `SPEC.md` with a defect (section 7). Let the defect `ℂ^h × ℝ^t` of the
bulk `ℂ^(h+r) × ℝ^(t+s)` have positive codimension, `r+s > 0`. Let `x` be an interaction in the bulk
and `y` one on the defect, in the letters of `DefectRestriction.lean`. If the integral of `x` over
the bulk plus the integral of `y` over the defect is zero for all test fields, then `x = 0` and
`y = 0` (`sum_eq_zero_iff`). So the functional `I_g + ∫_Y δ` of a pair of couplings (`combined`)
determines `g` and `δ` (`combined_eq_iff`).

The proof. An interaction in the bulk is detected by the test fields `Probe.field`. In such a field
the component of the first letter is a form of top degree. Without this component (`withoutVolume`)
the field has the same restriction to the defect, because a form of top degree on the bulk restricts
to zero (`restrict_withoutVolume`), but it does not detect the interaction in the bulk any more
(`removed`). So the difference of the values on the two test fields is a value of `x` alone, and
`x = 0` follows (`separate_bulk`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator Probe TensorProduct
open scoped Classical

variable {ι : Type} {h t r s H T k : ℕ}

section RemoveVolume

variable (G : PairingData ι H T) (a : Fin (k+1) → ι) (p : Fin (k+1) × Fin H → ℂ)

/-- The test field `Probe.field` for the letters `a 0, …, a k` and the momenta `p`, without the
component of the letter `a 0`. This is the component which contains the form of top degree. -/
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

/-- On the test field without this component the coefficient which detects the words in the letters
`a 0, …, a k` is zero for every interaction. -/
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

/-- If the codimension is positive, the component which was removed restricts to zero on the defect.
So both test fields have the same restriction. -/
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

/-- Let the defect have positive codimension. If the integral of `x` over the bulk plus the integral
of `y` over the defect is zero for all test fields, then `x = 0`. -/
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

/-- **Test fields detect the interactions in the bulk and on the defect independently.** The
interactions `x` and `y` have coefficients in a vector space `V`, and the codimension `r+s` of the
defect is positive. -/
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

/-- The functional `I_g + ∫_Y δ` of the coupling `g` in the bulk and the coupling `δ` on the defect,
on a test field `φ` of the bulk. -/
def combined (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) : Grassmann σ ⊗[ℂ] R :=
  (G.integratedClass φ).rTensor R g.val + interaction G.odd P h t r s δ φ

/-- **The two couplings are determined by the functional** `I_g + ∫_Y δ` on all test fields, if the
codimension of the defect is positive. -/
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
