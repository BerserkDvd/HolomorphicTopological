module

public import HTProof.Universal.ExternalJets
public import HTProof.Universal.PositionChain

/-!
# A product with a function of the first position

Layer U of `SPEC.md`. Holomorphic derivatives in the positions of the other vertices do not act on a
function of the first position (`positionWord_succ`). The derivatives of a product of functions of
the positions times a constant form are the derivatives of the product times this form
(`partialJet_separated`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Graph

variable {n k H T : ℕ}

/-- Derivatives in the positions of the other vertices do not act on a function of the first
position. -/
theorem positionWord_succ {f : Space H T → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {g : (Fin n → Space H T) → ℂ} (hg : BoundedDerivs g) (l : List (Fin n × Fin H)) :
    positionWord (l.map (Prod.map Fin.succ id)) (fun z => f (z 0) * g (z ∘ Fin.succ)) =
      fun z => f (z 0) * positionWord l g (z ∘ Fin.succ) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    have h1 : wirt i.1.succ i.2 (fun z => f (z 0) * g (z ∘ Fin.succ)) =
        fun z => f (z 0) * wirt i.1 i.2 g (z ∘ Fin.succ) := by
      funext z
      have h2 := wirt_factor (fun _ : Fin (n+1) => f) (fun _ => hf) i.1.succ i.2 0 z
      have h3 := wirt_positions Fin.succ i.1.succ i.2 hg z
      rw [ite_eq_right (Fin.succ_ne_zero i.1).symm] at h2
      rw [Finset.sum_filter] at h3
      simp only [Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
      rw [wirt_eq] at h2 h3 ⊢
      rw [Frame.deriv_mul _ _ ?_ ?_, h2, h3, zero_mul, zero_add]
      · exact ((hf.differentiable (by simp)) _).comp z (differentiableAt_apply 0 z)
      · exact ((hg.1.differentiable (by simp)) _).comp z (by fun_prop)
    refine (congrArg (positionWord _) h1).trans (ih ?_)
    rw [wirt_eq]
    exact hg.frameDeriv _ _

/-- The derivatives of a product of functions of the positions, times a constant form. -/
theorem partialJet_separated {f : Fin k → Space H T → ℂ} (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) (D : Grassmann (PosDir k H T))
    (x : Fin n → Space H T) : partialJet ρ l (separatedForm f D) x =
      positionWord l (fun z => ∏ i, f i (z i)) (x ∘ ρ) • partialPull ρ D := by
  obtain ⟨q, hq⟩ := positionWord_external (T := T) l
  have h1 := hq f hf 1
  simp only [mul_one] at h1
  have h2 (I) : Form.coeff I (separatedForm f D) =
      fun z => (∏ i, f i (z i)) * Grassmann.coeff I D := by
    funext z
    rw [Form.coeff, separatedForm, map_smul, smul_eq_mul]
  conv_rhs => rw [← Grassmann.monomial.sum_repr D]
  simp only [partialJet, h1, h2, hq f hf, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rfl

end HTProof
end
