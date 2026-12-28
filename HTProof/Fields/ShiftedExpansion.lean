module

public import HTProof.Fields.OddShift
public import HTProof.Fields.EffectiveLimit

/-!
# The coefficient of a single odd variation in an amplitude

Layer D, for D3. Projection to the right coefficient of θ passes
through the integral even for a noncommutative parameter algebra.
In a connected term it selects one marked input. If the direction
has order at least two, the marked term gains one ideal power.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator JetWord TensorProduct IntegralSum OddExtension
open scoped Classical

variable {ι J σ R S β γ : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  [LinearOrder σ] [Fintype σ] [Fintype J] {H T k n m : ℕ}

namespace TestField

variable {odd : ι → Bool} (φ : TestField odd H T σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) m) (r : R) (hk : 0 < k) (hg : G.Connected)
  (f : TestIntegral H T → ℂ) (p : R →ₗ[ℂ] S)

theorem edgeWord_map (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    (p.lTensor _) (value f (φ.edgeWord a ρ r G hg hk q l)) =
      value f (φ.edgeWord a ρ (p r) G hg hk q l) := by
  cases m <;> simp [edgeWord,map_sum,value_single]

theorem edgePolynomial_map (P : EdgeJets m (Fin k) H) :
    (p.lTensor _) (value f (φ.edgePolynomial a ρ G r hk hg P)) =
      value f (φ.edgePolynomial a ρ G (p r) hk hg P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add]
  | monomial d c =>
    rw [edgePolynomial_monomial,edgePolynomial_monomial,map_smul,map_smul,map_smul,edgeWord_map]

end TestField

namespace Operator.PairingData

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
  (e : Fin (n+1) → β ⊕ γ) (t : Fin (n+1) → ℕ)

theorem shifted_matchWeight (p : Matching (JetWord.owner (Sum.elim X Y ∘ e))) :
    ∃ z, (OddExtension.algebra P.parity).val
      (G.matchWeight (Sum.elim X Y ∘ e) t (G.extendCoeff P c Y r ∘ e) P.extend.hbar p) =
        includeBase P.parity z * theta R ^ marks (Sum.isRight ∘ e) ∧
      ((∀ i, c i ∈ P.ideal) → (∀ j, r j ∈ P.ideal^2) →
        z ∈ P.ideal^(n+1 + marks (Sum.isRight ∘ e))) := by
  obtain ⟨y,hy,hm⟩ := raised_collect P.parity (degree G.odd ∘ (Sum.elim X Y ∘ e)) t
    (Sum.isRight ∘ e) (Sum.elim c r ∘ e)
  refine ⟨P.hbar ^ loops (n+1) p.val.card * y,?_,?_⟩
  · rw [matchWeight,map_mul,map_pow,collect_map,← Function.comp_assoc _ (G.extendCoeff P c Y r) e,
      G.extendCoeff_val P X c Y r]
    change includeBase P.parity P.hbar ^ _ *
      collect _ t (G.shiftedCoeff P.parity X c Y r ∘ e) _ = _
    rw [show G.shiftedCoeff P.parity X c Y r ∘ e =
      (fun i => raised P.parity ((degree G.odd ∘ (Sum.elim X Y ∘ e)) i)
        ((Sum.isRight ∘ e) i) ((Sum.elim c r ∘ e) i)) from rfl,hy,map_mul (includeBase P.parity),map_pow,mul_assoc]
  · intro hc hr
    have hmem (i : β ⊕ γ) : Sum.elim c r i ∈ P.ideal^(1+i.isRight.toNat) := by
      cases i with
      | inl j => simpa [Submodule.pow_one] using hc j
      | inr j => exact hr j
    exact Ideal.mul_mem_left _ _ (hm P.ideal P.stable (fun i => hmem (e i)))

theorem shiftedTerm_zero (p : Matching (JetWord.owner (Sum.elim X Y ∘ e)))
    (f : TestIntegral H T → ℂ)
    (hz : marks (Sum.isRight ∘ e) ≠ 1 ∨
      ((∀ i, c i ∈ P.ideal) ∧ (∀ j, r j ∈ P.ideal^2) ∧ P.ideal^(n+2) = ⊥)) :
    (coeff P.parity).lTensor _ (value f (G.connectedTerm φ P.extend.hbar (Sum.elim X Y ∘ e)
      t (G.extendCoeff P c Y r ∘ e) p)) = 0 := by
  have he : coeff P.parity
      (G.matchWeight (Sum.elim X Y ∘ e) t (G.extendCoeff P c Y r ∘ e) P.extend.hbar p) = 0 := by
    obtain ⟨y,hy,hm⟩ := G.shifted_matchWeight P X c Y r e t p
    rw [coeff,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hy]
    by_cases hb : marks (Sum.isRight ∘ e) = 1
    · obtain ⟨hc,hr,hn⟩ := hz.resolve_left (not_not.mpr hb)
      have h := hm hc hr
      rw [hb,hn,Ideal.mem_bot] at h
      rw [h,map_zero,zero_mul,map_zero]
    · exact rightCoeff_power P.parity y _ hb
  unfold connectedTerm
  split
  · rw [map_smul,map_smul,TestField.edgePolynomial_map,he,TestField.edgePolynomial_zero,
      map_zero,smul_zero]
  · rw [map_zero,map_zero]

end Operator.PairingData
end HTProof.Pairing
end
