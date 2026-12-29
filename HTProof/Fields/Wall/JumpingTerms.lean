module

public import HTProof.Fields.AddedPotential
public import HTProof.Fields.Wall.Difference

/-!
# Interfaces at which a term of the bulk without momenta jumps

Layer D, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the interface `ℂ^h × ℝ^t`
is where the last real coordinate `u` vanishes. Let the density `F = ∑ b_a Q^a + W` be linear in the
momenta and define a theory, with the BRST charge `𝒬 X^a = Q^a`. Let `O₀` and `O₁` be densities
without momenta, and let `x` and `k` be independent small even parameters. The coupling of the bulk
is `F ⊗ x + O₀ ⊗ k` for `u < 0` and `F ⊗ x + O₁ ⊗ k` for `u > 0` (`jumpCoupling`). Let `δ` be any
coupling on the interface without momenta of the bulk, with or without fields of the interface.
These couplings define a theory if and only if `[𝒬 O₀] ⊗ x k = [𝒬 O₁] ⊗ x k = 0` and

  `(-1)^(h+t+1) [(O₁ - O₀)|_Y] ⊗ k = η_Y(F ⊗ x, δ)`

(`isTheory_jump_iff`, from the formula `eta_jump` for the vector field). So the anomaly
`η_Y(F ⊗ x, δ)` of the interface in the theory `F ⊗ x` can be cancelled by a counterterm in the bulk
which jumps at the interface: this is anomaly inflow.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator Koszul TensorProduct
open scoped Classical

variable {κ ν R : Type} [Fintype κ] {h t : ℕ} {q : κ → Bool} {A : PairingData ν h t}
  (D : MomentumData (h+0) (t+1) q) {O₀ O₁ : Alg (cotangentOdd (h+0) (t+1) q) (h+0)}
  (hO₀ : O₀ ∈ baseJets (h+0) (t+1) q) (hO₁ : O₁ ∈ baseJets (h+0) (t+1) q)
  (p₀ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₀)
  (p₁ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₁)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : k ∈ P.ideal) (hk' : P.parity k = k)

/-- The coupling `F ⊗ x + O ⊗ k` of the bulk, for the density `F = ∑ b_a Q^a + W` and a density `O`
without momenta. -/
abbrev jumpCoupling {O : Alg (cotangentOdd (h+0) (t+1) q) (h+0)}
    (p : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O) :
    (cotangent (h+0) (t+1) q).SpaceAt P (h+0+(t+1)) :=
  (cotangent (h+0) (t+1) q).coupling P (D.density_parity (by omega)) hx hx' +
    (cotangent (h+0) (t+1) q).coupling P p hk hk'

omit [Fintype κ] in
/-- No two of the fields `X^a` are paired. -/
theorem fields_unpaired : ∀ i ∈ Set.range (Sum.inl : κ → κ ⊕ κ),
    ∀ j ∈ Set.range (Sum.inl : κ → κ ⊕ κ), (cotangent (h+0) (t+1) q).pair i j = 0 := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rfl

/-- Every word of the density `F` has at most one momentum. -/
theorem density_near : D.density ∈ wordSpan (cotangent (h+0) (t+1) q).odd fun _ a =>
    ∀ i j, a i ∉ Set.range (Sum.inl : κ → κ ⊕ κ) → a j ∉ Set.range (Sum.inl : κ → κ ⊕ κ) →
      i = j := by
  have hS (i : κ ⊕ κ) (hi : i ∉ Set.range Sum.inl) : i.isRight = true := by
    rcases i with i | i
    exacts [absurd ⟨i, rfl⟩ hi, rfl]
  exact wordSpan_mono _ (fun _ a h i j hi hj => h i j (hS _ hi) (hS _ hj)) D.density_word

include hO₀ hO₁ in
/-- **The jump of a counterterm in the vector field on the interface.** For the couplings
`F ⊗ x + O₀ ⊗ k` for `u < 0` and `F ⊗ x + O₁ ⊗ k` for `u > 0` of the bulk and any coupling `δ` on
the interface without momenta of the bulk, the vector field is
`(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ)`. -/
theorem eta_jump (hA : A.fields.Compatible) (hd : 0 < h+t)
    {δ : FiniteCoupling (cotangent (h+0) (t+1) q) A P}
    (hδ : LettersFrom (Set.range Sum.inl) δ) :
    (eta hd (jumpCoupling D hx hx' hk hk' p₀) (jumpCoupling D hx hx' hk hk' p₁) δ).val =
      (-1 : ℂ)^(h+t) • (theory (cotangent (h+0) (t+1) q).odd A 0).localClass
        (restrictOp _ A (O₁ - O₀)) ⊗ₜ[ℂ] k +
          (FiniteCoupling.eta hd one_pos ((cotangent (h+0) (t+1) q).coupling P
            (D.density_parity (by omega)) hx hx') δ).val :=
  eta_density (cotangent_compatible _ _ _) hA hd fields_unpaired _ (density_near D) p₀
    (adjoin_wordSpan _ _ hO₀) p₁ (adjoin_wordSpan _ _ hO₁) hk hk' hx hx' hδ

include hO₀ hO₁ in
/-- **Interfaces at which a counterterm of the bulk jumps.** Let `F` define a theory in the bulk.
The couplings `F ⊗ x + O₀ ⊗ k` for `u < 0`, `F ⊗ x + O₁ ⊗ k` for `u > 0` and `δ` on the interface
define a perturbative theory if and only if `[𝒬 O₀] ⊗ x k = 0`, `[𝒬 O₁] ⊗ x k = 0` and
`(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ) = 0`. -/
theorem isTheory_jump_iff (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent (h+0) (t+1) q).localClass (D.charge D.W) = 0)
    {δ : FiniteCoupling (cotangent (h+0) (t+1) q) A P}
    (hδ : LettersFrom (Set.range Sum.inl) δ) :
    IsTheory (jumpCoupling D hx hx' hk hk' p₀) (jumpCoupling D hx hx' hk hk' p₁) δ ↔
      (cotangent (h+0) (t+1) q).localClass (D.charge O₀) ⊗ₜ[ℂ] (x * k) = 0 ∧
      (cotangent (h+0) (t+1) q).localClass (D.charge O₁) ⊗ₜ[ℂ] (x * k) = 0 ∧
      (-1 : ℂ)^(h+t) • (theory (cotangent (h+0) (t+1) q).odd A 0).localClass
        (restrictOp _ A (O₁ - O₀)) ⊗ₜ[ℂ] k +
          (FiniteCoupling.eta hd one_pos ((cotangent (h+0) (t+1) q).coupling P
            (D.density_parity (by omega)) hx hx') δ).val = 0 := by
  rw [isTheory_iff (cotangent_compatible _ _ _) hA hd]
  refine and_congr (D.eta_add_potential_zero hO₀ p₀ (Nat.succ_pos t) (P.withLoop _) hx hx' hk hk'
    hQ hW) (and_congr (D.eta_add_potential_zero hO₁ p₁ (Nat.succ_pos t) (P.withLoop _) hx hx' hk hk'
      hQ hW) ?_)
  rw [Subtype.ext_iff, eta_jump D hO₀ hO₁ p₀ p₁ hx hx' hk hk' hA hd hδ]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Wall
end
