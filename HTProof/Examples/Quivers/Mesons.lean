module

public import HTProof.Examples.Quivers.Curve
public import HTProof.Uniform.MesonEta

/-!
# Quiver gauge theories with quarks

Layer D, an example for M9 of `SPEC.md`, section 8. Let there be exactly one index of a flavour type `f`. Then the
matter fields between a gauge node and `f` are columns and rows, and the coupling is a combination of products of mesons
and of words without the type `f`.

* `quiver_mesons`: the vector field at this coupling is the anomaly at one loop with the variable `ħ` in place of `ν_f`.
* `quiver_mesons_iff`: if `x^(H+1) ≠ 0`, it is zero if and only if the arrows are balanced. So the condition is the same
  as for any number of flavours.
* `quarks_uniform`: for `𝔤𝔩_N` on `ℂ` with `|μ'|` matter fields in the adjoint and `|φ|` in the fundamental
  representation the vector field is `(1 - |μ'|) ([∂c c] ⊗ ν - [∂c] [c]) ⊗ x² - ½ |φ| [∂c c] ⊗ ħ x²`. By
  `quarks_balanced_even` it is zero only for one field in the adjoint representation and no quarks, if `x² ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open scoped Classical

variable {Γ F μ : Type} (a : Types μ (Γ ⊕ F)) {H : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

variable (F) in
/-- The substitution `ν_f ↦ ħ` in the coefficients. The variable `ħ²` becomes the square of the variable `ħ`. -/
def substitution {M : Type} [AddCommGroup M] [Module ℂ M] (f : F) :
    M ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ →ₗ[ℂ] M ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  LinearMap.lTensor M (Coeff.folding (.inr f)).toLinearMap

theorem substitution_tmul {M : Type} [AddCommGroup M] [Module ℂ M] (f : F) (m : M)
    (p : MvPolynomial (Option (Γ ⊕ F)) ℂ) : substitution F f (m ⊗ₜ[ℂ] p) = m ⊗ₜ[ℂ] Coeff.folding (.inr f) p := rfl

/-- **The anomaly with quarks.** The words of ghosts do not contain the type `f`. So the map to mesons only replaces the
variable `ν_f` by `ħ`. -/
theorem toMesons_anomaly [Fintype Γ] [Fintype μ] (f : F) (x : R) :
    toMesons (types a) (.inr f) (withParameter x (anomaly a (H := H))) =
      withParameter x (substitution F f (anomaly a)) := by
  let S : Submodule ℂ (Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ) :=
    LinearMap.eqLocus (toMesons (types a) (.inr f) ∘ₗ withParameter x) (withParameter x ∘ₗ substitution F f)
  have h1 (k : ℕ) (c d : Γ ⊕ F) : pairWords Γ F μ H k c d ∈ S := by
    rw [pairWords, map_sum]
    refine Submodule.sum_mem _ fun π _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases nodeWords_cases (μ := μ) (take_or_drop (gradientOrders π) k) c d with h1 | ⟨L, p, h0, h1, -, h2⟩
    · rw [h1]
      exact zero_mem _
    · rw [h2]
      change toMesons (types a) (.inr f) (withParameter x (wordsClass Γ μ 0 L ⊗ₜ[ℂ] p)) =
        withParameter x (substitution F f (wordsClass Γ μ 0 L ⊗ₜ[ℂ] p))
      let n (w : List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H)) : ℕ :=
        w.countP fun j => @decide ((types a).src j.1 = .inr f) (Classical.propDecidable _)
      have h3 (w) (hw : w ∈ L) : n w = 0 := by
        obtain ⟨γ, u, -, rfl⟩ := h1 w hw
        rw [List.countP_eq_zero]
        simp [cotangentTypes, fieldTypes]
      have h4 : (L.map n).sum = 0 := List.sum_eq_zero fun k hk => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
        exact h3 w hw
      rw [withParameter_tmul, toMesons_words L h0 (fun w hw => ?_) (fun w hw => (h3 w hw).trans_le zero_le_one),
        substitution_tmul, withParameter_tmul, h4, Coeff.loop_zero, one_mul, Coeff.specialize_tmul]
      obtain ⟨γ, u, hu, rfl⟩ := h1 w hw
      exact closed_ghosts a γ hu
  have h2 : anomaly a (H := H) ∈ S := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (sub_mem ?_ ?_))
    · exact Submodule.sum_mem _ fun γ _ => h1 _ _ _
    · exact Submodule.sum_mem _ fun i _ => h1 _ _ _
  exact h2

variable [Fintype Γ] [Fintype μ] (f : F) (hH : 0 < H)
  {W : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ} (hW : W ∈ potentials a H 0) {x : R}
  (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **The vector field with quarks.** If there is one index of the flavour type `f`, the coupling and the vector field
are the images under the map to mesons. The anomaly is the same with `ħ` in place of `ν_f`. -/
theorem quiver_mesons : (mesonEta (by omega) (free_compatible H 0) (types_opposite a H 0)
    ((coupling a P hH hW hx he).mesons (.inr f))).val =
      withParameter (x ^ (H + 1)) (substitution F f (anomaly a)) := by
  rw [mesonEta_mesons, ← toMesons_anomaly, ← quiver_eta a hH hW hx he]
  rfl

/-- **The criterion with quarks** is the same as without the restriction to one index of the type `f`. -/
theorem quiver_mesons_iff [Fintype F] (h0 : x ^ (H + 1) ≠ 0) :
    mesonEta (by omega) (free_compatible H 0) (types_opposite a H 0) ((coupling a P hH hW hx he).mesons (.inr f)) = 0 ↔
      Balanced a (H + 1) := by
  constructor
  · intro h
    refine (trace_iff_one f (Nat.succ_pos H)).mp fun I _ τ hτ => traces_of_value a hH hW hx he h0 ?_
    rw [← mesonValue_toMesons (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber 1) hτ (Subtype.property _)]
    rw [mesonEta_mesons] at h
    exact (congrArg (mesonValue _ _ _ _ _) (congrArg Subtype.val h)).trans (map_zero _)
  · intro h
    rw [mesonEta_mesons, quiver_zero hH hW hx he h, map_zero]

/-- **Gauge theory of `𝔤𝔩_N` on `ℂ` with quarks, for all `N` at once.** There are `|μ'|` matter fields in the adjoint
and `|φ|` in the fundamental representation. The vector field at the coupling with mesons is
`(1 - |μ'|) ([∂c c] ⊗ ν - [∂c] [c]) ⊗ x² - ½ |φ| [∂c c] ⊗ ħ x²`. -/
theorem quarks_uniform (μ' φ : Type) [Fintype μ'] [Fintype φ]
    {W : Classes (free Unit (μ' ⊕ φ) 1 0).odd 1 ⊗[ℂ] MvPolynomial (Option (Unit ⊕ Unit)) ℂ}
    (hW : W ∈ potentials (adjointsAndQuarks μ' φ) 1 0) :
    (mesonEta one_pos (free_compatible 1 0) (types_opposite (adjointsAndQuarks μ' φ) 1 0)
      ((coupling (adjointsAndQuarks μ' φ) P one_pos hW hx he).mesons (.inr ()))).val =
        withParameter (x ^ 2) ((1 - Fintype.card μ' : ℂ) •
          (single Unit Unit (μ' ⊕ φ) (.inl ()) ⊗ₜ[ℂ] MvPolynomial.X (some (.inl ())) -
            double Unit Unit (μ' ⊕ φ) (.inl ()) (.inl ()) ⊗ₜ[ℂ] 1) -
              (Fintype.card φ / 2 : ℂ) • single Unit Unit (μ' ⊕ φ) (.inl ()) ⊗ₜ[ℂ] MvPolynomial.X none) := by
  rw [quiver_mesons, anomaly_quarks]
  simp only [map_sub, map_smul, substitution_tmul, map_one, Coeff.folding, MvPolynomial.aeval_X, Option.elim]
  simp

end HTProof.Uniform.Quiver
end
