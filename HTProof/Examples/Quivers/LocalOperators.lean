module

public import HTProof.Examples.Quivers.Values
public import HTProof.Uniform.LoopNumbers

/-!
# Local operators of quiver gauge theories

The example for statement M4 (c) of `SPEC.md`, section 8. Let the superpotential of a quiver gauge theory be a sum of
closed paths with complex coefficients. Then the coupling is a sum of single traces (`coupling_single`), and the results
of `Uniform/LoopNumbers.lean` hold. On `ℂ²` these are the holomorphic twists of gauge theories with `N = 1`
supersymmetry in four dimensions, as in Budzik–Gaiotto–Kulp–Williams–Wu–Yu,
arXiv:2306.01039.

* `quiver_loops`: in the part with `l` loops of the differential of a product of `b₀` traces there are only products of
  `b` traces with `h` factors `ν` and a factor `(ħ²)^k` for which `2 k + b + h = b₀ + l`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open scoped Classical

variable {Γ F μ : Type} [Fintype Γ] [Fintype μ] {H T : ℕ} (a : Types μ (Γ ⊕ F))

variable (H T) in
/-- **The superpotentials with one trace in each term**: the combinations of closed paths of arrows with complex
coefficients. They exist only for even `H + T`. -/
def singlePotentials : Submodule ℂ (Classes (free Γ μ H T).odd H) :=
  Submodule.span ℂ {y | Even (H + T) ∧ ∃ w : List μ, a.IsClosed w ∧ y = wordsClass Γ μ T [w.map fieldLetter]}

omit [Fintype Γ] [Fintype μ] in
/-- They are superpotentials. -/
theorem singlePotentials_mem {W : Classes (free Γ μ H T).odd H} (hW : W ∈ singlePotentials H T a) :
    W ⊗ₜ[ℂ] (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) ∈ potentials a H T := by
  induction hW using Submodule.span_induction with
  | zero => rw [zero_tmul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_tmul]; exact add_mem hu hv
  | smul z u _ hu => rw [← smul_tmul']; exact Submodule.smul_mem _ z hu
  | mem u hu =>
    obtain ⟨hH, w, h1, rfl⟩ := hu
    exact Submodule.subset_span ⟨hH, [w], 1, List.cons_ne_nil _ _, by simpa using h1, rfl⟩

/-- **The coupling is a sum of single traces.** -/
theorem coupling_single (hd : 0 < H + T) {W : Classes (free Γ μ H T).odd H} (hW : W ∈ singlePotentials H T a) :
    gaugeTerms a T + W ∈ singleTraces (types a) H (free Γ μ H T).odd (H + T) := by
  refine add_mem (gaugeTerms_mem a hd fun w h1 h2 _ => Submodule.subset_span ⟨w, h1, h2, rfl⟩) ?_
  refine Submodule.span_le.mpr ?_ hW
  rintro _ ⟨hH, w, ⟨h1, c, h2⟩, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨by simpa using h1, c, path_fields a h2⟩, by
    rw [deg_fields, pow_zero, hH.neg_one_pow], rfl⟩

/-- **The differential of a quiver gauge theory at a given number of loops.** Let `W` be a sum of closed paths of arrows
with complex coefficients, and let `O` be a product of closed words in the fields and their derivatives. Then the
differential of `O` is the finite sum over the numbers `l` of loops of `x^((H + T - 1) l + 1) Q_l`. Here `Q_l` is a
combination of products of `b` closed words with coefficients `(ħ²)^k ν_(c_1) ⋯ ν_(c_h)` for which `2 k + b + h` is the
number of the words of `O` plus `l`. -/
theorem quiver_loops (hd : 0 < H + T) {W : Classes (free Γ μ H T).odd H} (hW : W ∈ singlePotentials H T a)
    (O : TraceWord (types a) H) : ∃ Q : ℕ → Words (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ,
      (∀ l, Q l ∈ eulerTerms (types a) H (free Γ μ H T).odd (O.words + l)) ∧
        ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x),
          ∀ᶠ M in Filter.atTop, localDifferential hd (free_compatible H T) (types_opposite a H T)
            (coupling a P hd (singlePotentials_mem a hW) hx he) (O.operator (free Γ μ H T).odd) =
              ∑ l ∈ Finset.range M, withParameter (x ^ ((H + T - 1) * l + 1)) (Q l) := by
  obtain ⟨Q, h1, h2⟩ := localDifferential_traces hd (free_compatible H T) (types_opposite a H T)
    (coupling_single a hd hW) O
  exact ⟨Q, h1, fun P x hx he => h2 P hx he _ (congrArg (withParameter x) (add_tmul _ _ _).symm)⟩

end HTProof.Uniform.Quiver
end
