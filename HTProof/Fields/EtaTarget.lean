module

public import HTProof.Fields.CouplingSpace

/-!
# Eta increases the ideal filtration and shifts parity

Layer F, statement F2. A finite presentation is a sum of classes
of words tensored with homogeneous coefficients in I. Its arity-n
contribution to eta has coefficients in I^n. The input and the
output are interactions with coefficients, elements of `In ⊗ R`,
with no bound on the lengths of the words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct JetWord
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] [Fintype β] {H T : ℕ}

theorem couplings_mono (τ : R →ₐ[ℂ] R) (odd : ι → Bool) (H d : ℕ) {I J : Ideal R}
    (h : I ≤ J) : couplings τ odd H I d ≤ couplings τ odd H J d := by
  refine inf_le_inf ?_ le_rfl
  let ι' := Submodule.inclusion (Submodule.restrictScalars_mono ℂ h)
  have e : (I.restrictScalars ℂ).subtype = (J.restrictScalars ℂ).subtype.comp ι' := rfl
  rw [e,LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

namespace PairingData

variable (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (X : β → JetWord ι H)
  (v : β → ℕ) (c : β → R) (τ : R →ₐ[ℂ] R) (I : Ideal R)

/-- The element `∑ i, [X i] ⊗ c i` of `In ⊗ R`, for words `X i` with coefficients `c i`. -/
def present : In G.odd H ⊗[ℂ] R :=
  ∑ i, G.realizeClass (X i).label (jetClass _ _ (tensorJets (X i).jet)) ⊗ₜ[ℂ] c i

variable (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ I) (he : τ h = h) (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)

include hp hc ht in
theorem present_mem : G.present X c ∈ couplings τ G.odd H I (H+T) := by
  exact Submodule.sum_mem _ fun i _ => G.class_mem τ I _ _ _ _ (v i) (hc i) (ht i) (hp i)

include hp hc he ht in
theorem etaOrder_mem (k : ℕ) :
    G.etaOrder hd h X v c k ∈ couplings τ G.odd H (I^(k+2)) (H+T+1) := by
  rw [etaOrder]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  rw [wordBracket,← count_owner]
  refine G.gradedBracket_mem τ I _ _ _ h hd _ _ ?_ (fun i => hc (e i)) he (fun i => ht (e i))
  rw [count_owner]
  exact fun i => hp (e i)

include hp hc he ht in
theorem finiteEta_mem (b : ℕ) :
    G.finiteEta hd h X v c b ∈ couplings τ G.odd H (I^2) (H+T+1) := by
  exact Submodule.sum_mem _ fun k _ =>
    couplings_mono _ _ _ _ (Ideal.pow_le_pow_right (I := I) (Nat.le_add_left 2 k))
      (G.etaOrder_mem hd h X v c τ I hp hc he ht k)

end PairingData
end HTProof.Pairing.Operator
end
