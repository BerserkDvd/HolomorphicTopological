module

public import HTProof.Fields.JetWord
public import HTProof.Fields.GradedCoupling

/-!
# Evaluating eta on a finite sum of homogeneous words

Layer F, statement F2. Each term has its own word length, parameter
degree and coefficient. In arity n take all ordered n-tuples, with
repetition, and divide by n!. The nilpotence exponent gives a
finite sum. Its value is independent of the chosen exponent and
of the indexing of the terms. EtaDescent shows that it depends only on
the interaction with coefficients, in `In ⊗ R`, which the sum presents.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul TensorProduct JetWord
open scoped Classical

variable {ι R S β γ : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {H T n : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R)

def wordBracket : In G.odd H ⊗[ℂ] R :=
  G.gradedBracket (degree G.odd ∘ x) t r h (monotone_owner x) hd
    (inputWord G.odd (JetWord.owner x) (JetWord.labels x) (tensorJets (JetWord.jets x)))

theorem wordBracket_map (φ : R →ₐ[ℂ] S) :
    φ.toLinearMap.lTensor _ (G.wordBracket hd x t r h) =
      G.wordBracket hd x t (φ ∘ r) (φ h) :=
  G.gradedBracket_map _ _ _ _ _ _ φ _

theorem wordBracket_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hr : ∀ i, r i ∈ I)
    (hn : b ≤ n+1) : G.wordBracket hd x t r h = 0 := by
  rw [wordBracket,gradedBracket_cutoff _ _ _ _ _ _ _ hb hr hn,LinearMap.zero_apply]

variable [Fintype β] [Fintype γ] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)

/-- The coefficient of order k+2, including the Taylor factorial. -/
def etaOrder (k : ℕ) : In G.odd H ⊗[ℂ] R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → β, G.wordBracket hd (X ∘ e) (v ∘ e) (c ∘ e) h

/-- Include precisely the arities 2 ≤ n < b. -/
def finiteEta (b : ℕ) : In G.odd H ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (b-2), G.etaOrder hd h X v c k

theorem etaOrder_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hc : ∀ i, c i ∈ I)
    (k : ℕ) (hk : b ≤ k+2) : G.etaOrder hd h X v c k = 0 := by
  rw [etaOrder,Finset.sum_eq_zero,smul_zero]
  exact fun e _ => G.wordBracket_cutoff hd _ _ _ _ hb (fun i => hc (e i)) hk

theorem finiteEta_stable {I : Ideal R} {b m : ℕ} (hb : I^b = ⊥) (hc : ∀ i, c i ∈ I)
    (hm : b ≤ m) : G.finiteEta hd h X v c b = G.finiteEta hd h X v c m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact G.etaOrder_cutoff hd h X v c hb hc k (by omega)

theorem finiteEta_independent {I : Ideal R} {b m : ℕ} (hb : I^b = ⊥) (hm : I^m = ⊥)
    (hc : ∀ i, c i ∈ I) : G.finiteEta hd h X v c b = G.finiteEta hd h X v c m := by
  rcases le_total b m with hle | hle
  · exact G.finiteEta_stable hd h X v c hb hc hle
  · exact (G.finiteEta_stable hd h X v c hm hc hle).symm

theorem finiteEta_map (b : ℕ) (φ : R →ₐ[ℂ] S) :
    φ.toLinearMap.lTensor _ (G.finiteEta hd h X v c b) =
      G.finiteEta hd (φ h) X v (φ ∘ c) b := by
  simp only [finiteEta,etaOrder,map_sum,map_smul,wordBracket_map]
  rfl

theorem finiteEta_natural (φ : R →ₐ[ℂ] S) {I : Ideal R} {J : Ideal S} {b m : ℕ}
    (hb : I^b = ⊥) (hm : J^m = ⊥) (hc : ∀ i, c i ∈ I)
    (hφ : ∀ x ∈ I, φ x ∈ J) :
    φ.toLinearMap.lTensor _ (G.finiteEta hd h X v c b) =
      G.finiteEta hd (φ h) X v (φ ∘ c) m := by
  rw [G.finiteEta_stable hd h X v c hb hc (le_max_left b m),finiteEta_map]
  exact (G.finiteEta_stable hd (φ h) X v (φ ∘ c) hm
    (fun i => hφ _ (hc i)) (le_max_right b m)).symm

theorem finiteEta_reindex (b : ℕ) (ρ : γ ≃ β) :
    G.finiteEta hd h (X ∘ ρ) (v ∘ ρ) (c ∘ ρ) b = G.finiteEta hd h X v c b := by
  unfold finiteEta etaOrder
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) ρ) _ _ fun e => rfl

end HTProof.Pairing.Operator.PairingData
end
