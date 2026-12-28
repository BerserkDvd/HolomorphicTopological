module

public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Fields.VertexCount
public import HTProof.Fields.WickAction
public import HTProof.Fields.WordFamily

/-!
# Words with unpaired letters

Layer F, for statement D12 of `SPEC.md`. A letter is unpaired if its pairing with every letter is
zero (`Unpaired`). In the theory on a defect the letters of the bulk fields are unpaired. A
connected graph with at least two vertices gives zero if all letters at one of the vertices are
unpaired (`connectedTerm_unpaired`, and `wordBracket_unpaired` in `PlaneWaveBulk.lean`). Let every
word of a family have a coefficient in the nilpotent ideal of the parameters or only unpaired
letters. Then the sums over the graphs of the family are finite: they do not depend on the bound for
the number of vertices, if it is large enough (`Family.weightedExpansion_stable`,
`Family.finiteEta_stable`). The eta function of the family has coefficients in the ideal
(`Family.finiteEta_mem`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T n : ℕ}

/-- A connected graph with at least two vertices gives zero if all letters at one vertex are
unpaired. -/
theorem Operator.PairingData.connectedTerm_unpaired (G : PairingData ι H T)
    {x : Fin (n+1) → JetWord ι H} {v : Fin (n+1)} (hv : ∀ j, Unpaired G ((x v).label j))
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) (φ : TestField G.odd H T σ J) (hn : 0 < n)
    (p : Matching (JetWord.owner x)) : G.connectedTerm φ h x t r p = 0 := by
  unfold connectedTerm
  split
  · rename_i hp
    have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨z, hz⟩ := exists_ne v
    obtain ⟨e, he, i, hi, hw⟩ := exists_paired p hp.1 hz.symm
    rw [wickFactor, Finset.prod_eq_zero he ((G.unpaired_owner hv hw).coeff_eq_zero e hi), mul_zero,
      zero_smul]
  · rfl

namespace Family

variable (G : PairingData ι H T) {P : Parameters R} (f : Family ι H R) (h : R)
  (hf : ∀ i, f.coeff i ∈ P.ideal ∨ ∀ j, Unpaired G ((f.word i).label j)) {M N : ℕ}

include hf

theorem small_or_unpaired (e : Fin n → f.Index) : (∀ i, (f.coeff ∘ e) i ∈ P.ideal) ∨
    ∃ i, ∀ j, Unpaired G (((f.word ∘ e) i).label j) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  push Not at h
  exact h.imp fun i => (hf (e i)).resolve_left

/-- **The sum over connected graphs does not depend on the bound `N`** for the number of vertices,
for `N ≥ P.bound`, if every word of the family has a small coefficient or only unpaired letters. -/
theorem weightedExpansion_stable (φ : TestField G.odd H T σ J) (s : ℕ → ℂ) (hM : P.bound ≤ M)
    (hN : M ≤ N) : G.weightedExpansion φ h f.word f.parity f.coeff s N =
      G.weightedExpansion φ h f.word f.parity f.coeff s M := by
  refine congrArg (_ + ·) (Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hN 2))
    fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero, smul_zero]
  refine fun e _ => Finset.sum_eq_zero fun p _ => ?_
  rcases small_or_unpaired G f hf e with hc | ⟨i, hi⟩
  · rw [G.connectedTerm_cutoff φ h _ _ _ P.nil hc (by omega), smul_zero]
  · rw [G.connectedTerm_unpaired hi _ _ h φ (Nat.succ_pos k), smul_zero]

variable (hd : 0 < H+T)

/-- The eta function of the family does not depend on the bound `N` either. -/
theorem finiteEta_stable (hM : P.bound ≤ M) (hN : M ≤ N) :
    G.finiteEta hd h f.word f.parity f.coeff N = G.finiteEta hd h f.word f.parity f.coeff M := by
  refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hN 2)) fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [PairingData.etaOrder, Finset.sum_eq_zero, smul_zero]
  intro e _
  rcases small_or_unpaired G f hf e with hc | ⟨i, hi⟩
  · exact G.wordBracket_cutoff hd _ _ _ _ P.nil hc (by omega)
  · exact G.wordBracket_unpaired hi _ _ h hd

/-- **The eta function of the family has small coefficients** and the opposite parity. -/
theorem finiteEta_mem (h1 : f.Homogeneous G P (H+T)) (he : P.parity h = h) (N : ℕ) :
    G.finiteEta hd h f.word f.parity f.coeff N ∈ couplings P.parity G.odd H P.ideal (H+T+1) := by
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  rcases small_or_unpaired G f hf e with hc | ⟨i, hi⟩
  · rw [PairingData.wordBracket, ← JetWord.count_owner]
    refine couplings_mono _ _ _ _ (Ideal.pow_le_self (Nat.succ_ne_zero _))
      (G.gradedBracket_mem P.parity P.ideal _ _ _ h hd _ _ ?_ hc he fun i => (h1 (e i)).2)
    rw [JetWord.count_owner]
    exact fun i => (h1 (e i)).1
  · rw [G.wordBracket_unpaired hi _ _ h hd]
    exact Submodule.zero_mem _

end Family
end HTProof.Pairing
end
