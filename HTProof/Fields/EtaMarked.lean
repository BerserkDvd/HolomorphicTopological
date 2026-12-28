module

public import HTProof.Fields.SingleMark
public import HTProof.Fields.ShiftedSymmetry

/-!
# The marked slot of eta applied twice

Layer D, statement D1. Move the unique marked input to the last
position in the actual substitution. Summing all positions changes
the outer denominator from (n+1)! to n!, with n ordinary inputs.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct OddExtension
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

def markedTerm (k : ℕ) (e : Fin (k+1) → β) (s : G.EtaIndex X b) :=
  G.derivativeTerm hd h τ X v c (G.etaWord X b) (G.etaDegree X v b) (G.etaCoeff h X v c b)
    k (tagged e s)

variable (hG : G.fields.Compatible) (hh : ∀ x, Commute h x)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)
  (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))

omit [Fintype β] in
include hG hh hp ht hr in
theorem derivativeTerm_markAt (k : ℕ) (i : Fin (k+2)) (e : Fin (k+1) → β)
    (s : G.EtaIndex X b) :
    G.derivativeTerm hd h τ X v c (G.etaWord X b) (G.etaDegree X v b)
      (G.etaCoeff h X v c b) k (markAt i e s) = G.markedTerm hd h τ X v c b k e s := by
  let z := tagged e s
  have he := G.wordBracket_permute hd (includeBase τ h) (Sum.elim X (G.etaWord X b) ∘ z)
    (shiftedDegree v (G.etaDegree X v b) ∘ z)
    (G.shiftedCoeff τ X c (G.etaWord X b) (G.etaCoeff h X v c b) ∘ z)
    (Equiv.swap i (Fin.last _)) hG (fun j => G.shifted_parity hd X v b hp (z j))
    (fun j l => G.shifted_commutes τ h X v c b hh ht hr (z j) (z l))
  exact congrArg ((rightCoeff R).lTensor _) he

private theorem cancel_slots {M : Type} [AddCommGroup M] [Module ℂ M] (n : ℕ) (x : M) :
    (Nat.factorial (n+1) : ℂ)⁻¹ • (∑ _ : Fin (n+1), x) = (Nat.factorial n : ℂ)⁻¹ • x := by
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,← smul_smul,inv_smul_smul₀ hn]

include hG hh hp ht hr in
theorem etaSquare_marked (m : ℕ) :
    G.etaSquare hd h τ X v c b m =
      ∑ k ∈ Finset.range (m-2), (Nat.factorial (k+1) : ℂ)⁻¹ •
        ∑ e : Fin (k+1) → β, ∑ s : G.EtaIndex X b, G.markedTerm hd h τ X v c b k e s := by
  rw [etaSquare_eq,firstVariation]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_single_mark]
  simp_rw [G.derivativeTerm_markAt hd h τ X v c b hG hh hp ht hr]
  exact cancel_slots (k+1) _

end HTProof.Pairing.Operator.PairingData
end
