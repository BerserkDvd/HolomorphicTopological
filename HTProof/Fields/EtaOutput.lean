module

public import HTProof.Fields.MatchOutput

/-!
# Presenting eta for another Taylor expansion

Layers F and D, statements F2 and D1. Enumerate the arity, ordered
tuple of original terms, matching and free jet monomial. The new
coefficient includes the inner Taylor factorial. Its degree counts
the original parameter degrees with multiplicities.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul TensorProduct
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)
  (hd : 0 < H+T) (h : R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

abbrev EtaIndex :=
  (k : Fin (b-2)) × (e : Fin (k.val+2) → β) × G.MatchTerm (X ∘ e)

def etaWord (s : G.EtaIndex X b) := G.matchWord (X ∘ s.2.1) s.2.2

def etaDegree (s : G.EtaIndex X b) := ∑ i, v (s.2.1 i)

def etaCoeff (s : G.EtaIndex X b) :=
  (Nat.factorial (s.1.val+2) : ℂ)⁻¹ •
    G.matchCoeff (X ∘ s.2.1) (v ∘ s.2.1) (c ∘ s.2.1) h s.2.2

theorem etaWord_parity (hd : 0 < H+T)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (s : G.EtaIndex X b) :
    (-1 : ℂ)^(degree G.odd (G.etaWord X b s) + G.etaDegree X v b s) = (-1 : ℂ)^(H+T+1) :=
  G.match_parity (X ∘ s.2.1) (v ∘ s.2.1) hd (fun i => hp (s.2.1 i)) s.2.2

theorem etaCoeff_reflect (τ : R →ₐ[ℂ] R) (he : τ h = h)
    (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i) (s : G.EtaIndex X b) :
    τ (G.etaCoeff h X v c b s) = (-1 : ℂ)^G.etaDegree X v b s • G.etaCoeff h X v c b s := by
  rw [etaCoeff,map_smul,G.match_reflect _ (v ∘ s.2.1) (c ∘ s.2.1) h τ he
    (fun i => ht (s.2.1 i)),smul_comm]
  rfl

theorem etaCoeff_order {I : Ideal R} (hc : ∀ i, c i ∈ I) (s : G.EtaIndex X b) :
    G.etaCoeff h X v c b s ∈ I^(s.1.val+2) := by
  rw [etaCoeff,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (G.match_mem _ _ _ _ (fun i => hc (s.2.1 i)) s.2.2)

theorem etaCoeff_mem {I : Ideal R} (hc : ∀ i, c i ∈ I) (s : G.EtaIndex X b) :
    G.etaCoeff h X v c b s ∈ I^2 :=
  Ideal.pow_le_pow_right (Nat.le_add_left 2 _) (G.etaCoeff_order h X v c b hc s)

variable [Fintype β]

theorem present_eta :
    G.present (G.etaWord X b) (G.etaCoeff h X v c b) = G.finiteEta hd h X v c b := by
  rw [present,finiteEta,← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma,etaOrder,Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← G.present_bracket,present,Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => TensorProduct.tmul_smul _ _ _

end HTProof.Pairing.Operator.PairingData
end
