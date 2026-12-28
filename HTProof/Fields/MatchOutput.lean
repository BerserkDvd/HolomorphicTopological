module

public import HTProof.Fields.TensorMonomials
public import HTProof.Fields.OrderedOutput
public import HTProof.Fields.EtaTarget

/-!
# A presentation of a single bracket

Layers F and D, statements F2 and D1. Retain the matching and the
monomial of its output as indices. Discard zero output classes
before assigning degrees. Every remaining monomial has positive
word length, with labels in the inherited order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct LoopPolynomial JetWord
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n H T : ℕ} (G : PairingData ι H T)
  (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R)

def activeMatches : Finset (Matching (JetWord.owner x)) :=
  Finset.univ.filter fun p => G.output (labels x) 1 p (tensorJets (jets x)) ≠ 0

theorem active_iff (p : Matching (JetWord.owner x)) :
    p ∈ G.activeMatches x ↔ G.output (labels x) 1 p (tensorJets (jets x)) ≠ 0 := by
  simp [activeMatches]

theorem active_pos (p : G.activeMatches x) : 0 < (unused p.val).card := by
  have hn := (G.active_iff x p.val).mp p.prop
  unfold output at hn
  split at hn
  · rename_i hp
    exact Finset.card_pos.mpr hp.2.2
  · exact (hn rfl).elim

def activePolynomial (p : G.activeMatches x) :=
  G.outputPolynomial (labels x) p.val (tensorJets (jets x))

abbrev MatchTerm := (p : G.activeMatches x) × ↥(G.activePolynomial x p).support

def matchWord (s : G.MatchTerm x) : JetWord ι H where
  len := (unused s.1.val).card
  pos := G.active_pos x s.1
  label := labels x ∘ freeLabel s.1.val
  jet := separate s.2.val

def matchWeight (p : Matching (JetWord.owner x)) : R :=
  h ^ loops (n+1) p.val.card * collect (degree G.odd ∘ x) t r Finset.univ

def matchCoeff (s : G.MatchTerm x) : R :=
  (G.activePolynomial x s.1).coeff s.2.val • G.matchWeight x t r h s.1.val

theorem match_sum (p : G.activeMatches x) :
    ∑ m : (G.activePolynomial x p).support,
      G.realizeClass (G.matchWord x ⟨p,m⟩).label
        (jetClass _ _ (tensorJets (G.matchWord x ⟨p,m⟩).jet)) ⊗ₜ[ℂ] G.matchCoeff x t r h ⟨p,m⟩ =
    (G.realizeClass (labels x ∘ freeLabel p.val)).rTensor R
      (G.gradedOutput (degree G.odd ∘ x) t r (labels x) h p.val (tensorJets (jets x))) := by
  rw [gradedOutput,loopOutput,times_tmul,LinearMap.rTensor_tmul,
    ← G.outputPolynomial_class,← separate_sum (G.outputPolynomial (labels x) p.val
      (tensorJets (jets x))),map_sum,map_sum,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,TensorProduct.smul_tmul]
  rfl

theorem present_bracket (hd : 0 < H+T) :
    G.present (G.matchWord x) (G.matchCoeff x t r h) = G.wordBracket hd x t r h := by
  rw [present,wordBracket,gradedBracket_word,Fintype.sum_sigma]
  simp_rw [G.match_sum x t r h]
  rw [Finset.sum_coe_sort (G.activeMatches x) (fun p =>
    (G.realizeClass (labels x ∘ freeLabel p)).rTensor R
      (G.gradedOutput (degree G.odd ∘ x) t r (labels x) h p (tensorJets (jets x))))]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
  rw [G.active_iff] at hp
  simp [gradedOutput,loopOutput,not_not.mp hp]

theorem match_parity (hd : 0 < H+T) (hp : TotalParity (degree G.odd ∘ x) t (H+T))
    (s : G.MatchTerm x) :
    (-1 : ℂ)^(degree G.odd (G.matchWord x s) + ∑ i, t i) = (-1 : ℂ)^(H+T+1) :=
  G.output_parity (labels x) t hd s.1.val (tensorJets (jets x))
    (by rw [count_owner]; exact hp) ((G.active_iff x _).mp s.1.prop)

theorem match_mem {I : Ideal R} (hr : ∀ i, r i ∈ I) (s : G.MatchTerm x) :
    G.matchCoeff x t r h s ∈ I^(n+1) := by
  rw [matchCoeff,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (collect_mem _ _ _ hr))

theorem match_reflect (τ : R →ₐ[ℂ] R) (he : τ h = h)
    (ht : ∀ i, τ (r i) = (-1 : ℂ)^t i • r i) (s : G.MatchTerm x) :
    τ (G.matchCoeff x t r h s) = (-1 : ℂ)^(∑ i, t i) • G.matchCoeff x t r h s := by
  rw [matchCoeff,matchWeight,map_smul,map_mul,map_pow,he,reflect_collect _ _ _ _ ht,
    mul_smul_comm,smul_comm]

end HTProof.Pairing.Operator.PairingData
end
