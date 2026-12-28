module

public import HTProof.Fields.EtaMarked
public import HTProof.Fields.InsertionRectangle

/-!
# Evaluating the two Taylor series in the odd extension

Layer D, statement D1. The coefficient extracted from the actual
substitution equals that of the double sum over independent tuples.
This comparison does not use the vanishing of the double sum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul TensorProduct OddExtension Taylor
open scoped Classical

variable {ι R S β γ : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {H T n : ℕ} (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

theorem matchCoeff_map (φ : R →ₐ[ℂ] S) (x : Fin (n+1) → JetWord ι H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (s : G.MatchTerm x) :
    φ (G.matchCoeff x t r h s) = G.matchCoeff x t (φ ∘ r) (φ h) s := by
  rw [matchCoeff,matchCoeff,matchWeight,matchWeight,map_smul,map_mul,map_pow,collect_map]

theorem taggedTerm (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
    (k : ℕ) (e : Fin (k+1) → β) (s : γ) :
    G.derivativeTerm hd h τ X v c Y u r k (tagged e s) =
      (rightCoeff R).lTensor _ (G.markInput hd (includeBase τ h) (theta R)
        (X ∘ e) (v ∘ e) ((includeBase τ ∘ c) ∘ e) (Y s) (u s) (includeBase τ (r s))) := by
  rw [derivativeTerm,tagged,final_comp,final_comp,final_comp]
  rfl

theorem marked_match (k : ℕ) (e : Fin (k+1) → β) (j : Fin (b-2))
    (g : Fin (j.val+2) → β) (s : G.MatchTerm (X ∘ g)) :
    G.markedTerm hd h τ X v c b k e ⟨j,g,s⟩ =
      (Nat.factorial (j.val+2) : ℂ)⁻¹ • (rightCoeff R).lTensor _
        (G.markInput hd (includeBase τ h) (theta R)
          (X ∘ e) (v ∘ e) ((includeBase τ ∘ c) ∘ e)
          (G.matchWord (X ∘ g) s) (∑ i, (v ∘ g) i)
          (G.matchCoeff (X ∘ g) (v ∘ g) ((includeBase τ ∘ c) ∘ g) (includeBase τ h) s)) := by
  rw [markedTerm,taggedTerm,etaCoeff,map_smul,matchCoeff_map,markInput_smul,map_smul]
  rfl

variable [Fintype β]

theorem marked_inner (k : ℕ) (e : Fin (k+1) → β) :
    ∑ s : G.EtaIndex X b, G.markedTerm hd h τ X v c b k e s =
      ∑ j ∈ Finset.range (b-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
        (rightCoeff R).lTensor _
          (∑ g, G.thetaFamily hd h τ X v c (k+1) (j+2) e g) := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [thetaFamily,nested,wordInsertion,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => G.marked_match hd h τ X v c b k e j g s

theorem etaSquare_rectangle (hG : G.fields.Compatible) (hh : ∀ x, Commute h x)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)
    (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i)) :
    G.etaSquare hd h τ X v c b (b+1) =
      (rightCoeff R).lTensor _ (∑ i ∈ Finset.range (b-1), ∑ j ∈ Finset.range (b-2),
        weight (G.thetaFamily hd h τ X v c) (i+1) (j+2)) := by
  rw [G.etaSquare_marked hd h τ X v c b hG hh hp ht hr,show b+1-2 = b-1 by omega,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [marked_inner]
  rw [Finset.sum_comm,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight,Taylor.total,map_smul,map_smul,map_sum,← Finset.smul_sum]

end HTProof.Pairing.Operator.PairingData
end
