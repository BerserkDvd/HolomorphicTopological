module

public import HTProof.Fields.LastBracket
public import HTProof.Fields.TupleSums

/-!
# Equality of Taylor orders for two presentations

Layer F, statement F2. Permutation of whole inputs transports the
last-slot extension to any slot. The same argument applies inside
the odd extension, even though its ambient matrix ring is larger
than the graded-commutative algebra of admissible parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct Function
open scoped Classical

variable {ι R α β γ : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h : R)

theorem swap_last_update (x : Fin (n+1) → α) (i : Fin (n+1)) (a : α) :
    update x i a ∘ (Equiv.swap i (Fin.last n)).symm =
      finalWord (Fin.init (x ∘ (Equiv.swap i (Fin.last n)).symm)) a := by
  let σ := (Equiv.swap i (Fin.last n)).symm
  have hs : σ (Fin.last n) = i := by simp [σ]
  funext j
  induction j using Fin.lastCases with
  | last => simp [finalWord]
  | cast j =>
    have ne : σ j.castSucc ≠ i := hs ▸ σ.injective.ne (Fin.castSucc_ne_last j)
    rw [Function.comp_apply,update_of_ne ne,finalWord,Fin.snoc_castSucc]
    rfl

variable (X : α → JetWord ι H) (v : α → ℕ) (c : α → R)
  (hG : G.fields.Compatible)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))

include hG hp hr

theorem bracket_slot (x : Fin (n+1) → α) (i : Fin (n+1)) :
    ∃ L : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] R, ∀ a,
      G.wordBracket hd (X ∘ update x i a) (v ∘ update x i a) (c ∘ update x i a) h =
        L (G.wordClass (X a) ⊗ₜ[ℂ] c a) := by
  let σ := Equiv.swap i (Fin.last n)
  let y := Fin.init (x ∘ σ.symm)
  refine ⟨G.lastBracket hd h (X ∘ y) (v ∘ y) (c ∘ y),fun a => ?_⟩
  rw [← G.wordBracket_permute hd h (X ∘ update x i a) (v ∘ update x i a)
    (c ∘ update x i a) σ hG (fun j => hp (update x i a j))
    (fun j k => hr (update x i a j) (update x i a k))]
  simp only [Function.comp_assoc,σ,swap_last_update,final_comp]
  exact (G.lastBracket_word hd h _ _ _ _ (v a) _).symm

theorem order_congr [Fintype β] [Fintype γ] (g : β → α) (f : γ → α)
    (he : G.present (X ∘ g) (c ∘ g) = G.present (X ∘ f) (c ∘ f)) (k : ℕ) :
    G.etaOrder hd h (X ∘ g) (v ∘ g) (c ∘ g) k =
      G.etaOrder hd h (X ∘ f) (v ∘ f) (c ∘ f) k := by
  unfold etaOrder
  congr 1
  exact sum_tuples_eq (fun i => G.wordClass (X i) ⊗ₜ[ℂ] c i) g f he
    (fun x : Fin (k+2) → α => G.wordBracket hd (X ∘ x) (v ∘ x) (c ∘ x) h)
    (G.bracket_slot hd h X v c hG hp hr)

end HTProof.Pairing.Operator.PairingData
end
