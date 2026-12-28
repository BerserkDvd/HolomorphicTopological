module

public import HTProof.Fields.IntrinsicJetWindow

/-!
# Reduction of the two kinds of exchange to one ambient identity

The identity `Adjacent` concerns adjacent letters with the same owner in the zero-momentum Wick sum.
It carries neither input parameter products nor their Koszul signs. The normal monomial moves with
its letter.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Koszul TensorProduct Lambda
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R)

/-- The local exchange identity at a single arity. It is proved in `IntrinsicLambdaExchange.lean`.
-/
def Adjacent (n : ℕ) : Prop :=
  ∀ (D : Finset (Fin (n+1))) {l : ℕ} (w : Fin l → Fin (n+1)), Monotone w →
    ∀ (a : Fin l → ι ⊕ κ) (y : Fin l → Single (h+r)) (i j : Fin l),
      i.val + 1 = j.val → w i = w j →
      symbol G A χ hc ℏ D w (a ∘ Equiv.swap i j) (tensorJets (y ∘ Equiv.swap i j)) =
        exchange (Sum.elim G.odd A.odd) (a i) (a j) •
          symbol G A χ hc ℏ D w a (tensorJets y)

variable (D : Finset (Fin (n+1))) (u : Fin k → Fin (n+1)) (v : Fin (n+1))
  (w : Fin m → Fin (n+1)) (a : Fin k → ι ⊕ κ) (c : Fin m → ι ⊕ κ)
  (x : Fin k → Single (h+r)) (z : Fin m → Single (h+r))
  (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v)
  (hmono : ∀ l, Monotone (owners u v w l)) (he : Adjacent G A χ hc ℏ n)

include hmono he in
theorem window_swap (y : Fin l → ι ⊕ κ) (Y : Fin l → Single (h+r))
    (i j : Fin l) (hij : i.val+1 = j.val) :
    window G A χ hc ℏ D u v w a c x z (y ∘ Equiv.swap i j) (tensorJets (Y ∘ Equiv.swap i j)) =
      exchange (Sum.elim G.odd A.odd) (y i) (y j) •
        window G A χ hc ℏ D u v w a c x z y (tensorJets Y) := by
  simp only [window,LinearMap.comp_apply,fill_tensor,join_swap]
  rw [he D _ (hmono _) _ _ _ _ (by simp [Lambda.pos,hij,Nat.add_assoc])
    (by simp [owners,join_pos]),join_pos,join_pos]

private theorem swap_card {τ : Type} (odd : τ → Bool) (y : Fin l → τ) (i j : Fin l) :
    (oddPlaces odd (y ∘ Equiv.swap i j)).card = (oddPlaces odd y).card := by
  simpa only [Equiv.symm_swap,Finset.card_map] using
    congrArg Finset.card (oddPlaces_move odd y (Equiv.swap i j))

include hmono he in
theorem bulk_exchange (hv : v ∉ D) (f : ℕ → ℂ) :
    (bulkAction G A χ hc ℏ D u v w a c x z hu hw hv f).Exchanges G.odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,bulkAction,LinearMap.smul_apply,swap_card]
  rw [smul_comm (exchange _ _ _)]
  exact congrArg (f (oddPlaces G.odd y).card • ·)
    (window_swap G A χ hc ℏ D u v w a c x z hmono he (Sum.inl ∘ y) Y i j hij)

private theorem asJet_odd (b : Label ι κ r) :
    Sum.elim G.odd A.odd (asJet b).1 = (theory G.odd A r).odd b := by
  rcases b with ⟨i,p⟩|i <;> rfl

include hmono he in
theorem defect_exchange (f : ℕ → ℂ) :
    (defectAction G A χ hc ℏ D u v w a c x z hu hw f).Exchanges (theory G.odd A r).odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,defectAction,LinearMap.smul_apply,swap_card,
    LinearMap.comp_apply,Marked.lift_tensor]
  rw [smul_comm (exchange _ _ _)]
  have H := window_swap G A χ hc ℏ D u v w a c x z hmono he (Prod.fst ∘ asJet ∘ y)
    (fun p => MvPolynomial.rename (Fin.castAdd r) (Y p) * Marked.normalMonomial h (asJet (y p)))
    i j hij
  have eq (b d : Label ι κ r) : exchange (Sum.elim G.odd A.odd) (asJet b).1 (asJet d).1 =
      exchange (theory G.odd A r).odd b d := by
    simp only [exchange,asJet_odd G A]
  rw [show exchange _ ((Prod.fst ∘ asJet ∘ y) i) ((Prod.fst ∘ asJet ∘ y) j) =
    _ from eq (y i) (y j)] at H
  exact congrArg (f (oddPlaces (theory G.odd A r).odd y).card • ·) H

end HTProof.Pairing.Defect.Intrinsic.WordSum
end
