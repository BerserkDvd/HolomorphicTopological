module

public import HTProof.Fields.IntrinsicJetSlot

/-!
# Descent of a general two-colour jet operation in one vertex
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Koszul TensorProduct Lambda Graph Graph.Defect

/-- A two-colour jet operation with values in an arbitrary module.
Only total derivatives in allowed directions and adjacent exchanges
at the same vertex are needed for the two local quotients. -/
structure JetKernel {ι κ : Type} {h t r s : ℕ}
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (n : ℕ)
    (M : Type) [AddCommGroup M] [Module ℂ M] where
  symbol : ∀ (_D : Finset (Fin (n+1))) {l : ℕ},
    (Fin l → Fin (n+1)) → (Fin l → ι ⊕ κ) → Jets (Fin l) (h+r) →ₗ[ℂ] M
  total_zero : ∀ (D : Finset (Fin (n+1))) {l : ℕ} (w : Fin l → Fin (n+1))
    (a : Fin l → ι ⊕ κ) (v : Fin (n+1)) (j : Fin (h+r)), Allowed D h r (v,j) →
    ∀ U, symbol D w a (atInput w v j * U) = 0
  swap : ∀ (D : Finset (Fin (n+1))) {l : ℕ} (w : Fin l → Fin (n+1)), Monotone w →
    ∀ (a : Fin l → ι ⊕ κ) (y : Fin l → Single (h+r)) (i j : Fin l),
      i.val + 1 = j.val → w i = w j →
      symbol D w (a ∘ Equiv.swap i j) (tensorJets (y ∘ Equiv.swap i j)) =
        exchange (Sum.elim G.odd A.odd) (a i) (a j) • symbol D w a (tensorJets y)

namespace JetKernel
open Operator JetWord Koszul TensorProduct Lambda Function
variable {ι κ M : Type} [AddCommGroup M] [Module ℂ M] {n m k l h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (K : JetKernel G A n M)
variable (D : Finset (Fin (n+1)))
def value (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) :=
  K.symbol D (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))

variable (u : Fin k → Fin (n+1)) (v : Fin (n+1)) (w : Fin m → Fin (n+1))
  (a : Fin k → ι ⊕ κ) (c : Fin m → ι ⊕ κ)
  (x : Fin k → Single (h+r)) (z : Fin m → Single (h+r))
  (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v)

def window (y : Fin l → ι ⊕ κ) :=
  (K.symbol D (owners u v w l) (join a y c)).comp
    (fill (tensorJets x) (tensorJets z) l)

include hu hw in
theorem window_total (y : Fin l → ι ⊕ κ) (j : Fin (h+r))
    (hv : Allowed D h r (v,j)) (U : Jets (Fin l) (h+r)) :
    window K D u v w a c x z y (total j * U) = 0 := by
  have he := fill_total (tensorJets x) (tensorJets z) hu hw 0 j U
  simp only [Lambda.shifted,Pi.zero_apply,map_zero,add_zero] at he
  rw [window,LinearMap.comp_apply,he,K.total_zero _ _ _ _ _ hv]

/-- The dependence on the parity of the new word can be arbitrary. -/
def bulkAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (hv : v ∉ D) (f : ℕ → ℂ) :
    JetAction ι (h+r) M where
  act := fun y => f (oddPlaces G.odd y).card •
    window K D u v w a c x z (Sum.inl ∘ y)
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,window_total _ _ _ _ _ _ _ _ _ hu hw _ _
      (fun h => (hv h).elim),smul_zero]

def defectAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (f : ℕ → ℂ) :
    JetAction (Label ι κ r) h M where
  act := fun y => f (oddPlaces (theory G.odd A r).odd y).card •
    (window K D u v w a c x z (Prod.fst ∘ asJet ∘ y)).comp
      (Marked.liftJets h (asJet ∘ y))
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,LinearMap.comp_apply,Marked.lift_total,
      window_total _ _ _ _ _ _ _ _ _ hu hw _ _ (fun _ => j.isLt),smul_zero]

variable (hmono : ∀ l, Monotone (owners u v w l))

include hmono in
theorem window_swap (y : Fin l → ι ⊕ κ) (Y : Fin l → Single (h+r))
    (i j : Fin l) (hij : i.val+1 = j.val) :
    window K D u v w a c x z (y ∘ Equiv.swap i j) (tensorJets (Y ∘ Equiv.swap i j)) =
      exchange (Sum.elim G.odd A.odd) (y i) (y j) •
        window K D u v w a c x z y (tensorJets Y) := by
  simp only [window,LinearMap.comp_apply,fill_tensor,join_swap]
  rw [K.swap D _ (hmono _) _ _ _ _ (by simp [Lambda.pos,hij,Nat.add_assoc])
    (by simp [owners,join_pos]),join_pos,join_pos]

private theorem swap_card {τ : Type} (odd : τ → Bool) (y : Fin l → τ) (i j : Fin l) :
    (oddPlaces odd (y ∘ Equiv.swap i j)).card = (oddPlaces odd y).card := by
  simpa only [Equiv.symm_swap,Finset.card_map] using
    congrArg Finset.card (oddPlaces_move odd y (Equiv.swap i j))

include hmono in
theorem bulk_exchange (hv : v ∉ D) (f : ℕ → ℂ) :
    (bulkAction K D u v w a c x z hu hw hv f).Exchanges G.odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,bulkAction,LinearMap.smul_apply,swap_card]
  rw [smul_comm (exchange _ _ _)]
  exact congrArg (f (oddPlaces G.odd y).card • ·)
    (window_swap K D u v w a c x z hmono (Sum.inl ∘ y) Y i j hij)

private theorem asJet_odd (b : Label ι κ r) :
    Sum.elim G.odd A.odd (asJet b).1 = (theory G.odd A r).odd b := by
  rcases b with ⟨i,p⟩|i <;> rfl

include hmono in
theorem defect_exchange (f : ℕ → ℂ) :
    (defectAction K D u v w a c x z hu hw f).Exchanges (theory G.odd A r).odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,defectAction,LinearMap.smul_apply,swap_card,
    LinearMap.comp_apply,Marked.lift_tensor]
  rw [smul_comm (exchange _ _ _)]
  have H := window_swap K D u v w a c x z hmono (Prod.fst ∘ asJet ∘ y)
    (fun p => MvPolynomial.rename (Fin.castAdd r) (Y p) * Marked.normalMonomial h (asJet (y p)))
    i j hij
  have eq (b d : Label ι κ r) : exchange (Sum.elim G.odd A.odd) (asJet b).1 (asJet d).1 =
      exchange (theory G.odd A r).odd b d := by
    simp only [Operator.exchange,asJet_odd (G := G) (A := A)]
  rw [show exchange _ ((Prod.fst ∘ asJet ∘ y) i) ((Prod.fst ∘ asJet ∘ y) j) =
    _ from eq (y i) (y j)] at H
  exact congrArg (f (oddPlaces (theory G.odd A r).odd y).card • ·) H

end JetKernel

end HTProof.Pairing.Defect.Intrinsic
end
