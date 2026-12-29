module

public import HTProof.Fields.IntrinsicLambdaSurvivors

/-!
# Comparing the contractions of two mixed graphs

Layer F, for statement D8 of `SPEC.md`, section 7. Let `G` and `F` be two mixed graphs, that is,
connected graphs with vertices in the bulk and on the defect. Their edges are identified by a
bijection `e`, where the edges in the set `S` are reversed.

* `EdgeTest` says that the weights of the two graphs are equal up to numerical factors `c` and `c'`,
  for all derivatives of the edges. The weights are compared by their actions on test forms. For
  each derivative of a reversed edge there is a sign.
* `exterior_edges`: then the contractions of the two graphs at any external momenta are equal up to
  the same factors.
* `exterior_move`: the same if the remaining letters are also numbered in another order, with the
  Koszul sign of this change.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Marked
variable (odd : ι → Bool) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
  (hc : 0 < r+s) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (μ : Fin (n+1) → Lambda.Mom (h+r))
  (a : Fin k → ι ⊕ κ) (ρ : Fin k → Fin (n+1)) (hk : 0 < k)
  (G : Graph (n+1) m) (E : Finset (Fin m)) (hg : G.Connected) (had : E ⊆ G.edgeSet D)

variable (F : Graph (n+1) m') (J : Finset (Fin m')) (hf : F.Connected) (hJ : J ⊆ F.edgeSet D)
  (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (c c' : ℂ)

/-- The weights of the graphs `G` and `F`, with the defect edges `E` and `J`, are equal up to
numerical factors: `c'` times the weight of `F` is `c` times the weight of `G`, for all derivatives
`q` of the edges and all test forms `b`. The bijection `e` identifies the edges, and `S` is the set
of the reversed edges, which give a sign for each derivative. -/
def EdgeTest (h t r s : ℕ) (D : Finset (Fin (n+1)))
    (G : Graph (n+1) m) (E : Finset (Fin m)) (F : Graph (n+1) m') (J : Finset (Fin m'))
    (e : Fin m ≃ Fin m') (S : Finset (Fin m)) (c c' : ℂ) : Prop :=
  ∀ (q : List (Fin m × Fin (h+r))) (b : Probe (n+1) h t r s),
    (c' * reflectWord S q.get) * Graph.Defect.Intrinsic.localValue D F J
      (List.ofFn (Prod.map e id ∘ q.get)).get b =
    c * Graph.Defect.Intrinsic.localValue D G E q.get b

variable (ht : EdgeTest h t r s D G E F J e S c c')
include ht

/-- The comparison for given derivatives `q` of the edges and a polynomial `P` in the derivatives of
the remaining letters. -/
theorem edge_word (q : List (Fin m × Fin (h+r))) (P : Jets (Fin k) (h+r)) :
    (c' * reflectWord S q.get) • toClass odd A a hk μ
      (P * aeval (Defect.Momentum.source ρ μ) (symbol D F J hc hf hd hu hJ t
        (List.ofFn (Prod.map e id ∘ q.get)))) =
    c • toClass odd A a hk μ
      (P * aeval (Defect.Momentum.source ρ μ) (symbol D G E hc hg hd hu had t q)) := by
  rw [← map_smul,← map_smul,← mul_smul_comm,← mul_smul_comm,← map_smul,← map_smul]
  refine toClass_congr (s := s) odd A a hk ρ μ _ _ (fun b => ?_) P
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,symbol,symbol,
    ← Graph.Defect.Intrinsic.local_polynomial,← Graph.Defect.Intrinsic.local_polynomial]
  exact ht q b

/-- The contractions of the two graphs are equal up to the factors `c` and `c'`, for the same
remaining letters. -/
theorem exterior_edges (U : Jets (Letter m (Fin k)) (h+r)) :
    c' • exterior odd A D hc hd hu μ a ρ hk F J hf hJ
      (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
        (rename (Prod.map (swapEnds S) id) U)) =
    c • exterior odd A D hc hd hu μ a ρ hk G E hg had U := by
  have he : m = m' := by simpa using Fintype.card_congr e
  subst m'
  simp only [exterior,LinearMap.comp_apply,act,AlgHom.toLinearMap_apply,transport_differences]
  generalize differences m (Fin k) (h+r) U = Q
  induction Q using wordJet_induction with
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,map_add,smul_add,smul_add,hp,hq]
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet,← List.prod_ofFn]]
    generalize List.ofFn q = w
    rw [transport_word,map_smul,map_smul,smul_smul,reduce_word,
      show wordJet (Prod.map e id ∘ w.get) P =
        wordJet (List.ofFn (Prod.map e id ∘ w.get)).get P by simp [wordJet,← List.prod_ofFn],
      reduce_word]
    exact edge_word odd A D hc hd hu μ a ρ hk G E hg had F J hf hJ e S c c' ht w P

/-- **The contractions of the two graphs**, where the remaining letters are numbered in another
order by the bijection `τ`, are equal up to the factors `c` and `c'` and the Koszul sign of `τ`. -/
theorem exterior_move (τ : Fin k ≃ Fin k') (b : Fin k' → ι ⊕ κ)
    (ρ' : Fin k' → Fin (n+1)) (hk' : 0 < k')
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ' (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    c' • exterior odd A D hc hd hu μ b ρ' hk' F J hf hJ
      (rename (Prod.map (moveSlots e τ) id) (rename (Prod.map (swapEnds S) id) U)) =
      letterSign (oddPlaces (Sum.elim odd A.odd) a) τ •
        c • exterior odd A D hc hd hu μ a ρ hk G E hg had U := by
  rw [← exterior_edges odd A D hc hd hu μ a ρ hk G E hg had F J hf hJ e S c c' ht,
    smul_comm (letterSign _ _),← exterior_free odd A D hc hd hu μ a ρ hk F J hf hJ τ b ρ' hk' hb hr]
  conv_rhs => arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin (h+r) → Fin (h+r)) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
