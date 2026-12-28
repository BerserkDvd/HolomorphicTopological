module

public import HTProof.Fields.IntrinsicColor

/-!
# Connected Wick sum with two kinds of edges

Section 7, D2. Differentiate before restricting. The paired letters
contribute their edge differences and the remaining letters their
separate test-field jets. Keep the graph orientation as an argument
since convergence holds for every fixed choice of signs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
open JetWord Graph
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]

abbrev Mixed (h t r s : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :=
  Graph.Defect.Intrinsic.Series h t r s (Response σ R)

abbrev Orientation := ∀ {n m : ℕ}, Finset (Fin n) → Graph n m → Finset (Fin m) → ℂ

variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (a : Fin k → ι) (w : Fin k → Fin (n+1)) (b : R)
  (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
  (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)

def edgeWord (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Mixed h t r s σ R := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact ∑ j : Fin k → J, Finsupp.single
      (⟨n+1,m,q.length,D,hd,hu,B,hg,E,he,_,φ.remainder_test a j hk w l,q.get⟩ :
        Graph.Defect.Intrinsic.Diagram h t r s) (φ.coefficient a j ⊗ₜ[ℂ] b)

theorem edgeWord_zero (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeWord φ D hd hu a w (0 : R) B hg hk E he q l = 0 := by
  cases m <;> simp [edgeWord]

def polynomial (P : EdgeJets m (Fin k) (h+r)) : Mixed h t r s σ R :=
  ∑ p ∈ P.support, P.coeff p • edgeWord φ D hd hu a w b B hg hk E he (shiftWord p) (freeWord p)

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

def term (p : Matching (JetWord.owner x)) : Mixed h t r s σ R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let y := JetWord.labels x
    let C := colors D (JetWord.owner x) y p
    (χ D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D (JetWord.owner x) y) p) •
      polynomial F D hd hu (y ∘ freeLabel p) (freeOwner p)
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)
        (graph p) hp.1 hp.2 C (allowed D _ y p)
        (differences _ _ _ (arrange p (tensorJets (jets x))))
  else 0

theorem term_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥)
    (hc : ∀ i, c i ∈ I) (hn : b ≤ n+1) (p : Matching (JetWord.owner x)) :
    term D hd hu G A F χ ℏ x u c p = 0 := by
  unfold term
  split
  · simp only [collect_cutoff _ _ _ hb hc hn,mul_zero,polynomial,edgeWord_zero,smul_zero,
      Finset.sum_const_zero]
  · rfl

end HTProof.Pairing.Defect.Intrinsic
end
