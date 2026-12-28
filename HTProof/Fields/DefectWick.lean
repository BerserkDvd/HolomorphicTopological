module

public import HTProof.Universal.DefectDiagram
public import HTProof.Fields.DefectSeparation
public import HTProof.Fields.EffectiveAction

/-!
# Connected contractions with marked vertices

Section 7, D2. Lift the normal multi-index of a defect letter to the
bulk differential polynomial before taking signed edge differences.
Use the bulk pairing on every edge. The surviving labels, the Koszul
coefficient, the power of the loop parameter and the test form are
the ones of the bulk connected expansion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Koszul Graph TensorProduct
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s k n m : ℕ}

def liftWord (x : JetWord (Jet ι r) h) : JetWord ι (h+r) where
  len := x.len
  pos := x.pos
  label i := (x.label i).1
  jet i := MvPolynomial.rename (Fin.castAdd r) (x.jet i) *
    ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ (x.label i).2 a

theorem lift_degree (odd : ι → Bool) (x : JetWord (Jet ι r) h) :
    degree odd (liftWord x) = degree (fun a => odd a.1) x := rfl

abbrev Mixed (h t r s : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :=
  Graph.Defect.Series h t r s (Response σ R)

variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (a : Fin k → ι) (w : Fin k → Fin (n+1)) (b : R)
  (A : Graph (n+1) m) (hg : A.Connected) (hk : 0 < k)

def edgeWord (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Mixed h t r s σ R := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact ∑ j : Fin k → J, Finsupp.single
      (⟨n+1,m,q.length,D,hd,A,hg,_,φ.remainder_test a j hk w l,q.get⟩ :
        Graph.Defect.Diagram h t r s) (φ.coefficient a j ⊗ₜ[ℂ] b)

theorem edgeWord_zero (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeWord φ D hd a w (0 : R) A hg hk q l = 0 := by
  cases m <;> simp [edgeWord]

def polynomial (P : EdgeJets m (Fin k) (h+r)) : Mixed h t r s σ R :=
  ∑ p ∈ P.support, P.coeff p • edgeWord φ D hd a w b A hg hk (shiftWord p) (freeWord p)

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

def term (p : Matching (JetWord.owner x)) : Mixed h t r s σ R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (JetWord.labels x)) (G.fields.coeff (JetWord.labels x)) p •
      polynomial ψ D hd (JetWord.labels x ∘ freeLabel p) (freeOwner p)
        (G.matchWeight x u c ℏ p) (graph p) hp.1 hp.2
        (differences _ _ _ (arrange p (tensorJets (jets x))))
  else 0

theorem term_cutoff {I : Ideal R} {B : ℕ} (hb : I^B = ⊥)
    (hc : ∀ i, c i ∈ I) (hn : B ≤ n+1) (p : Matching (JetWord.owner x)) :
    term D hd G ψ ℏ x u c p = 0 := by
  unfold term
  split
  · simp only [PairingData.matchWeight,collect_cutoff _ _ _ hb hc hn,mul_zero,polynomial,
      edgeWord_zero,smul_zero,Finset.sum_const_zero]
  · rfl

end HTProof.Pairing.Defect
end
