module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.FieldIntegrals
public import HTProof.Fields.IntrinsicColor
public import HTProof.Universal.IntrinsicDiagram

/-!
# The term of a matching for graphs with bulk and defect vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let words of letters be at `n+1` vertices. The
vertices in the set `D` are on the defect and the others in the bulk, and there are vertices of both
kinds. A matching of the letters gives a graph. The edges between two fields of the defect are the
defect edges (`colors`). All other edges carry the propagator of the bulk.

The term of a matching (`term`) is a formal sum of graphs with test forms (`Mixed`). The amplitude,
its limit without the cut-off and the anomaly are linear functions of such sums. The holomorphic
derivatives of a paired letter become derivatives in the shift of its edge, and the remaining
letters with their derivatives give the test form (`edgeWord`, `polynomial`). The derivatives are
taken before the test form is restricted to the defect.

The sign of a graph is an argument (`Orientation`), because the integrals converge for every choice
of the signs. If the coefficients of the words are nilpotent, the terms with many vertices are zero
(`term_cutoff`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
open JetWord Graph
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]

/-- The finite formal sums of connected graphs with vertices in the bulk and on the defect. Each
graph has a test form and derivatives on its edges. The coefficients are in `Response σ R`: the
Grassmann parameters `σ` of the test fields times the parameters `R`. -/
abbrev Mixed (h t r s : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :=
  Graph.Defect.Intrinsic.Series h t r s (Response σ R)

/-- A number `χ D Γ E`, for example a sign, for each graph `Γ`, each set `D` of vertices on the
defect and each set `E` of defect edges. -/
abbrev Orientation := ∀ {n m : ℕ}, Finset (Fin n) → Graph n m → Finset (Fin m) → ℂ

variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (a : Fin k → ι) (w : Fin k → Fin (n+1)) (b : R)
  (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
  (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)

/-- The graph `B` with the test form of the letters `a i` at the vertices `w i`. The lists `q` and
`l` contain the holomorphic derivatives in the shifts of the edges and those of the letters, and `b`
is the coefficient. The result is a sum over the components of the test fields. A graph without
edges gives zero; it is not connected if it has vertices of both kinds. -/
def edgeWord (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Mixed h t r s σ R := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact ∑ j : Fin k → J, Finsupp.single
      (⟨n+1,m,q.length,D,hd,hu,B,hg,E,he,_,φ.remainder_test a j hk w l,q.get⟩ :
        Graph.Defect.Intrinsic.Diagram h t r s) (φ.coefficient a j ⊗ₜ[ℂ] b)

/-- The graph with the coefficient zero is zero. -/
theorem edgeWord_zero (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeWord φ D hd hu a w (0 : R) B hg hk E he q l = 0 := by
  cases m <;> simp [edgeWord]

/-- The linear extension of `edgeWord` to polynomials `P` in the derivatives of the edges and of the
letters. -/
def polynomial (P : EdgeJets m (Fin k) (h+r)) : Mixed h t r s σ R :=
  ∑ p ∈ P.support, P.coeff p • edgeWord φ D hd hu a w b B hg hk E he (shiftWord p) (freeWord p)

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The term of a matching** `p` of the letters of the words `x`: the graph of `p` with the
derivatives of all letters, times the sign `χ`, the Wick factor, the power of `ℏ` for the loops, and
the product of the coefficients `c` in the order of the vertices. The numbers `u` are the parities
of the coefficients. The term is zero if the graph is not connected or if no letter remains. -/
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

/-- If the coefficients are in an ideal whose power `b` is zero, the terms with at least `b`
vertices are zero. -/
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
