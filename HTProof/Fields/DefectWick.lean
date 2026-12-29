module

public import HTProof.Fields.FieldIntegrals
public import HTProof.Fields.MatchOutput
public import HTProof.Universal.DefectDiagram

/-!
# Connected contractions of words in the bulk and on the defect

Layer F, for statement D2 of `SPEC.md` with a defect (section 7). The vertices of a graph are
numbered by `0, …, n`, and `D` is the set of the vertices on the defect, which is not empty. The
defect has no fields of its own, so all edges carry the propagator of the bulk.

* `liftWord` writes a word of letters on the defect as a word of bulk fields: the normal derivatives
  in the letters become holomorphic derivatives of the bulk fields. After this step the letters are
  contracted in the same way at all vertices.
* `term` is the contribution of one matching of the letters of the words `x 0, …, x n`. It is a
  finite formal sum of integrals of connected graphs (`Mixed`), with the letters which are left over
  in the test form. The coefficient consists of the product of the pairings, the power of the loop
  parameter and the product of the coefficients of the words, with the Koszul signs. The signs `χ`
  of `SPEC.md` are not included.
* `term_cutoff`: the contribution is zero if the coefficients of the words are in an ideal `I` with
  `I^B = 0` and there are at least `B` vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Koszul Graph TensorProduct
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s k n m : ℕ}

/-- A word of letters on the defect as a word of bulk fields. The letter `(i, p)` becomes the field
`φ_i`, and the normal derivative `∂^p` is multiplied to the polynomial in the derivatives along the
defect. -/
def liftWord (x : JetWord (Jet ι r) h) : JetWord ι (h+r) where
  len := x.len
  pos := x.pos
  label i := (x.label i).1
  jet i := MvPolynomial.rename (Fin.castAdd r) (x.jet i) *
    ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ (x.label i).2 a

/-- The number of the odd letters of a word does not change. -/
theorem lift_degree (odd : ι → Bool) (x : JetWord (Jet ι r) h) :
    degree odd (liftWord x) = degree (fun a => odd a.1) x := rfl

/-- The finite formal sums of integrals of connected graphs with an edge and a vertex on the defect.
The coefficients are in the Grassmann algebra of the test field tensored with the parameters. -/
abbrev Mixed (h t r s : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :=
  Graph.Defect.Series h t r s (Response σ R)

variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (a : Fin k → ι) (w : Fin k → Fin (n+1)) (b : R)
  (A : Graph (n+1) m) (hg : A.Connected) (hk : 0 < k)

/-- The integrals of the graph `A`, with the derivatives `q` in the shifts of the edges and with the
letters `a i` at the vertices `w i`, differentiated by `l`. The sum is over the components `j` of
the test field at each letter, and `b` is a coefficient. A graph without edges gives zero here. -/
def edgeWord (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Mixed h t r s σ R := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact ∑ j : Fin k → J, Finsupp.single
      (⟨n+1,m,q.length,D,hd,A,hg,_,φ.remainder_test a j hk w l,q.get⟩ :
        Graph.Defect.Diagram h t r s) (φ.coefficient a j ⊗ₜ[ℂ] b)

/-- For the coefficient zero the sum is zero. -/
theorem edgeWord_zero (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeWord φ D hd a w (0 : R) A hg hk q l = 0 := by
  cases m <;> simp [edgeWord]

/-- The linear extension of `edgeWord` from monomials to a polynomial `P` in the derivatives in the
shifts of the edges and the derivatives of the letters. -/
def polynomial (P : EdgeJets m (Fin k) (h+r)) : Mixed h t r s σ R :=
  ∑ p ∈ P.support, P.coeff p • edgeWord φ D hd a w b A hg hk (shiftWord p) (freeWord p)

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The contribution of the matching `p`** of the letters of the words `x 0, …, x n`, which have
the coefficients `c v` of parities `u v`. It is zero if the graph of `p` is not connected or no
letter is left over. -/
def term (p : Matching (JetWord.owner x)) : Mixed h t r s σ R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (JetWord.labels x)) (G.fields.coeff (JetWord.labels x)) p •
      polynomial ψ D hd (JetWord.labels x ∘ freeLabel p) (freeOwner p)
        (G.matchWeight x u c ℏ p) (graph p) hp.1 hp.2
        (differences _ _ _ (arrange p (tensorJets (jets x))))
  else 0

/-- The contribution vanishes in high orders: the coefficients are in an ideal `I` with `I^B = 0`,
and there are at least `B` vertices. -/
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
