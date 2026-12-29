module

public import HTProof.Fields.DefectExpansion
public import HTProof.Fields.DefectRealize

/-!
# The contributions to the vector field on a defect without fields of its own

Layer F, for statement D8 of `SPEC.md`, section 7. The component `η_Y` of the vector field is a sum
over the matchings of the letters of the two couplings. Here are its terms, as elements of the space
of interactions on the defect, for couplings given by words. They are written without a test field
and without a limit. The signs in the formula for `η_Y` in `SPEC.md` are not included. The sums with
signs are in `DefectCollisionWard.lean` and `OrientedWickTheory.lean`.

* `outputSymbol` is the polynomial in the momenta of the letters which are left over: the momentum
  polynomial `Graph.Defect.mixedPoly` of the graph, with the sum of the momenta of the letters at a
  vertex for the momentum of the vertex. The polynomial `mixedPoly` is zero unless the graph is
  tight (`Graph.Defect.poly_zero`).
* `etaTerm` is the contribution of a matching, and `etaTuple` the sum over the matchings for given
  words at the vertices.
* `etaTuple_eq`: the integral of `etaTuple` on a test field is the limit of the anomaly of these
  graphs at small scales, when all their vertices come together.

The first theorems say which vertices are on the defect if a set `C` of vertices is contracted to
one vertex: the new vertex is on the defect if a vertex in `C` is (`inserted_marked`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect

open Operator JetWord Graph TensorProduct Filter Topology
open scoped Classical

variable {n : ℕ} {α β : Type} (C : Finset (Fin n)) (e : Fin n → α ⊕ β)

/-- A vertex of the induced graph on `C` is on the defect if and only if it carries a word of the
second coupling. -/
theorem inner_marked :
    Graph.Defect.innerMarks (marked e) C = marked (Taylor.splitTuple C e).2 := by
  ext i
  simp only [Graph.Defect.innerMarks,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- The new vertex of the contracted graph is on the defect if and only if one of the vertices in
`C` is. -/
theorem inserted_marked :
    Fin.last _ ∈ Graph.Defect.outerMarks (marked e) C ↔
      (marked (Taylor.splitTuple C e).2).Nonempty := by
  rw [← inner_marked,Graph.Defect.innerMarks_nonempty,Graph.Defect.root_marked]

/-- The vertices which are not in `C` are on the defect after the contraction if and only if they
were before. -/
theorem exterior_marked (j : Fin Cᶜ.card) :
    j.castSucc ∈ Graph.Defect.outerMarks (marked e) C ↔
      j ∈ marked (Taylor.splitTuple C e).1 := by
  have he : j ∈ marked (Taylor.splitTuple C e).1 ↔ (outerVertex C j).val ∈ marked e := by
    simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [he,Graph.Defect.outerMarks,Finset.mem_image]
  refine ⟨?_,fun h => ⟨_,h,collapse_outer C j⟩⟩
  rintro ⟨i,hi,he⟩
  rw [← collapse_outer C j,collapse_eq] at he
  rcases he with rfl|h
  · exact hi
  · exact (Finset.mem_compl.mp (outerVertex C j).prop h.2).elim

end HTProof.Pairing.Defect

namespace HTProof.Pairing.Defect

open Operator JetWord Koszul Graph TensorProduct
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s k n m : ℕ} {odd : ι → Bool} (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (w : Fin k → Fin (n+1)) (A : Graph (n+1) m) (hg : A.Connected) (hc : 0 < r+s)

/-- The polynomial in the momenta of the letters for the graph `A` with the vertices `D` on the
defect, for the monomial with the derivatives `q` in the shifts of the edges and `l` of the letters.
The letter `i` is at the vertex `w i`. -/
def edgeSymbol (t : ℕ) (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Graph.Defect.Momenta k h r :=
  variablesOf l * substitute w _ (Graph.Defect.mixedPoly D A q.get t hg hd hc)

/-- The linear extension of `edgeSymbol` to a polynomial `Q` in the shifts of the edges and the
derivatives of the letters. -/
def outputSymbol (t : ℕ) (Q : EdgeJets m (Fin k) (h+r)) : Graph.Defect.Momenta k h r :=
  ∑ p ∈ Q.support, Q.coeff p • edgeSymbol D hd w A hg hc t (shiftWord p) (freeWord p)

variable (a : Fin k → ι) (hk : 0 < k) (b : R) (φ : TestField odd (h+r) (t+s) σ J)

/-- The limit of the anomaly of the graph `A` at small scales is the integral over the defect of the
interaction of `edgeSymbol`. -/
theorem edge_symbol_eq (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    (edgeWord φ D hd a w b A hg hk q l).collision =
      integral odd h t r s φ (realize odd h t r a hk (edgeSymbol D hd w A hg hc t q l)) ⊗ₜ[ℂ] b := by
  cases m with
  | zero =>
    have hz : ¬ Graph.Defect.Laman D A h t r s := by
      intro hL
      have he := hL.1
      have hn := Finset.card_le_univ A.tree
      rw [A.card_tree hg,Fintype.card_fin] at hn
      rw [Graph.Defect.tau,Graph.tau,Finset.card_univ,Fintype.card_fin,
        show ((n+1 : ℕ) : ℤ) = 1 by omega] at he
      have hl : (A.edgeList Finset.univ).length = 0 := by simp [edgeList]
      rw [hl] at he
      push_cast at he
      omega
    rw [show edgeWord φ D hd a w b A hg hk q l = 0 from rfl]
    simp only [Graph.Defect.Series.collision,map_zero,edgeSymbol,
      Graph.Defect.poly_zero D A q.get hg hd hc hz,mul_zero,zero_tmul]
  | succ m =>
    rw [integral_realize,TensorProduct.sum_tmul]
    simp only [edgeWord,Graph.Defect.Series.collision,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Graph.Defect.Series.eval,Finsupp.lsum_single,LinearMap.smul_apply,
      LinearMap.id_apply,TensorProduct.smul_tmul']
    exact congrArg (fun c : ℂ => c • (φ.coefficient a j ⊗ₜ[ℂ] b))
      (collision_letters w l φ a hk j D hd A hg hc q)

/-- For a polynomial `Q` in the shifts of the edges and the derivatives of the letters, the limit of
the anomaly of the graph at small scales is the integral over the defect of the interaction of
`outputSymbol`. -/
theorem output_symbol_eq (Q : EdgeJets m (Fin k) (h+r)) :
    (polynomial φ D hd a w b A hg hk Q).collision =
      integral odd h t r s φ (realize odd h t r a hk (outputSymbol D hd w A hg hc t Q)) ⊗ₜ[ℂ] b := by
  simp only [polynomial,outputSymbol,Graph.Defect.Series.collision,map_sum,map_smul,
    TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun p _ => congrArg (fun z : Response σ R => Q.coeff p • z)
    (edge_symbol_eq D hd w A hg hc a hk b φ _ _)

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J) (ℏ : R)
  (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The contribution of the matching `p`** of the letters of the words `x 0, …, x n` to the vector
field: the product of the pairings with its Koszul sign, times the interaction on the defect of the
polynomial `outputSymbol`, with the power of the loop parameter and the product of the coefficients.
It is zero if the graph is not connected or no letter is left over. -/
def etaTerm (p : Matching (JetWord.owner x)) : Local G.odd h r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (JetWord.labels x)) (G.fields.coeff (JetWord.labels x)) p •
      (realize G.odd h t r (JetWord.labels x ∘ freeLabel p) hp.2
        (outputSymbol D hd (freeOwner p) (graph p) hp.1 hc t
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ] G.matchWeight x u c ℏ p)
  else 0

/-- The integral of the contribution of a matching is the limit of its anomaly at small scales. -/
theorem etaTerm_eq (p : Matching (JetWord.owner x)) :
    (term D hd G ψ ℏ x u c p).collision =
      (integral G.odd h t r s ψ).rTensor R (etaTerm D hd hc G ℏ x u c p) := by
  unfold term etaTerm
  split
  · rw [Graph.Defect.Series.collision,map_smul,map_smul,LinearMap.rTensor_tmul]
    exact congrArg (fun z : Response σ R =>
      wickFactor (oddPlaces G.odd (JetWord.labels x)) (G.fields.coeff (JetWord.labels x)) p • z)
      (output_symbol_eq D hd _ _ _ hc _ _ _ ψ _)
  · rw [Graph.Defect.Series.collision,map_zero,map_zero]

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r} (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)

/-- The contribution of the words `e 0, …, e n` of the two couplings to the vector field: the sum
over the matchings of their letters. It is zero if no vertex is on the defect. -/
def etaTuple {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) : Local G.odd h r ⊗[ℂ] R :=
  if hd : (marked e).Nonempty then
    ∑ p, etaTerm (marked e) hd hc G P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

/-- **The integral of the contribution of a tuple of words** on a test field is the limit of the
anomaly of its graphs at small scales. -/
theorem etaTuple_eq (φ : TestField G.odd (h+r) (t+s) σ J)
    {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    (tuple φ B Y e).collision = (integral G.odd h t r s φ).rTensor R (etaTuple hc B Y e) := by
  unfold tuple etaTuple
  split
  · simp only [Graph.Defect.Series.collision,map_sum]
    exact Finset.sum_congr rfl fun p _ => etaTerm_eq _ _ hc G φ _ _ _ _ p
  · rw [Graph.Defect.Series.collision,map_zero,map_zero]

end HTProof.Pairing.Defect

end
