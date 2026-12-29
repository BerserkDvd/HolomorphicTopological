module

public import HTProof.Universal.DefectAllCuts
public import HTProof.Universal.DefectRimContract
public import HTProof.Universal.DefectWeights
public import HTProof.Fields.DefectCollisionWard
public import HTProof.Fields.DefectJoined

/-!
# The anomaly as a sum over contracted graphs

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). If the two equations of
`DefectCollisionWard.lean` hold, the anomaly at the scale `L` is the sum of the terms in which a
proper subset `C` of the vertices comes together. Such a term is an integral for the graph in which
`C` is contracted to one vertex. The induced graph on `C` acts on it by a differential operator
(`Graph.Defect.cutOperator`). Here the sum is written over the sets `C`, over the words at the
vertices outside `C` and in `C`, and over the pairs of matchings of `DefectJoined.lean` (`regroup`,
`after_mc_regrouped`). So the words in `C` can be summed independently of the others.

The class `Graph.Defect.Weights` treats two kinds of integrals at once. For a real number `L` the
contracted graph is integrated over the times up to `L`. For `L` of the type `Graph.Defect.Upper` it
is the sum over the faces on which one of the times is `L`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator JetWord Graph TensorProduct
open scoped Classical

section
variable {n m h t r s : ℕ} (C : Finset (Fin (n+1))) (hc : 0 < r+s) (L : ℝ)

/-- If the induced graph on a nonempty set `S` is connected and `τ(Γ[S]) = 0`, it has an edge. -/
theorem cut_edges {N : ℕ} (D S : Finset (Fin N)) (A : Graph N m)
    (ht : Graph.Defect.tau D A S h t r s = 0) (hn : S.Nonempty) (hg : (A.induced S).Connected) :
    (A.edgeSet S).Nonempty := by
  have count {i j : ℕ} (F : Graph i j) (hf : F.Connected) : i ≤ j+1 := by
    cases i with
    | zero => omega
    | succ i =>
      have hx := Finset.card_le_univ F.tree
      rw [F.card_tree hf,Fintype.card_fin] at hx
      omega
  by_contra hz
  have he := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz)
  have hm := count _ hg
  have hn' := Finset.card_pos.mpr hn
  have eq : S.card = 1 := by omega
  simp [Graph.Defect.tau,Graph.tau,← Graph.edgeSet_card,he,eq] at ht
  omega

variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]

open Graph.Defect in
/-- The integral of the graph in which `C` is contracted, as a linear function of the polynomial
which acts on it. The variables of this polynomial are the derivatives in the positions of the
vertices and in the shifts of the edges outside `C`. -/
def contractAt {n k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (L : Λ) :=
  if Weights.face L then Rim.contracted D G C u a (Weights.radius L)
  else Graph.Defect.contracted D G C u a (Weights.radius L)

open Graph.Defect in
/-- The term of the set `C` for a graph with `n+1` vertices: the integral of the contracted graph,
on which the induced graph on `C` acts by its differential operator. It is zero for a graph with
another number of vertices. -/
def atCut (L : Λ) (d : Graph.Defect.Diagram h t r s) : ℂ :=
  if hn : n+1 = d.n then
    contractAt d.D d.G (hn ▸ C) d.q d.a L (cutOperator d.D d.G (hn ▸ C) d.q t hc)
  else 0

/-- The sum of the contractions over the proper subsets of the vertices, for one graph with an edge.
Only the subsets contribute for which the induced graph is connected and has an edge. -/
theorem split_eval {M : Type} [AddCommGroup M] [Module ℂ M]
    {k : ℕ} (A : Graph (n+1) (m+1)) (D : Finset (Fin (n+1))) (hd : D.Nonempty)
    (hg : A.Connected) (b : TestForm (n+1) (h+r) (t+s)) (hb : IsTestData b)
    (u : Fin k → Fin (m+1) × Fin (h+r)) (v : M) :
    let d : Graph.Defect.Diagram h t r s := ⟨n+1,m,k,D,hd,A,hg,b,hb,u⟩
    Graph.Defect.Series.eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (Finsupp.single d v) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        Graph.Defect.Series.eval (atCut B hc L) (Finsupp.single d v) else 0 := by
  intro d
  simp only [Graph.Defect.Series.eval,Finsupp.lsum_single,LinearMap.smul_apply,
    LinearMap.id_apply,Graph.Defect.allCuts,Finset.sum_smul,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : active B A
  · simp only [hB,d,atCut,dite_true,eq_self,ite_true]
    rfl
  · have hz : Graph.Defect.cutOperator D A B u t hc = 0 :=
      dite_eq_right fun he => hB ⟨hg,cut_edges D B A he.1 he.2.1 he.2.2,he.2.2⟩
    simp [d,hB,hz]

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (radius : Λ) {k : ℕ} {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (z : Fin k → ι) (v : Fin k → Fin (n+1)) (b : R)
  (A : Graph (n+1) m) (hg : A.Connected) (hk : 0 < k)

open Graph.Defect.Series in
/-- The statement of `split_eval` holds for a graph with letters at its vertices and a monomial in
the derivatives in the shifts and of the letters. -/
theorem edgeWord_cuts (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (edgeWord φ D hd z v b A hg hk q l) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        eval (atCut B hc L) (edgeWord φ D hd z v b A hg hk q l) else 0 := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    simp only [edgeWord,map_sum]
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
    exact split_eval hc L A D hd hg _ (φ.remainder_test z j hk v l) q.get _

open Graph.Defect.Series

/-- The statement of `split_eval` holds for a graph with letters at its vertices and a polynomial in
the derivatives in the shifts and of the letters. -/
theorem polynomial_cuts (P : EdgeJets m (Fin k) (h+r)) :
    eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (polynomial φ D hd z v b A hg hk P) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        eval (atCut B hc L) (polynomial φ D hd z v b A hg hk P) else 0 := by
  rw [← Finset.sum_filter]
  simp only [polynomial,map_sum,map_smul]
  rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edgeWord_cuts,← Finset.sum_filter,Finset.smul_sum]

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (X : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (r₀ : Fin (n+1) → R)

/-- The sum of the contractions over the proper subsets of the vertices, for the contribution of one
matching `p`, has only terms of subsets for which the induced graph is connected and has an edge. -/
theorem term_cuts (p : Matching (JetWord.owner X)) :
    eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B (graph p) ∧ 0 < (unused p).card then
        eval (atCut B hc L) (term D hd G ψ ℏ X u r₀ p) else 0 := by
  unfold term
  split
  · rename_i hp
    simp only [map_smul,hp.2,and_true]
    rw [polynomial_cuts,← Finset.sum_filter,Finset.smul_sum,Finset.sum_filter]
  · simp

/-- The term of the set `B` for the words `X`: the sum over the matchings of letters at the vertices
in `B`, and over the matchings of the letters which are left over. -/
def nestedCut (B : Finset (Fin (n+1))) :=
  ∑ i : Inside (JetWord.owner X) B, if firstActive B i then
    ∑ j : Next B i.val, if (graph j).Connected ∧ 0 < (unused j).card then
      eval (atCut B hc radius) (term D hd G ψ ℏ X u r₀ (joined B i j)) else 0 else 0

/-- **The sum over the matchings and over the proper subsets of the vertices** is the sum over the
subsets and over the pairs of matchings. -/
theorem matching_cuts :
    eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (∑ p, term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, nestedCut hc L D hd G ψ ℏ X u r₀ B := by
  rw [map_sum]
  simp_rw [term_cuts]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => joined_sum B (fun p =>
    eval (atCut B hc L) (term D hd G ψ ℏ X u r₀ p))

end
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hc : 0 < r+s) (L : Λ)

/-- The factor which replaces the sign `volumeSign` of the contracted graph by `faceSign`, if the
upper faces of this graph are taken. For the integral over all times it is one. -/
def adjustment (L : Λ) {n : ℕ} (D : Finset (Fin n)) (h t r s : ℕ) : ℂ :=
  if Graph.Defect.Weights.face L then faceSign D h t r s * volumeSign D h t r s else 1

/-- The contribution of the set `C` for the words `e v` at the vertices `v`, with the sign
`faceSign` of the graph and the factor `adjustment` of the contracted graph. -/
def block {k : ℕ} (C : Finset (Fin (k+1))) (e : Fin (k+1) → B.Index ⊕ Y.Index) :=
  if hd : (marked e).Nonempty then
    (adjustment L (Graph.Defect.outerMarks (marked e) C) h t r s * faceSign (marked e) h t r s) •
      nestedCut hc L (marked e) hd G φ P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) C
  else 0

/-- **The sum over the contracted graphs**: over the proper subsets `C` of the vertices, the words
`x` at the vertices outside `C` and the words `z` at the vertices in `C`, with the factor `1/n!` for
`n` vertices. -/
def regrouped (b : ℕ) (hc : 0 < r+s) (L : ℝ) :=
  ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        block φ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

/-- A set with fewer than two vertices does not contribute. -/
theorem block_small {k : ℕ} (S : Finset (Fin (k+1))) (e : Fin (k+1) → B.Index ⊕ Y.Index)
    (hs : S.card < 2) : block φ B Y hc L S e = 0 := by
  unfold block
  split
  · apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hh => ?_
    obtain ⟨j,hj⟩ := hh.1
    have hp := i.prop j hj
    exact hs.not_ge (Finset.one_lt_card.mpr ⟨_,hp.1,_,hp.2,i.val.prop.separate j hj⟩)
  · rfl

variable (L : ℝ) in
/-- The terms with a contraction, for all tuples of words of the two couplings, add up to
`regrouped`. -/
theorem regroup (b : ℕ) : (faces φ B Y b).contractions hc L = regrouped φ B Y b hc L := by
  simp only [faces,weighted,Graph.Defect.Series.contractions,regrouped,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  have he (e : Fin (k+2) → B.Index ⊕ Y.Index) :
      faceSign (marked e) h t r s • Graph.Defect.Series.eval (fun d => Graph.Defect.allCuts d.D d.G h t r s hc d.q d.a L) (tuple φ B Y e) =
        ∑ S ∈ Finset.univ.erase Finset.univ, block φ B Y hc L S e := by
    by_cases hd : (marked e).Nonempty
    · simp only [tuple,block,dite_eq_left hd]
      rw [matching_cuts,Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      change _ = (1 * faceSign (marked e) h t r s) • _
      rw [one_mul]
    · simp [tuple,block,hd]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← (Taylor.splitTuple S).symm.sum_comp (block φ B Y hc L S),Fintype.sum_prod_type]

variable (hG : G.fields.Compatible) {L : ℝ} (hL : 0 < L)
include hL

/-- **If the two equations hold, the anomaly at the scale `L`** is the sum over the contracted
graphs. -/
theorem after_mc_regrouped (he : Equations B Y hG hc) :
    anomaly φ B Y hG hc L = regrouped φ B Y P.bound hc L := by
  rw [after_mc φ B Y hG hc hL he, Graph.Defect.Series.proper_allCuts _ hc hL, regroup]

end HTProof.Pairing.Defect.Oriented
end
