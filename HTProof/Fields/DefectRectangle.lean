module

public import HTProof.Fields.DefectPairCut
public import HTProof.Fields.DefectTaylor

/-!
# The terms with a contraction as a sum over two independent tuples of words

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). The part of the anomaly in which a
proper subset of the vertices comes together is a sum over the tuples of words at all vertices and
over the subsets. With the formula of `DefectTaylor.lean` it becomes a sum over the words at the
vertices outside the subset and, independently, over the words in it (`proper_rectangle`). The
numbers of the two kinds of vertices run over a finite rectangle, because the power `P.bound` of the
ideal of the parameters is zero and so the terms with at least `P.bound` vertices vanish
(`block_large`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

open Koszul JetWord LoopPolynomial
variable {n k : ℕ} {L : Λ} (hL : 0 < L)

/-- The function `pairValue` of the words `x` outside and `y` in the contracted set. It is set to
zero if there are fewer than two words in `y`. -/
def family : Taylor.Family (B.Index ⊕ Y.Index) (Response σ R)
  | _, 0, _, _ => 0
  | _, 1, _, _ => 0
  | _, _+2, x, y => pairValue φ B Y hG hc hL x y

/-- The function `family` is zero if there is no word in `x` or there are fewer than two words in
`y`. -/
theorem family_empty (i j : ℕ) (x : Fin i → B.Index ⊕ Y.Index) (y : Fin j → B.Index ⊕ Y.Index)
    (hs : i = 0 ∨ j < 2) : family φ B Y hG hc hL i j x y = 0 := by
  match j with
  | 0 | 1 => rfl
  | j+2 =>
    have hi : i = 0 := by omega
    subst i
    simp [family,pairValue,applyBulk,applyDefect]

/-- The value of `family` for the words `e v` at the vertices outside and in a proper subset `C` is
the term `block` of this subset. -/
theorem cutValue_block (C : Finset (Fin (n+1))) (hp : C ≠ Finset.univ)
    (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Taylor.cutValue (family φ B Y hG hc hL) e C = block φ B Y hc L C e := by
  by_cases hs : C.card < 2
  · rw [block_small φ B Y hc L C e hs,Taylor.cutValue]
    exact family_empty φ B Y hG hc hL _ _ _ _ (.inr hs)
  have aux {m} (he : C.card = m) : Taylor.cutValue (family φ B Y hG hc hL) e C =
      family φ B Y hG hc hL Cᶜ.card m (e ∘ Cᶜ.orderEmbOfFin rfl)
        (e ∘ C.orderEmbOfFin he) := by subst m; rfl
  have hi : C.card = C.card-2+2 := by omega
  rw [aux hi,block_pair φ B Y hG hc hL C e hi hp (Nat.succ_pos _)]
  rfl

/-- The term of a subset is zero if there are at least `P.bound` vertices, because the power
`P.bound` of the ideal of the parameters is zero. -/
theorem block_large (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index)
    (hn : P.bound ≤ n+1) : block φ B Y hc L C e = 0 := by
  have hv (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  unfold block
  split
  · apply smul_eq_zero_of_right
    rw [nestedCut]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · refine Finset.sum_eq_zero fun j _ => ?_
      split
      · rw [term_cutoff _ _ G φ P.hbar _ _ (Sum.elim B.coeff Y.coeff ∘ e)
          P.nil (fun v => hv (e v)) hn (joined C i j),map_zero]
      · rfl
    · rfl
  · rfl

variable {L : ℝ} (hL : 0 < L) in
/-- **The terms in which a proper subset of the vertices comes together** add up to a sum over the
words outside this subset and over the words in it, with the factors `1/(i+1)!` and `1/(j+2)!` for
their numbers `i+1` and `j+2`. -/
theorem proper_rectangle : (faces φ B Y P.bound).proper L =
    ∑ i ∈ Finset.range (P.bound-3), ∑ j ∈ Finset.range (P.bound-2),
      Taylor.weight (family φ B Y hG hc hL) (i+1) (j+2) := by
  rw [Graph.Defect.Series.proper_allCuts _ hc hL,regroup,regrouped]
  exact Taylor.proper_regroup (family φ B Y hG hc hL) P.bound (block φ B Y hc L)
    (family_empty φ B Y hG hc hL) (cutValue_block φ B Y hG hc hL) (block_large φ B Y hc)

end HTProof.Pairing.Defect.Oriented
end
