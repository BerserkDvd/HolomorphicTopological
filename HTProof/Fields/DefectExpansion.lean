module

public import HTProof.Fields.DefectRestriction
public import HTProof.Fields.DefectWick
public import HTProof.Fields.PresentedCoupling

/-!
# The sum over connected graphs with a vertex on the defect

Layer F, for statement D2 of `SPEC.md` with a defect (section 7). The coupling `g` in the bulk and
the coupling `δ` on the defect are given by presentations `B` and `Y`, that is, as finite sums of
words with coefficients. Each vertex of a graph carries a word of `B` or a word of `Y`. The sum is
over the choices of the words at the vertices and over the matchings of their letters. Only the
choices with a word of `Y` at some vertex are taken here: the graphs with vertices in the bulk alone
are those of the theory without a defect (`EffectiveAction.lean`).

* `expansion` is the sum over the graphs with at least two and fewer than `bound` vertices, with the
  factor `1/n!` for `n` vertices. The signs `χ` of `SPEC.md` are not included.
* It does not depend on the bound, if the power of the ideal of the parameters with this exponent is
  zero (`independent`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Graph
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R}

variable {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)

/-- The set of the vertices on the defect, for a choice `e` of the words at the vertices: the
vertices which carry a word of the second coupling. -/
def marked {α β : Type} {n : ℕ} (e : Fin n → α ⊕ β) :=
  Finset.univ.filter fun i => (e i).isRight

/-- The contribution of the words `e 0, …, e n` at the vertices: the sum over the matchings of their
letters. It is zero if no vertex is on the defect. -/
def tuple {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) : Mixed h t r s σ R :=
  if hd : (marked e).Nonempty then
    ∑ p, term (marked e) hd G φ P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

/-- The sum of the contributions with `k+2` vertices, with the factor `1/(k+2)!`. -/
def order (k : ℕ) : Mixed h t r s σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, tuple φ B Y e

/-- The sum over the connected graphs with a vertex on the defect and with at least two and fewer
than `bound` vertices. -/
def expansion (bound : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (bound-2), order φ B Y k

/-- The orders with at least `b` vertices are zero, if the `b`-th power of the ideal of the
parameters is zero. -/
theorem order_zero {b : ℕ} (hb : P.ideal^b = ⊥) (k : ℕ) (hk : b ≤ k+2) :
    order φ B Y k = 0 := by
  have hc (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  rw [order,Finset.sum_eq_zero,smul_zero]
  intro e _
  unfold tuple
  split
  · exact Finset.sum_eq_zero fun p _ =>
      term_cutoff _ _ _ _ _ _ _ _ hb (fun i => hc (e i)) hk p
  · rfl

/-- The sum over the graphs does not change for a larger bound `m`, if the `b`-th power of the ideal
of the parameters is zero. -/
theorem stable {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : b ≤ m) :
    expansion φ B Y b = expansion φ B Y m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact order_zero φ B Y hb k (by omega)

/-- The sum does not depend on the bound, as long as the power of the ideal of the parameters with
this exponent is zero. -/
theorem independent {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^m = ⊥) :
    expansion φ B Y b = expansion φ B Y m := by
  rcases le_total b m with h|h
  · exact stable φ B Y hb h
  · exact (stable φ B Y hm h).symm

end HTProof.Pairing.Defect
end
