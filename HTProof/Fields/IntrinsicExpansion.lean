module

public import HTProof.Fields.DefectExpansion
public import HTProof.Fields.IntrinsicLift
public import HTProof.Fields.IntrinsicWick

/-!
# The sum over the graphs with vertices in the bulk and on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The bulk coupling `g` and the coupling `δ` on the
defect are given by presentations `B` and `Y`, that is, by finite sums of words with coefficients. A
mixed graph is a connected graph with vertices in the bulk, which carry words of `B`, and vertices
on the defect, which carry words of `Y`. At least one letter is not paired. The sums over the mixed
graphs are formal sums of graphs with test forms. The orientation `χ` is a function of the graphs,
in the applications a sign.

* `tuple φ ψ B Y χ e` is the sum over the matchings of the letters of the words chosen by `e`.
* `order φ ψ B Y χ k` is the sum over all choices of `k+2` words, with the factor `1/(k+2)!`.
* `expansion φ ψ B Y χ b` is the sum over the graphs with fewer than `b` vertices.
* `independent`: it does not depend on `b`, if the power `b` of the ideal of the parameters is zero.

The graphs with one kind of vertices belong to the bulk theory and to the theory on the defect. They
are added in `IntrinsicAnomaly.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)

/-- The sum over the matchings of the letters of the `n+1` words chosen by `e`, as a formal sum of
graphs with test forms. The vertices with words of `Y` are on the defect. It is zero unless there
are vertices of both kinds. -/
def tuple (e : Fin (n+1) → B.Index ⊕ Y.Index) : Mixed h t r s σ R :=
  if hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    ∑ p, term (marked e) hd.1 hd.2 G A (ambientTest G A φ ψ) χ P.hbar
      (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

/-- The sum of `tuple` over all choices of `k+2` words, with the factor `1/(k+2)!`. -/
def order (k : ℕ) : Mixed h t r s σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, tuple φ ψ B Y χ e

/-- **The sum over the mixed graphs** with fewer than `bound` vertices, as a formal sum of graphs
with test forms. The orientation `χ` multiplies the term of each graph. -/
def expansion (bound : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (bound-2), order φ ψ B Y χ k

/-- The graphs with at least `b` vertices do not contribute if the power `b` of the ideal is
zero. -/
theorem order_zero {b : ℕ} (hb : P.ideal^b = ⊥) (k : ℕ) (hk : b ≤ k+2) :
    order φ ψ B Y χ k = 0 := by
  have hc (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  rw [order,Finset.sum_eq_zero,smul_zero]
  intro e _
  unfold tuple
  split
  · exact Finset.sum_eq_zero fun p _ =>
      term_cutoff _ _ _ _ _ _ _ _ _ _ _ hb (fun i => hc (e i)) hk p
  · rfl

theorem stable {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : b ≤ m) :
    expansion φ ψ B Y χ b = expansion φ ψ B Y χ m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact order_zero φ ψ B Y χ hb k (by omega)

/-- **The sum over the mixed graphs does not depend on the bound** for the number of vertices, if
the corresponding power of the ideal is zero. -/
theorem independent {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^m = ⊥) :
    expansion φ ψ B Y χ b = expansion φ ψ B Y χ m := by
  rcases le_total b m with h|h
  · exact stable φ ψ B Y χ hb h
  · exact (stable φ ψ B Y χ hm h).symm

end HTProof.Pairing.Defect.Intrinsic
end
