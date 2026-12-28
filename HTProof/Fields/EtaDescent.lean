module

public import HTProof.Fields.BracketDescent

/-!
# Independence of the presentation

Layer F, statement F2. The admissible homogeneous coefficients
can be a subset of a larger algebra, as for the matrix model of
the odd extension. The two sums need have no common terms.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator Operator.JetWord TensorProduct
open scoped Classical

variable {R ι β γ : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-- Graded commutativity of elements `x`, `y` of parities `p`, `q`. -/
def GradedCommutes (A : ℕ → R → Prop) : Prop :=
  ∀ {p q x y}, A p x → A q y → x*y = interchange p q • (y*x)

def eigen (τ : R →ₐ[ℂ] R) (p : ℕ) (x : R) : Prop := τ x = (-1 : ℂ)^p • x

namespace Operator.PairingData

variable (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (A : ℕ → R → Prop)
  [Fintype β] [Fintype γ]
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
  (hG : G.fields.Compatible) (hs : GradedCommutes A)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, A (v i) (c i)) (hr : ∀ j, A (u j) (r j))
  (he : G.present X c = G.present Y r)

include hG hs hp hq hc hr he

theorem etaOrder_congr (k : ℕ) :
    G.etaOrder hd h X v c k = G.etaOrder hd h Y u r k := by
  have ha (i : β ⊕ γ) : A (Sum.elim v u i) (Sum.elim c r i) := by
    cases i with
    | inl i => exact hc i
    | inr j => exact hr j
  exact G.order_congr hd h (Sum.elim X Y) (Sum.elim v u) (Sum.elim c r) hG
    (by rintro (i|j); exact hp i; exact hq j) (fun i j => hs (ha i) (ha j))
    Sum.inl Sum.inr he k

theorem finiteEta_congr (b : ℕ) :
    G.finiteEta hd h X v c b = G.finiteEta hd h Y u r b :=
  Finset.sum_congr rfl fun k _ => G.etaOrder_congr hd h A X v c Y u r hG hs hp hq hc hr he k

end Operator.PairingData
end HTProof.Pairing
end
