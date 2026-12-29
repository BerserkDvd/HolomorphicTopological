module

public import HTProof.Fields.IntrinsicIsolate
public import HTProof.Fields.DefectPairCut

/-!
# The words outside and in a contracted set of vertices

Layer F, for statement D8 of `SPEC.md`, section 7. A set of vertices is contracted. The words at the
vertices outside the set are chosen by `x` and those in the set by `y`, from presentations of the
two couplings. The two choices are independent.

* `isMixed x y`: the two choices together contain a word of the bulk and a word on the defect.
* `input`, `charges` and `product`: the words of a choice, the parities of their coefficients and
  the product of their coefficients.
* `contribution` is the sum over the matchings of the words `y`, with the result at the last vertex
  of a graph with the words `x`, at the scale `L`.
* `contribution_large`: it is zero if there are at least `P.bound` words, because the product of the
  coefficients is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 750000
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord Graph LoopPolynomial

/-- The two choices of words contain together a word on the defect and a word of the bulk. -/
def isMixed {α β : Type} {i j : ℕ} (x : Fin i → α ⊕ β) (y : Fin j → α ⊕ β) : Prop :=
  ((marked x).Nonempty ∨ (marked y).Nonempty) ∧
  ((marked x)ᶜ.Nonempty ∨ (marked y)ᶜ.Nonempty)

/-- A choice of words for all vertices contains words of both kinds if and only if its restrictions
to the complement of `C` and to `C` do so together. -/
theorem split_mixed {α β : Type} (C : Finset (Fin n)) (e : Fin n → α ⊕ β) (hi : C.card = k) :
    isMixed (e ∘ Cᶜ.orderEmbOfFin rfl) (e ∘ C.orderEmbOfFin hi) ↔
      (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty := by
  have aux (p : Fin n → Prop) :
      ((∃ i, p (Cᶜ.orderEmbOfFin rfl i)) ∨ (∃ i, p (C.orderEmbOfFin hi i))) ↔ ∃ i, p i := by
    constructor
    · rintro (⟨i,h⟩ | ⟨i,h⟩) <;> exact ⟨_,h⟩
    · rintro ⟨i,h⟩
      by_cases hv : i ∈ C
      · obtain ⟨v,hv'⟩ := (C.orderIsoOfFin hi).surjective ⟨i,hv⟩
        exact .inr ⟨v,(congrArg p (congrArg Subtype.val hv')).mpr h⟩
      · obtain ⟨v,hv'⟩ := (Cᶜ.orderIsoOfFin rfl).surjective ⟨i,Finset.mem_compl.mpr hv⟩
        exact .inl ⟨v,(congrArg p (congrArg Subtype.val hv')).mpr h⟩
  simp only [isMixed,Finset.Nonempty,marked,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,
    true_and,Function.comp_apply]
  exact and_congr (aux fun i => (e i).isRight) (aux fun i => ¬ (e i).isRight)

variable (x : Fin n → B.Index ⊕ Y.Index) (y : Fin (k+1) → B.Index ⊕ Y.Index)

/-- The words of the choice `x`, as words of the fields of the bulk and of the defect together. -/
abbrev input := Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ x
/-- The parities of the coefficients of the words of the choice `x`. -/
abbrev charges := Sum.elim B.parity Y.parity ∘ x

/-- The product of the coefficients of the words of the choice `x`, with the Koszul sign for moving
them to the right of all letters. -/
def product := collect (degree (Sum.elim G.odd A.odd) ∘ input B Y x)
  (charges B Y x) (Sum.elim B.coeff Y.coeff ∘ x) Finset.univ

/-- The sign for moving the coefficients of the words `x` past the letters which remain from the
words `y`. -/
def crossing :=
  interchange (∑ i, charges B Y x i)
    (rootDegree (marked y) Finset.univ h t r s + 1 + ∑ i, charges B Y y i)

/-- **The contribution of the words `x` outside and `y` in a contracted set of vertices**: the sum
over the matchings of `y` of the amplitude with the result at the last vertex and the words `x` at
the other vertices. The last vertex is on the defect if one of the words `y` is. The contribution is
zero unless both kinds of words occur. -/
def contribution : Response σ R :=
  if isMixed x y then
    crossing B Y x y •
      full G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x (marked y).Nonempty)
        (input B Y x) (fun m => product B Y x * (P.hbar ^ loops (k+1) m * product B Y y))
        hc (marked y) (JetWord.owner (input B Y y)) (JetWord.labels (input B Y y)) (jets (input B Y y))
  else 0

/-- The product of the coefficients of `n` words is in the power `n` of the ideal. -/
theorem product_mem : product B Y x ∈ P.ideal^n := by
  apply collect_mem
  intro i
  simp only [Function.comp_apply]
  cases x i with
  | inl j => exact B.mem j
  | inr j => exact Y.mem j

/-- At least `P.bound` words give no contribution. -/
theorem contribution_large (hn : P.bound ≤ n+(k+1)) : contribution φ ψ B Y hc L x y = 0 := by
  have hz : (fun m => product B Y x * (P.hbar ^ loops (k+1) m * product B Y y)) =
      (fun _ => (0 : R)) := by
    funext m
    have hh := Ideal.mul_mem_mul (product_mem B Y x)
      (Ideal.mul_mem_left _ (P.hbar ^ loops (k+1) m) (product_mem B Y y))
    rw [← Submodule.pow_add _ (n := k+1) (by omega)] at hh
    have ho := Ideal.pow_le_pow_right (I := P.ideal) hn
    rw [P.nil] at ho
    exact Ideal.mem_bot.mp (ho hh)
  unfold contribution
  split
  · rw [hz]
    simp [full,last,amplitude,matching_eq]
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end
