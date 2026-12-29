module

public import HTProof.Fields.DefectRectangle

/-!
# The anomaly in terms of the vector field

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). In the part of the anomaly in
which a proper subset of the vertices comes together the sum over the words in this subset gives the
two components of the vector field, `η(g)` in the bulk and `eta` on the defect. They are put at the
new vertex of the graphs with the words at the other vertices. This is the linear function
`properValue` of the two components (`proper_classes`).

* `ward_classes`: the anomaly at the scale `L` is the sum of the variation of the action of the bulk
  theory along `η(g)`, the integral of `eta` over the defect, and `properValue` at the two
  components.
* `anomaly_zero`: if both components are zero, the anomaly is zero at every scale `L > 0`.

These are the sums of `DefectOriented.lean`, with the signs `faceSign` and `volumeSign`.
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

/-- A sum over the tuples of elements of `α ⊕ β` without an element of `β` is the sum over the
tuples of elements of `α`. -/
theorem unmarked_sum {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : (Fin n → α ⊕ β) → M) :
    ∑ y, (if (marked y).Nonempty then 0 else f y) =
      ∑ y : Fin n → α, f (Sum.inl ∘ y) := by
  have hi (y : Fin n → α ⊕ β) :
      (if (marked y).Nonempty then 0 else f y) =
        if ¬(marked y).Nonempty then f y else 0 := by
    by_cases h : (marked y).Nonempty <;> simp [h]
  simp_rw [hi]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => (Sum.inl : α → α ⊕ β) ∘ y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨i,hi⟩
    simp [marked] at hi
  · intro x _ y _ h
    exact funext fun i => Sum.inl.inj (congrFun h i)
  · intro y hy
    have hm := (Finset.mem_filter.mp hy).2
    have he (i : Fin n) : ∃ a : α, Sum.inl a = y i := by
      cases hi : y i with
      | inl j => exact ⟨j,rfl⟩
      | inr j => exact (hm ⟨i,by simp [marked,hi]⟩).elim
    choose z hz using he
    exact ⟨z,Finset.mem_univ _,funext hz⟩

/-- The brackets of all tuples of words of the coupling in the bulk add up to `η(g)`. -/
theorem innerBulk_sum (hd : 0 < h+r+(t+s)) :
    ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
      ∑ y : Fin (j+2) → B.Index ⊕ Y.Index, innerBulk B Y y hc =
        (G.eta hd hG P g).val := by
  rw [G.eta_eq hd hG P g B.word B.parity B.coeff P.nil
    B.degree_eq B.mem B.homogeneous B.presents,PairingData.finiteEta]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PairingData.etaOrder,innerBulk,unmarked_sum]
  rfl

/-- **The sum over the graphs with one vertex which carries an interaction `a` in the bulk or `z` on
the defect**, and with words of the two couplings at the others. -/
def properValue (a : In G.odd (h+r) ⊗[ℂ] R) (z : Local G.odd h r ⊗[ℂ] R) :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ x : Fin (i+1) → B.Index ⊕ Y.Index,
      (applyBulk φ B Y hG hc hL x a + applyDefect φ B Y hG hc hL x z)

/-- For `i+1` vertices outside the contracted subset the sum over the words in the subset gives the
two components of the vector field. -/
theorem row (i : ℕ) (hd : 0 < h+r+(t+s)) :
    ∑ j ∈ Finset.range (P.bound-2), Taylor.weight (family φ B Y hG hc hL) (i+1) (j+2) =
      (Nat.factorial (i+1) : ℂ)⁻¹ •
        ∑ x : Fin (i+1) → B.Index ⊕ Y.Index,
          (applyBulk φ B Y hG hc hL x (G.eta hd hG P g).val +
            applyDefect φ B Y hG hc hL x (eta B Y hc)) := by
  simp only [Taylor.weight,Taylor.total,family,pairValue]
  rw [← Finset.smul_sum]
  rw [← innerBulk_sum B Y hG hc hd,eta]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [innerDefect,map_sum,map_smul,smul_add,Finset.sum_add_distrib]

variable {L : ℝ} (hReal : 0 < L)

/-- The terms in which a proper subset of the vertices comes together are `properValue` at the two
components of the vector field. -/
theorem proper_classes (hd : 0 < h+r+(t+s)) :
    (faces φ B Y P.bound).proper L =
      properValue φ B Y hG hc hReal (G.eta hd hG P g).val (eta B Y hc) := by
  rw [proper_rectangle φ B Y hG hc hReal,properValue]
  exact Finset.sum_congr rfl fun i _ => row φ B Y hG hc hReal i hd

/-- **The anomaly at the scale `L` is a linear function of the two components of the vector field**:
the sum of the variation of the action of the bulk along `η(g)`, the integral of `eta` over the
defect, and `properValue` at `η(g)` and `eta`. -/
theorem ward_classes (hd : 0 < h+r+(t+s)) :
    anomaly φ B Y hG hc L =
      G.actionVariation φ P g hG hd (G.eta hd hG P g) L +
        (integral G.odd h t r s φ).rTensor R (eta B Y hc) +
        properValue φ B Y hG hc hReal (G.eta hd hG P g).val (eta B Y hc) := by
  rw [ward φ B Y hG hc hReal,proper_classes φ B Y hG hc hReal hd]

include hReal in
/-- **If the two equations hold, the anomaly is zero** at every scale `L > 0`. -/
theorem anomaly_zero (he : Equations B Y hG hc) :
    anomaly φ B Y hG hc L = 0 := by
  rw [after_mc φ B Y hG hc hReal he,proper_classes φ B Y hG hc hReal (by omega),he.1,he.2]
  simp [properValue]

end HTProof.Pairing.Defect.Oriented
end
