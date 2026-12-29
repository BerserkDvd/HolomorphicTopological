module

public import HTProof.Fields.IntrinsicBulkContract
public import HTProof.Fields.IntrinsicMixedRow
public import HTProof.Fields.DefectWardSum

/-!
# Inner graphs in the bulk insert eta of the bulk coupling

Layer F, for statement D8 of `SPEC.md`, section 7. The inner graphs are the graphs on a contracted
set of vertices. The words `x` at the vertices outside this set are fixed.

* `insertBulk` is the amplitude with an interaction in the bulk at the last vertex and the words `x`
  at the other vertices, as a linear map of this interaction with coefficients in `R`. It is zero if
  none of the words `x` is on the defect, because then the graph has no vertex on the defect.
* `bulkRow` is the sum of `contribution` over the choices of words of the bulk in the contracted
  set.
* `bulk_row_eq`: it is the value of `insertBulk` at eta of the bulk coupling.
* `bulk_row_mc`: so it is zero if the two equations hold.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 158000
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

variable (ht : 0 < h+t) (hL : 0 < L) (x : Fin n → B.Index ⊕ Y.Index)
  (hn : 0 < n) (y : Fin (k+1) → B.Index ⊕ Y.Index)


/-- If one of the words `x` is on the defect, the graph with an additional last vertex in the bulk
has a vertex on the defect. -/
theorem extended_nonempty (hm : (marked x).Nonempty) : (Oriented.extended x False).Nonempty := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i.castSucc,by simp [Oriented.extended,hi]⟩

/-- **The insertion of an interaction in the bulk**: the sum over the connected graphs at the scale
`L` with this interaction at the last vertex and the words of the choice `x` at the other vertices.
It is a linear map of the interaction with coefficients in `R`, and zero if no word of `x` is on the
defect. -/
def insertBulk (ht : 0 < h+t) (hL : 0 < L) (hn : 0 < n) :
    In G.odd (h+r) ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  if hm : (marked x).Nonempty then
    LoopPolynomial.carry (bulkMap G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x False)
      (input B Y x) (Marked.crossed (∑ i, charges B Y x i) (product B Y x)) ht hc hL hn
      (extended_nonempty B Y x hm) (by simp))
  else 0

/-- The insertion of the bracket of the words `z` of the bulk is the contribution of these words in
the contracted set. -/
theorem insert_bulk_tuple (z : Fin (k+1) → B.Index) :
    insertBulk φ ψ B Y hc L x ht hL hn
      (G.wordBracket (by omega) (B.word ∘ z) (B.parity ∘ z) (B.coeff ∘ z) P.hbar) =
      contribution φ ψ B Y hc L x (Sum.inl ∘ z) := by
  have hm : marked ((Sum.inl : B.Index → B.Index ⊕ Y.Index) ∘ z) = ∅ := by
    ext
    simp [marked]
  have he : isMixed x ((Sum.inl : B.Index → B.Index ⊕ Y.Index) ∘ z) ↔ (marked x).Nonempty := by
    simp [isMixed,hm]
  rw [insertBulk,contribution,he,hm]
  by_cases hx : (marked x).Nonempty
  · rw [dite_eq_left hx,ite_eq_left hx,
      show (∅ : Finset (Fin (k+1))).Nonempty = False from eq_false Finset.not_nonempty_empty]
    have hp : Profile (degree G.odd ∘ (B.word ∘ z)) (B.parity ∘ z) (width ∅ h t r s) := by
      intro i
      simpa [width,show h+t+(r+s) = h+r+(t+s) by omega] using B.degree_eq (z i)
    unfold crossing
    rw [hm]
    exact bulk_contract G A _ P.hbar L _ _ ht hc hL hn (extended_nonempty B Y x hx)
      _ _ (B.word ∘ z) (B.parity ∘ z) (B.coeff ∘ z) (by simp) hp
  · rw [dite_eq_right hx,ite_eq_right hx,LinearMap.zero_apply]

/-- The sum of the contributions of the words `x` outside the contracted set, over the choices of
words of the bulk in the set. -/
def bulkRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
      if (marked y).Nonempty then 0 else contribution φ ψ B Y hc L x y

/-- **The inner graphs in the bulk insert eta of the bulk coupling.** -/
theorem bulk_row_eq (hG : G.fields.Compatible) :
    bulkRow φ ψ B Y hc L x =
      insertBulk φ ψ B Y hc L x ht hL hn (G.eta (by omega) hG P g).val := by
  rw [G.eta_eq _ hG P g B.word B.parity B.coeff P.nil
    B.degree_eq B.mem B.homogeneous B.presents,PairingData.finiteEta]
  simp only [bulkRow,PairingData.etaOrder,Oriented.unmarked_sum,map_sum,map_smul,
    insert_bulk_tuple φ ψ B Y hc L ht hL x hn]

include hn hL in
/-- If the two equations hold, the inner graphs in the bulk contribute zero. -/
theorem bulk_row_mc (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    bulkRow φ ψ B Y hc L x = 0 := by
  rw [bulk_row_eq φ ψ B Y hc L ht hL x hn hG,he.1,Submodule.coe_zero,map_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
