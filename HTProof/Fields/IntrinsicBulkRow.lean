module

public import HTProof.Fields.IntrinsicBulkContract
public import HTProof.Fields.IntrinsicMixedRow
public import HTProof.Fields.DefectWardSum

/-!
# The bulk-only inner clusters vanish by the bulk MC equation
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


theorem extended_nonempty (hm : (marked x).Nonempty) : (Oriented.extended x False).Nonempty := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i.castSucc,by simp [Oriented.extended,hi]⟩

def insertBulk (ht : 0 < h+t) (hL : 0 < L) (hn : 0 < n) :
    In G.odd (h+r) ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  if hm : (marked x).Nonempty then
    LoopPolynomial.carry (bulkMap G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x False)
      (input B Y x) (Marked.crossed (∑ i, charges B Y x i) (product B Y x)) ht hc hL hn
      (extended_nonempty B Y x hm) (by simp))
  else 0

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
    have hp : Profile (degree G.odd ∘ (B.word ∘ z)) (B.parity ∘ z) (profile ∅ h t r s) := by
      intro i
      simpa [profile,show h+t+(r+s) = h+r+(t+s) by omega] using B.degree_eq (z i)
    unfold crossing
    rw [hm]
    exact bulk_contract G A _ P.hbar L _ _ ht hc hL hn (extended_nonempty B Y x hx)
      _ _ (B.word ∘ z) (B.parity ∘ z) (B.coeff ∘ z) (by simp) hp
  · rw [dite_eq_right hx,ite_eq_right hx,LinearMap.zero_apply]

def bulkRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
      if (marked y).Nonempty then 0 else contribution φ ψ B Y hc L x y

theorem bulk_row_eq (hG : G.fields.Compatible) :
    bulkRow φ ψ B Y hc L x =
      insertBulk φ ψ B Y hc L x ht hL hn (G.eta (by omega) hG P g).val := by
  rw [G.eta_eq _ hG P g B.word B.parity B.coeff P.nil
    B.degree_eq B.mem B.homogeneous B.presents,PairingData.finiteEta]
  simp only [bulkRow,PairingData.etaOrder,Oriented.unmarked_sum,map_sum,map_smul,
    insert_bulk_tuple φ ψ B Y hc L ht hL x hn]

include hn hL in
theorem bulk_row_mc (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    bulkRow φ ψ B Y hc L x = 0 := by
  rw [bulk_row_eq φ ψ B Y hc L ht hL x hn hG,he.1,Submodule.coe_zero,map_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
