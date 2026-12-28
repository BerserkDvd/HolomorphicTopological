module

public import HTProof.Fields.DefectExteriorMaps

/-!
# Evaluating one proper cut

Section 7, D3. The order embeddings recover the two parameter products
without commuting their factors. This also identifies the last mark
and the degree used in the crossing.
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
open Graph.Defect

section
variable {α β : Type} (C : Finset (Fin n)) (e : Fin n → α ⊕ β) {j : ℕ}

theorem inner_resize (hi : C.card = j) :
    Marked.resize hi (innerMarks (marked e) C) = marked (e ∘ C.orderEmbOfFin hi) := by
  subst j
  exact inner_marked C e

theorem outer_extended (hi : C.card = j) :
    outerMarks (marked e) C = extended (e ∘ Cᶜ.orderEmbOfFin rfl)
      (marked (e ∘ C.orderEmbOfFin hi)).Nonempty := by
  subst j
  ext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · rw [extended_last]
    exact inserted_marked C e
  · simp only [extended,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lastCases_castSucc]
    exact exterior_marked C e l

theorem degree_restrict (hi : C.card = j) :
    rootDegree (marked (e ∘ C.orderEmbOfFin hi)) Finset.univ h t r s =
      rootDegree (marked e) C h t r s := by
  subst j
  have he : marked (e ∘ C.orderEmbOfFin rfl) = innerMarks (marked e) C := (inner_marked C e).symm
  simp only [rootDegree,Finset.univ_inter,he,innerMarks_nonempty]

theorem sum_restrict (u : Fin n → ℕ) (hi : C.card = j) :
    ∑ i, (u ∘ C.orderEmbOfFin hi) i = ∑ i ∈ C, u i := by
  rw [← Finset.sum_coe_sort C]
  exact Fintype.sum_equiv (C.orderIsoOfFin hi).toEquiv _ _ fun _ => rfl
end

variable (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index)
  (hi : C.card = k+1)

theorem adjust {N : ℕ} (D : Finset (Fin N)) (L : Λ) :
    weightSign L D h t r s = adjustment L D h t r s * volumeSign D h t r s := by
  rw [weightSign,adjustment]
  split
  · rw [mul_assoc,volumeSign,negOne_sq,mul_one]
  · rw [one_mul]

theorem inserted_slice (hd : (marked e).Nonempty) :
    inserted φ B Y hc (L := L) (e ∘ Cᶜ.orderEmbOfFin rfl)
      (e ∘ C.orderEmbOfFin hi) (outerMarks (marked e) C) =
      adjustment L (outerMarks (marked e) C) h t r s •
      Marked.slice G φ P.hbar L (marked e) hc (words B Y e) (parities B Y e)
        (coefficients B Y e) C hi := by
  have he : (outerMarks (marked e) C).Nonempty := hd.image _
  rw [inserted,ite_eq_left he,adjust,mul_smul,Marked.contracted,degree_restrict C e hi,Marked.slice,
    inner_resize C e hi,exteriorCrossing]
  have hs {m : ℕ} (A : Finset (Fin (n+1))) (ha : A.card = m) :
      ∑ i, signsAt B Y (e ∘ A.orderEmbOfFin ha) i = ∑ i ∈ A, parities B Y e i :=
    sum_restrict A (parities B Y e) ha
  have ht {m : ℕ} (A : Finset (Fin (n+1))) (ha : A.card = m) :
      scalarProduct B Y (e ∘ A.orderEmbOfFin ha) =
        collect (degree G.odd ∘ words B Y e) (parities B Y e) (coefficients B Y e) A :=
    collect_restrict (degree G.odd ∘ words B Y e) (parities B Y e) (coefficients B Y e) A ha
  have hw : (fun m => scalarProduct B Y (e ∘ Cᶜ.orderEmbOfFin rfl) *
      (P.hbar ^ loops (k+1) m * scalarProduct B Y (e ∘ C.orderEmbOfFin hi))) =
      G.blockCoeff P.hbar (words B Y e) (parities B Y e) (coefficients B Y e) C := by
    funext m
    rw [ht,ht,PairingData.blockCoeff,hi]
  rw [hs Cᶜ rfl]
  have hu : ∑ i, parities B Y (e ∘ C.orderEmbOfFin hi) i = ∑ i ∈ C, parities B Y e i :=
    hs C hi
  rw [hu]
  apply congrArg
  exact congrArg (fun a => volumeSign (outerMarks (marked e) C) h t r s •
    (exteriorCrossing C (parities B Y e) (rootDegree (marked e) C h t r s) •
    Marked.full G φ P.hbar L (outerMarks (marked e) C)
      (words B Y e ∘ Cᶜ.orderEmbOfFin rfl) a hc (marked (e ∘ C.orderEmbOfFin hi))
      (JetWord.owner (words B Y (e ∘ C.orderEmbOfFin hi)))
      (JetWord.labels (words B Y (e ∘ C.orderEmbOfFin hi)))
      (jets (words B Y (e ∘ C.orderEmbOfFin hi))))) hw

theorem block_pair (hp : C ≠ Finset.univ) (hk : 0 < k) :
    block φ B Y hc L C e = pairValue φ B Y hG hc hL
      (e ∘ Cᶜ.orderEmbOfFin rfl) (e ∘ C.orderEmbOfFin hi) := by
  have ho : 0 < Cᶜ.card := by
    have hh := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hp)
    rw [Finset.card_compl]
    exact Nat.sub_pos_of_lt hh
  rw [pairValue_eq φ B Y hG hc hL _ _ ho hk,← outer_extended C e hi]
  by_cases hd : (marked e).Nonempty
  · rw [inserted_slice φ B Y hc C e hi hd,block,dite_eq_left hd,mul_smul]
    apply congrArg
    exact (Marked.signed_nested (marked e) C hc (parities B Y e) (coefficients B Y e)
      P.hbar G φ (words B Y e) hd hp hL (tuple_profile B Y e) (super B Y e) P.central).trans
        (Marked.isolate G φ P.hbar L (marked e) hc (words B Y e) (parities B Y e)
          (coefficients B Y e) C hi hG ho)
  · rw [block,dite_eq_right hd,inserted,ite_eq_right (by simpa [outerMarks] using hd)]

end HTProof.Pairing.Defect.Oriented
end
