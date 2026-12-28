module

public import HTProof.Fields.EtaNatural
public import HTProof.Fields.DefectCollisionClasses

/-!
# Change of parameters for the mixed Maurer–Cartan operator

Section 7, D1. The two ideals may have different nilpotence bounds.
Extend both sums by zero before comparing the ordered coefficients.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Koszul TensorProduct
open scoped Classical
variable {ι R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {h t r s H T d n : ℕ} {P : Parameters R} {Q : Parameters S}
  (φ : R →ₐ[ℂ] S) (hi : ∀ x ∈ P.ideal, φ x ∈ Q.ideal)
  (ht : ∀ x, Q.parity (φ x) = φ (P.parity x))

def Presentation.map {A : PairingData ι H T} {x : A.SpaceAt P d}
    (X : Presentation A P d x) :
    Presentation A Q d (A.mapCoupling P Q φ hi ht x) where
  Index := X.Index
  finite := X.finite
  word := X.word
  parity := X.parity
  coeff := φ ∘ X.coeff
  degree_eq := X.degree_eq
  mem i := hi _ (X.mem i)
  homogeneous i := by rw [Function.comp_apply,ht,X.homogeneous,map_smul]
  presents := by rw [← A.present_map,X.presents]; rfl

namespace Oriented
variable {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

theorem eta_bound {b : ℕ} (hb : P.bound ≤ b) :
    eta B Y hc = ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, faceSign (marked e) h t r s • etaTuple hc B Y e := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hb 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  rw [Finset.sum_eq_zero,smul_zero]
  intro e _
  have hm (i) : (Sum.elim B.coeff Y.coeff ∘ e) i ∈ P.ideal := by
    rw [Function.comp_apply]
    cases e i with
    | inl j => exact B.mem j
    | inr j => exact Y.mem j
  apply smul_eq_zero_of_right
  unfold etaTuple
  split
  · refine Finset.sum_eq_zero fun p _ => ?_
    unfold etaTerm
    split
    · rw [PairingData.matchWeight,collect_cutoff _ _ _ P.nil hm (by omega),mul_zero,
        tmul_zero,smul_zero]
    · rfl
  · rfl

theorem etaTuple_map (hh : φ P.hbar = Q.hbar) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    φ.toLinearMap.lTensor _ (etaTuple hc B Y e) =
      etaTuple hc (B.map φ hi ht) (Y.map φ hi ht) e := by
  have he : φ ∘ (Sum.elim B.coeff Y.coeff ∘ e) =
      Sum.elim (φ ∘ B.coeff) (φ ∘ Y.coeff) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> rfl
  unfold etaTuple
  by_cases hd : (marked e).Nonempty
  · erw [dite_eq_left hd,dite_eq_left hd,map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Presentation.map,etaTerm]
    split
    · rename_i hp
      erw [dite_eq_left hp]
      rw [map_smul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,
        PairingData.matchWeight,map_mul,map_pow,hh,collect_map,he]
      rfl
    · rename_i hp
      erw [dite_eq_right hp,map_zero]
  · erw [dite_eq_right hd,dite_eq_right hd,map_zero]

include hG in
theorem defectMC_natural (hh : φ P.hbar = Q.hbar) (g : G.SpaceAt P (h+r+(t+s)))
    (δ : Coupling G.odd P h t r) :
    (labels G.odd h t r).mapCoupling P Q φ hi ht (defectMC P g δ hc) =
      defectMC Q (G.mapCoupling P Q φ hi ht g)
        ((labels G.odd h t r).mapCoupling P Q φ hi ht δ) hc := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (labels G.odd h t r) P _ δ
  apply Subtype.ext
  change φ.toLinearMap.lTensor (Local G.odd h r) (defectMC P g δ hc).val = _
  rw [defectMC_eq B Y hG hc,defectMC_eq (B.map φ hi ht) (Y.map φ hi ht) hG hc,
    eta_bound B Y hc (le_max_left P.bound Q.bound),
    eta_bound _ _ hc (le_max_right P.bound Q.bound)]
  simp only [map_sum,map_smul,etaTuple_map φ hi ht B Y hc hh]
  rfl

end Oriented
end HTProof.Pairing.Defect
end
