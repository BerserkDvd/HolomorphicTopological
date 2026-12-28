module

public import HTProof.Universal.DefectCutOperator

/-!
# Integrating the exterior clocks

Section 7, U8(d). Positive-time substitution extends to the full
exterior cube for every proper cut. Each operator word integrates
against its own contracted graph density.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory BoxTrace MvPolynomial Filter Topology
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  {L : ℝ}

def graphValue (L : ℝ) := ∫ t' in cube m L, positionFibre D G u a t'

def outerValue (L : ℝ) (w : List (G.InsertionVar C (h+r))) :=
  graphValue (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) L

def contracted (L : ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    outerValue D G C u a L (Finsupp.toMultiset d).toList

theorem positionFibre_integrable (hm : 0 < m) (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (ha : IsTestData a) (hL : 0 < L) :
    IntegrableOn (positionFibre D G u a) (cube m L) := by
  cases m with
  | zero => omega
  | succ m => exact (test_converges u hg hd hc ha).absolute hL

theorem contracted_integral (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) (hn : C.Nonempty ∨ P = 0) :
    IntegrableOn (fun t' => fibreDual D G C u a t' P) (cube (G.edgeSet C)ᶜ.card L) ∧
      (∫ t' in cube (G.edgeSet C)ᶜ.card L, fibreDual D G C u a t' P) =
        contracted D G C u a L P := by
  rcases hn with hn|rfl
  case inr => simp
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    let w := (Finsupp.toMultiset d).toList
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh (t') : fibreDual D G C u a t' (monomial d 1) =
        ∫ z, outerKernel D G C u a t' w z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    have hv : contracted D G C u a L (monomial d 1) = outerValue D G C u a L w :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,integral_const_mul,hh,hv]
    refine ⟨?_,rfl⟩
    exact (positionFibre_integrable _ _ (G.outerWord C u ++ w.filterMap Sum.getRight?).get _
      (outer_positive G C hg hn hp) (G.connected_contract C hg hn)
      (outer_marked C hd) hc (ha.partialJet (collapse C) (w.filterMap Sum.getLeft?)) hL).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

theorem contracted_word (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (w : List (G.InsertionVar C (h+r))) :
    contracted D G C u a L (variablesOf w) = outerValue D G C u a L w := by
  rw [← (contracted_integral D G C u a hg hd hc hp ha hL _ (.inl hn)).2]
  simp_rw [fibre_word D G C u a ha]
  rfl

theorem index_window {p : ℕ} {I : Type} [Fintype I] (σ : Fin p ≃ I)
    (c L : ℝ) (g : (Fin p → ℝ) → ℂ) :
    (∫ u in region (fun _ : I => c) (fun _ => L), g (u ∘ σ)) =
      ∫ t' in Set.Icc (fun _ => c) (fun _ => L), g t' := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  have hφ (u : I → ℝ) : φ u = u ∘ σ := by
    funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin p => ℝ) σ.symm u (σ j)
    rw [σ.symm_apply_apply] at h
    exact h
  let B := region (fun _ : Fin p => c) (fun _ => L)
  have he : φ ⁻¹' B = region (fun _ => c) (fun _ => L) := by
    ext u
    simp only [Set.mem_preimage,hφ,B,region,Set.mem_pi,Set.mem_univ,true_implies,Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => u i ∈ Set.Ioc c L)).symm
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  have h := hm.setIntegral_preimage_emb φ.measurableEmbedding g B
  rw [he] at h
  rw [← integral_region_eq]
  simpa only [Function.comp_def,hφ,B] using h

end HTProof.Graph.Defect
end
