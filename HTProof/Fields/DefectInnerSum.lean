module

public import HTProof.Fields.DefectSelected

/-!
# Summing over matchings of the isolated inner word

Section 7, D3. The interior matching now depends only on the inner
vertices. An empty output would isolate the quotient root. The
connected exterior amplitude therefore suppresses it.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (a : Fin l → ι)
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (hc : 0 < r+s)
  {w : Fin l → Fin (n+1)} {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner w hB))

theorem vacuum (ho : 0 < Bᶜ.card) (hf : ¬(unused q).Nonempty)
    (b : R) (P : Jets (Fin (unused (includeMatching q).val).card) (h+r)) :
    amplitude G φ ℏ L (outerMarks D B) b (nextOwner q) (nextLabels q a) P = 0 := by
  refine amplitude_empty G φ ℏ L _ b _ ho ?_ P
  rintro ⟨i,he⟩
  exact hf ((surviving_include q).mp ⟨_,freeLabel_mem _ i,(collapse_last _ _).mp he⟩)

def selected (U : Fin l → MvPolynomial (Fin (h+r)) ℂ) :=
  volumeSign (outerMarks D B) h t r s •
    (exteriorCrossing B u (rootDegree D B h t r s) •
      amplitude G φ ℏ L (outerMarks D B)
        (collect (count (oddPlaces G.odd a) w) u c Bᶜ *
          (ℏ ^ loops B.card q.val.card * collect (count (oddPlaces G.odd a) w) u c B))
        (nextOwner q) (nextLabels q a)
        (injectJet q (tensorJets (U ∘ sectionLabel w Bᶜ))
          (output G (resize hB (innerMarks D B)) hc (a ∘ sectionLabel w B) q
            (tensorJets (U ∘ sectionLabel w B)))))

theorem remaining_eq (ho : 0 < Bᶜ.card) (hm : Monotone w)
    (U : Fin l → MvPolynomial (Fin (h+r)) ℂ) :
    (if firstActive B (includeMatching q) then
        remaining G φ ℏ L D a u c hc (includeMatching q) (tensorJets U) else 0) =
      selected G φ ℏ L D a u c hc q U := by
  rw [selected,remaining,include_card]
  by_cases ha : firstActive B (includeMatching q)
  · rw [ite_eq_left ha]
    by_cases hf : (unused q).Nonempty
    · rw [← together_tensorJets w B U,selected_output q D hc G a hm ha hf]
      rfl
    · have hh := vacuum G φ ℏ L D a q ho hf
      unfold nextOwner nextLabels at *
      rw [hh,hh]
  · rw [ite_eq_right ha]
    have hz : ¬(q.val.Nonempty ∧ (graph q).Connected ∧ (unused q).Nonempty) :=
      fun he => ha ((active_include q).mpr ⟨he.1,he.2.1⟩)
    simp [output,hz]

theorem inner_sum (hw : Monotone w) (hB : B.card = k+1) (ho : 0 < Bᶜ.card)
    (U : Fin l → MvPolynomial (Fin (h+r)) ℂ) :
    survivingBlock (w := w) D B hc φ a (oddPlaces G.odd a) (G.fields.coeff a) u c ℏ
      (tensorJets U) L =
      ∑ q : Matching (sectionOwner w hB), selected G φ ℏ L D a u c hc q U := by
  rw [surviving_block,← (sectionEquiv w hB).sum_comp]
  exact Finset.sum_congr rfl fun q _ => remaining_eq G φ ℏ L D a u c hc q ho hw U

end HTProof.Pairing.Marked
end
