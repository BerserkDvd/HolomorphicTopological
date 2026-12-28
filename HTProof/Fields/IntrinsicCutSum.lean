module

public import HTProof.Fields.IntrinsicCutOutput

/-!
# Summing over matchings of the selected two-species word
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 750000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1))) (hc : 0 < r+s)
  (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  {B : Finset (Fin (n+1))} {hB : B.card = k+1}
  (q : Matching (sectionOwner (JetWord.owner z) hB))

open Transfer

theorem coefficient_scalar (x : Inside (JetWord.owner z) B) :
    innerCoefficient D B G A ℏ z u c x =
      (faceScalar (innerMarks D B) (insideGraph B x)
        (colors D (JetWord.owner z) (JetWord.labels z) x.val) h t r s *
        insideFactor B x (oddPlaces (Sum.elim G.odd A.odd) (JetWord.labels z))
          (pair G A D (JetWord.owner z) (JetWord.labels z))) •
      (ℏ ^ loops B.card x.val.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ z) u c B) := by
  unfold innerCoefficient faceScalar
  dsimp only
  split
  · rfl
  · rw [zero_mul,zero_smul]

def cluster :=
  let w := JetWord.owner z
  let a := JetWord.labels z
  let U := jets z
  let f := degree (Sum.elim G.odd A.odd) ∘ z
  exteriorCrossing B u (rootDegree D B h t r s) •
    amplitude G A φ ℏ L (outerMarks D B)
      (collect f u c Bᶜ * (ℏ ^ loops B.card q.val.card * collect f u c B))
      (nextOwner q) (nextLabels q a)
      (injectJet q (tensorJets (U ∘ sectionLabel w Bᶜ))
        (output G A (Marked.resize hB (innerMarks D B)) hc (a ∘ sectionLabel w B) q
          (tensorJets (U ∘ sectionLabel w B))))

theorem residual_cluster (ho : 0 < Bᶜ.card) :
    (if firstActive B (includeMatching q) then
      residualInput D B hc G A φ ℏ z u c L (includeMatching q)
        (innerCoefficient D B G A ℏ z u c (includeMatching q)) else 0) =
      cluster G A φ ℏ L D hc z u c q := by
  unfold cluster
  dsimp only
  by_cases ha : firstActive B (includeMatching q)
  · rw [ite_eq_left ha,residualInput]
    by_cases hf : (unused q).Nonempty
    · rw [coefficient_scalar,mul_smul_comm,amplitude_smul,residualJets,
        ← together_tensorJets (JetWord.owner z) B (jets z),
        weighted_output G A D hc _ q (monotone_owner z) ha hf,include_card]
      rfl
    · have hh := vacuum G A φ ℏ L D (JetWord.labels z) q ho hf
      unfold nextOwner nextLabels at *
      rw [hh,hh]
  · rw [ite_eq_right ha]
    have hz : ¬(q.val.Nonempty ∧ (graph q).Connected ∧ (unused q).Nonempty) :=
      fun he => ha ((Marked.active_include q).mpr ⟨he.1,he.2.1⟩)
    simp [output,hz]

theorem selected_clusters (hm : D.Nonempty) (hB : B.card = k+1) (ho : 0 < Bᶜ.card)
    (hd : 0 < h+t) (hL : 0 < L) (hz : Confined D (JetWord.owner z) (JetWord.labels z)) :
    selected D B hc G A φ ℏ z u c L =
      ∑ p : Matching (sectionOwner (JetWord.owner z) hB), cluster G A φ ℏ L D hc z u c p := by
  have hp : B ≠ Finset.univ := by rintro rfl; simp at ho
  rw [selected_amplitudes _ _ _ _ _ _ _ _ _ _ _ hm hp hd hL hz,
    ← (sectionEquiv (JetWord.owner z) hB).sum_comp]
  exact Finset.sum_congr rfl fun p _ => residual_cluster G A φ ℏ L D hc z u c p ho

end HTProof.Pairing.Defect.Intrinsic.Volume
end
