module

public import HTProof.Fields.ExteriorBlock
public import HTProof.Fields.OperatorSubstitution
public import HTProof.Fields.ResidualAmplitude

/-!
# A proper collision evaluated as a marked input

Layer D, D3. Sum all exterior matchings for a fixed inner matching.
Its sign, diagonal coefficient and derivatives then assemble to the
output polynomial of the local bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul JetWord MvPolynomial
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {n k j l H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (h : R) (L : ℝ) {w : Fin l → Fin (n+1)} (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) {B : Finset (Fin (n+1))}

theorem survivingTerm_sum (z : Inside w B) (P : Jets (Fin l) H) :
    (∑ y : Next B z.val, φ.survivingTerm B a (oddPlaces G.odd a)
      (G.fields.coeff a) t r h P L z y) =
    exteriorCrossing B t (H+T) •
    (firstFactor (oddPlaces G.odd a) (G.fields.coeff a) B z (H+T) •
      G.letterAmplitude φ h L (collect (count (oddPlaces G.odd a) w) t r Bᶜ *
        (h ^ loops B.card z.val.val.card * collect (count (oddPlaces G.odd a) w) t r B))
        (collapse B ∘ freeOwner z.val) (a ∘ freeLabel z.val) (firstJet B z T P)) := by
  rw [letterAmplitude,LinearMap.sum_apply,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [TestField.survivingTerm,matchingAmplitude_eq]
  split
  · rw [G.fields.free_pair]
    have he : oddPlaces G.odd (a ∘ freeLabel z.val) = freeOdd z.val (oddPlaces G.odd a) :=
      G.fields.free_odd a z.val
    rw [he,smul_smul,smul_smul,mul_comm _ (exteriorCrossing _ _ _),mul_assoc]
    rfl
  · rw [smul_zero,smul_zero]

variable {hi : B.card = j+1} (q : Matching (sectionOwner w hi))

theorem letterAmplitude_vacuum (ho : Bᶜ.card = k+1) (hp : ¬(unused q).Nonempty)
    (b : R) (P : Jets (Fin (unused (includeMatching q).val).card) H) :
    G.letterAmplitude φ h L b (nextOwner q) (nextLabels q a) P = 0 := by
  refine G.letterAmplitude_empty φ h L b _ (by rw [ho]; omega) ?_ P
  rintro ⟨i,he⟩
  exact hp ((surviving_include q).mp ⟨_,freeLabel_mem _ i,(collapse_last _ _).mp he⟩)

variable (x : Fin (n+1) → JetWord ι H) (u : Fin l → MvPolynomial (Fin H) ℂ)
  (hG : G.fields.Compatible) (hd : 0 < H+T)

include hG hd in
theorem survivingTerm_include (ho : Bᶜ.card = k+1) (hw : Monotone w)
    (hr : ∀ i, Reads w a u i (x i)) :
    (if allowedFirst B (includeMatching q) H T then
      ∑ y : Next B (includeMatching q).val, φ.survivingTerm B a (oddPlaces G.odd a)
        (G.fields.coeff a) t r h (tensorJets u) L (includeMatching q) y else 0) =
    exteriorCrossing B t (H+T) •
      G.lastAmplitude φ h L (x ∘ Bᶜ.orderEmbOfFin ho)
        (collect (count (oddPlaces G.odd a) w) t r Bᶜ *
          (h ^ loops B.card q.val.card * collect (count (oddPlaces G.odd a) w) t r B))
        (a ∘ sectionLabel w B ∘ freeLabel q)
        (G.outputPolynomial (a ∘ sectionLabel w B) q (tensorJets (u ∘ sectionLabel w B))) := by
  rw [G.survivingTerm_sum,firstFactor_eq q G a hw,include_card,outputPolynomial]
  simp only [allowed_include]
  by_cases hp : (unused q).Nonempty
  · simp only [hp,and_true]
    split
    · rw [← together_tensorJets w B u,firstJet_together,map_smul]
      exact congrArg (exteriorCrossing B t (H+T) • ·) (congrArg (_ • ·)
        (G.letterAmplitude_residual φ h L _ a hG hd q x u ho hr (Finset.card_pos.mpr hp) _))
    · rw [map_zero,smul_zero]
  · simp only [hp,and_false,ite_false,map_zero,smul_zero]
    split
    · have he := G.letterAmplitude_vacuum φ h L a q ho hp
      unfold nextOwner nextLabels at he
      rw [he,smul_zero,smul_zero]
    · rfl

end HTProof.Pairing.Operator.PairingData
end
