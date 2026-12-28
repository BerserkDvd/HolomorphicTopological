module

public import HTProof.Fields.LastDescent
public import HTProof.Fields.ResidualWords

/-!
# Exterior evaluation on the residual word

Layer D, D3. Sorting the remaining letters gives the exterior
words followed by the inner output. A vacuum output leaves the
last vertex isolated, so that no connected term remains.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul MvPolynomial
open scoped Classical

variable {n k j l H T : ℕ} {w : Fin l → Fin (n+1)}

theorem last_occurs (p : Matching w) (hn : 0 < n) (hg : (graph p).Connected) :
    ∃ i, w i = Fin.last n := by
  obtain he | ⟨v,_,e,he | he⟩ := (hg 0 (Fin.last n)).cases_tail
  · have hh := congrArg Fin.val he
    simp only [Fin.val_last,Fin.val_zero] at hh
    exact (hn.ne' hh).elim
  · exact ⟨_,he.2⟩
  · exact ⟨_,he.1⟩

namespace Operator.PairingData

open JetWord

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (L : ℝ) (b : R) (a : Fin l → ι)

theorem letterAmplitude_empty (hn : 0 < n) (hw : ¬ ∃ i, w i = Fin.last n)
    (P : Jets (Fin l) H) : G.letterAmplitude φ h L b w a P = 0 := by
  rw [letterAmplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matchingAmplitude_eq,ite_eq_right (fun hp => hw (last_occurs p hn hp.1))]

variable (hG : G.fields.Compatible) (hd : 0 < H+T)
include hG hd

theorem letterAmplitude_final (hk : n = k+1) (x : Fin n → JetWord ι H) (y : JetWord ι H)
    (u : Fin l → MvPolynomial (Fin H) ℂ)
    (hr : ∀ i, Reads w a u i (finalWord x y i)) :
    G.letterAmplitude φ h L b w a (tensorJets u) =
      G.lastAmplitude φ h L (x ∘ Fin.cast hk.symm) b y.label (tensorJets y.jet) := by
  subst n
  rw [G.letterAmplitude_words φ h L b a hG hd _ _ _ hr,G.lastAmplitude_word φ h L _ hG hd]
  rfl

variable {B : Finset (Fin (n+1))} {hi : B.card = j+1}
  (q : Matching (sectionOwner w hi)) (x : Fin (n+1) → JetWord ι H)
  (u : Fin l → MvPolynomial (Fin H) ℂ)

theorem letterAmplitude_residual (ho : Bᶜ.card = k+1) (hr : ∀ i, Reads w a u i (x i))
    (hp : 0 < (unused q).card) (P : Jets (Fin (unused q).card) H) :
    G.letterAmplitude φ h L b (nextOwner q) (nextLabels q a)
      (injectJet q (tensorJets (u ∘ sectionLabel w Bᶜ)) P) =
    G.lastAmplitude φ h L (x ∘ Bᶜ.orderEmbOfFin ho) b
      (a ∘ sectionLabel w B ∘ freeLabel q) P := by
  have he : (x ∘ Bᶜ.orderEmbOfFin rfl) ∘ Fin.cast ho.symm = x ∘ Bᶜ.orderEmbOfFin ho := by
    rw [Function.comp_assoc]
    exact congrArg (x ∘ ·) (Finset.orderEmbOfFin_unique ho
      (fun _ => Bᶜ.orderEmbOfFin_mem rfl _)
      ((Bᶜ.orderEmbOfFin rfl).strictMono.comp (Fin.castOrderIso ho.symm).strictMono))
  rw [← separate_sum P,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul]
  have hs := G.letterAmplitude_final φ h L b _ hG hd ho _ _ _
    (reads_residual a u q (separate m.val) x hr hp)
  rw [he,← residual_tensor] at hs
  exact congrArg (P.coeff m.val • ·) hs

end Operator.PairingData
end HTProof.Pairing
end
