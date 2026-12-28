module

public import HTProof.Fields.DefectLastRule
public import HTProof.Fields.WardIdentity

/-!
# Reading the exterior amplitude in its last slot

Section 7, D3. Sort the remaining letters by their quotient vertex,
preserving order within every fibre. Every surviving inner letter
then belongs to the last word.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect LoopPolynomial

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

include hG hc

theorem amplitude_reads (z : Fin (n+1) → JetWord ι (h+r)) (c : R)
    (w : Fin l → Fin (n+1)) (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hr : ∀ i, Reads w a u i (z i)) :
    amplitude G φ ℏ L D c w a (tensorJets u) =
      amplitude G φ ℏ L D c (JetWord.owner z) (JetWord.labels z) (tensorJets (jets z)) := by
  have e : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  have hm := amplitude_move G φ ℏ L D c a hG (by omega) e (tensorJets u)
  rw [withinSign_stable _ (sort_stable w),one_smul,Equiv.symm_symm,rename_tensorJets] at hm
  exact hm.symm.trans (reads_unique _ _ _ z (Tuple.monotone_sort w)
    (fun i => reads_sort _ _ _ (hr i))
    (fun {_} w' a' u' _ => amplitude G φ ℏ L D c w' a' (tensorJets u')))

theorem amplitude_last (c : R) (y : JetWord ι (h+r)) (w : Fin l → Fin (n+1))
    (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hr : ∀ i, Reads w a u i (finalWord x y i)) :
    amplitude G φ ℏ L D c w a (tensorJets u) =
      last G φ ℏ L D x (fun _ => c) y.label (tensorJets y.jet) := by
  rw [last,LinearMap.comp_apply,append_tensor,
    amplitude_reads G φ ℏ L D hG hc _ c _ _ _ hr,
    amplitude_reads G φ ℏ L D hG hc _ c _ _ _ (append_reads x y)]

variable {j : ℕ} {B : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)}
  {hi : B.card = j+1}

theorem amplitude_residual (E : Finset (Fin (Bᶜ.card+1))) (c : R) (a : Fin l → ι)
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ) (q : Matching (sectionOwner w hi))
    (z : Fin (n+1) → JetWord ι (h+r)) (hr : ∀ i, Reads w a u i (z i))
    (hp : 0 < (unused q).card) (P : Jets (Fin (unused q).card) (h+r)) :
    amplitude G φ ℏ L E c (nextOwner q) (nextLabels q a)
      (injectJet q (tensorJets (u ∘ sectionLabel w Bᶜ)) P) =
      last G φ ℏ L E (z ∘ Bᶜ.orderEmbOfFin rfl) (fun _ => c)
        (a ∘ sectionLabel w B ∘ freeLabel q) P := by
  rw [← separate_sum P,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul]
  have hs := amplitude_last G φ ℏ L E (z ∘ Bᶜ.orderEmbOfFin rfl) hG hc c _ _ _ _
    (reads_residual a u q (separate m.val) z hr hp)
  rw [← residual_tensor] at hs
  exact congrArg (P.coeff m.val • ·) hs

end HTProof.Pairing.Marked
end
