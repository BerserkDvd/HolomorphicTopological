module

public import HTProof.Fields.IntrinsicReindexAmplitude

/-!
# The sum over the matchings as a function of the last word

Layer F, for statement D8 of `SPEC.md`, section 7. The sum `amplitude` over the matchings at the
scale `L` depends only on the words at the vertices, and not on the order in which the letters of
different vertices are listed (`amplitude_reads`). The function `last` is this sum for fixed words
at the first `n` vertices, as a linear function of the word at the last vertex.

`amplitude_residual`: let `B` be a set of vertices and `q` a matching of letters at the vertices in
`B` which leaves a letter. Let `P` be a polynomial in the derivatives of the letters which remain at
`B`. The sum over the matchings of all remaining letters, for the graphs in which `B` is contracted
to one vertex, is `last` for the words at the vertices outside `B`. The letters which remain at `B`,
with the polynomial `P`, are then the last word.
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
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
open LoopPolynomial

/-- **The sum over the matchings as a function of the last word.** The words `x` are at the first
`n` vertices and the letters `a` at the last one, and the argument is a polynomial in the
derivatives of the letters `a`. The coefficient `b` can depend on the number of the odd letters
among them. -/
def last : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  (amplitude G A φ ℏ L D (b (oddPlaces (Sum.elim G.odd A.odd) a).card) (appendOwner (JetWord.owner x) l)
    (Fin.append (JetWord.labels x) a)).comp (appendPolynomial (tensorJets (jets x)) l)

include hG hA hd

/-- **The sum over the matchings depends only on the words at the vertices.** The letters `a` at the
vertices `w`, with the derivatives `u`, are the letters of the words `z i` in any order in which the
letters of each word have their order (`Reads`). -/
theorem amplitude_reads (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (c : R)
    (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hr : ∀ i, Reads w a u i (z i)) :
    amplitude G A φ ℏ L D c w a (tensorJets u) =
      amplitude G A φ ℏ L D c (JetWord.owner z) (JetWord.labels z) (tensorJets (jets z)) := by
  have e : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  have hm := amplitude_reindex G A φ ℏ L D c a hG hA hd e (tensorJets u)
  rw [withinSign_stable _ (sort_stable w),one_smul,Equiv.symm_symm,rename_tensorJets] at hm
  exact hm.symm.trans (reads_unique _ _ _ z (Tuple.monotone_sort w)
    (fun i => reads_sort _ _ _ (hr i))
    (fun {_} w' a' u' _ => amplitude G A φ ℏ L D c w' a' (tensorJets u')))

/-- If the letters are those of the words `x` at the first vertices and of the word `y` at the last
one, the sum over the matchings is the value of `last` at `y`. -/
theorem amplitude_last (c : R) (y : JetWord (ι ⊕ κ) (h+r)) (w : Fin l → Fin (n+1))
    (a : Fin l → ι ⊕ κ) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hr : ∀ i, Reads w a u i (finalWord x y i)) :
    amplitude G A φ ℏ L D c w a (tensorJets u) =
      last G A φ ℏ L D x (fun _ => c) y.label (tensorJets y.jet) := by
  rw [last,LinearMap.comp_apply,append_tensor,
    amplitude_reads G A φ ℏ L D hG hA hd _ c _ _ _ hr,
    amplitude_reads G A φ ℏ L D hG hA hd _ c _ _ _ (append_reads x y)]

variable {j : ℕ} {B : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)}
  {hi : B.card = j+1}

/-- **A polynomial at the contracted vertex.** The sum over the matchings of the letters which
remain after a matching `q` of letters at the vertices in `B`, with the polynomial `P` in the
derivatives of those at `B`, is the value of `last` at `P`. -/
theorem amplitude_residual (E : Finset (Fin (Bᶜ.card+1))) (c : R) (a : Fin l → ι ⊕ κ)
    (u : Fin l → MvPolynomial (Fin (h+r)) ℂ) (q : Matching (sectionOwner w hi))
    (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (hr : ∀ i, Reads w a u i (z i))
    (hp : 0 < (unused q).card) (P : Jets (Fin (unused q).card) (h+r)) :
    amplitude G A φ ℏ L E c (nextOwner q) (nextLabels q a)
      (injectJet q (tensorJets (u ∘ sectionLabel w Bᶜ)) P) =
      last G A φ ℏ L E (z ∘ Bᶜ.orderEmbOfFin rfl) (fun _ => c)
        (a ∘ sectionLabel w B ∘ freeLabel q) P := by
  rw [← separate_sum P,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul]
  have hs := amplitude_last G A φ ℏ L E (z ∘ Bᶜ.orderEmbOfFin rfl) hG hA hd c _ _ _ _
    (reads_residual a u q (Pairing.separate m.val) z hr hp)
  rw [← residual_tensor] at hs
  exact congrArg (P.coeff m.val • ·) hs
end HTProof.Pairing.Defect.Intrinsic.Volume
end
