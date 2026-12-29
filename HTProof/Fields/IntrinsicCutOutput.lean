module

public import HTProof.Fields.DefectInnerSum
public import HTProof.Fields.IntrinsicCutScalar
public import HTProof.Fields.IntrinsicVolumeAmplitude

/-!
# The polynomial which results from a matching

Layer F, for statement D8 of `SPEC.md`, section 7. `output` is the result of a matching `p`, as a
polynomial in the derivatives of the remaining letters. It contains the sign, the scalars and the
weight of the graph.

* `weighted_output`: for a matching `q` of the letters at the vertices in a set `B` it is the
  contraction of the inner matching `includeMatching q` with all its factors.
* `vacuum`: if `q` leaves no letter, the sum over the outer matchings is zero, because the vertex
  which replaces `B` cannot be connected with the others. This uses `amplitude_empty`.
* `amplitude_smul`: a complex factor of the coefficient can be moved to the polynomial.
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

open Transfer

/-- **The result of the matching `p`** for a polynomial `P` in the derivatives of the letters `a`:
the contraction of the pairs with the weight of the graph, times the Wick factor and the sign
`faceOrientation`. It is zero unless `p` has a pair, some letter remains, and the graph is connected
with `τ = 0`. -/
def output {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ) (p : Matching w)
    (P : Jets (Fin l) (h+r)) : Jets (Fin (unused p).card) (h+r) :=
  if p.val.Nonempty ∧ (graph p).Connected ∧ (unused p).Nonempty then
    let E := colors D w a p
    (faceScalar D (graph p) E h t r s *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
        insert D (graph p) E (Function.Embedding.refl _) (freeOwner p) t hc (arrange p P)
  else 0

variable (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)}

/-- The amplitude of graphs with at least two vertices is zero if no letter is at the last vertex,
because then no graph is connected. -/
theorem amplitude_empty (b : R) (hn : 0 < n) (hw : ¬ ∃ i, w i = Fin.last n)
    (P : Jets (Fin l) (h+r)) : amplitude G A φ ℏ L D b w a P = 0 := by
  rw [amplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matching_eq,ite_eq_right (fun hp => hw (last_occurs p hn hp.1))]

/-- A complex factor of the coefficient is a factor of the polynomial. -/
theorem amplitude_smul (b : R) (d : ℂ) (P : Jets (Fin l) (h+r)) :
    amplitude G A φ ℏ L D (d • b) w a P = amplitude G A φ ℏ L D b w a (d • P) := by
  rw [map_smul,amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matching_eq,matching_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
  · rw [smul_zero]

variable {B : Finset (Fin (n+1))} {hB : B.card = k+1}
    (q : Matching (sectionOwner w hB))

/-- The sum over the outer matchings is zero if the inner matching leaves no letter at the vertices
in `B`. -/
theorem vacuum (ho : 0 < Bᶜ.card) (hf : ¬(unused q).Nonempty)
    (b : R) (P : Jets (Fin (unused (includeMatching q).val).card) (h+r)) :
    amplitude G A φ ℏ L (outerMarks D B) b (nextOwner q) (nextLabels q a) P = 0 := by
  refine amplitude_empty G A φ ℏ L _ _ b ho ?_ P
  rintro ⟨i,he⟩
  exact hf ((surviving_include q).mp ⟨_,freeLabel_mem _ i,(collapse_last _ _).mp he⟩)

/-- The contraction of the inner matching `includeMatching q`, with its sign and scalars, is the
result `output` of `q` for the letters at the vertices in `B`, times the polynomial `Q` for the
other letters. -/
theorem weighted_output (hm : Monotone w) (ha : firstActive B (includeMatching q))
    (hf : (unused q).Nonempty) (P : Jets (Fin (sectionSet w B).card) (h+r))
    (Q : Jets (Fin (sectionSet w Bᶜ).card) (h+r)) :
    (faceScalar (innerMarks D B) (insideGraph B (includeMatching q))
      (colors D w a (includeMatching q).val) h t r s *
        insideFactor B (includeMatching q) (oddPlaces (Sum.elim G.odd A.odd) a)
          (pair G A D w a)) • Transfer.first D B (includeMatching q) a t hc (together w B P Q) =
      injectJet q Q (output G A (Marked.resize hB (innerMarks D B)) hc
        (a ∘ sectionLabel w B) q P) := by
  have he := (Marked.active_include q).mp ha
  rw [output,ite_eq_left ⟨he.1,he.2,hf⟩,inside_eq q D a G A hm,
    first_together,faceScalar_include]
  dsimp only
  rw [map_smul]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end
