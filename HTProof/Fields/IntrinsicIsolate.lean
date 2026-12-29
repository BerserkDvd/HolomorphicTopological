module

public import HTProof.Fields.IntrinsicCutSum
public import HTProof.Fields.IntrinsicResidual

/-!
# The contribution of a set of vertices with its result at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude `last` has given words at the first
`n` vertices, and at the last vertex a polynomial in the derivatives of some letters
(`IntrinsicResidual.lean`).

* `full` is the sum over all matchings of a list of letters, where the result of each matching is
  placed at the last vertex.
* `slice` is this sum for the words at the vertices in a set `B`, with the other words at the first
  vertices.
* `isolate`: the contribution `selected` of the set `B` to the anomaly is `slice`. So the inner sum
  depends only on the words at `B`, and the outer sum only on the result of the inner one.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 175000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (hc : 0 < r+s)
open LoopPolynomial

/-- The sum over all matchings `q` of the letters `a` at the vertices `w`, with the polynomials `v`
in their derivatives, of the amplitude at the scale `L` with the result of `q` at the last vertex
and the words `x` at the other vertices. `E` is the set of the vertices on the defect for the graph
of `q`, and `D` for the graphs with the words `x`. `b j` is the coefficient for a matching with `j`
pairs. -/
def full (E : Finset (Fin (k+1))) (w : Fin l → Fin (k+1))
    (a : Fin l → ι ⊕ κ) (v : Fin l → MvPolynomial (Fin (h+r)) ℂ) : Response σ R :=
  ∑ q : Matching w, last G A φ ℏ L D x (fun _ => b q.val.card)
    (a ∘ freeLabel q) (output G A E hc a q (tensorJets v))

variable (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  (B : Finset (Fin (n+1))) (hi : B.card = k+1)

/-- The coefficient for a matching of the letters at `B` with `j` pairs: the coefficients of the
words outside `B`, the power of the loop parameter, and the coefficients of the words at `B`. -/
def blockCoeff (j : ℕ) : R :=
  let f := degree (Sum.elim G.odd A.odd) ∘ z
  collect f u c Bᶜ * (ℏ ^ loops B.card j * collect f u c B)

/-- The contribution of the set `B` as a sum over the matchings of the words at its vertices, with
the result at the last vertex and the other words at the first vertices. -/
def slice : Response σ R :=
  let y := z ∘ B.orderEmbOfFin hi
  exteriorCrossing B u (rootDegree D B h t r s) •
      full G A φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl) (blockCoeff G A ℏ z u c B)
        hc (Marked.resize hi (innerMarks D B)) (JetWord.owner y) (JetWord.labels y) (jets y)

/-- **The contribution of the set `B` depends on the words at its vertices only through the results
of their matchings.** -/
theorem isolate (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (ho : 0 < Bᶜ.card) (hm : D.Nonempty) (hd : 0 < h+t) (hL : 0 < L)
    (hz : Confined D (JetWord.owner z) (JetWord.labels z)) :
    selected D B hc G A φ ℏ z u c L = slice G A φ ℏ L D hc z u c B hi := by
  have he := reads_unique (sectionOwner (JetWord.owner z) hi) _ _ (z ∘ B.orderEmbOfFin hi)
    (section_mono _ hi (monotone_owner z)) (fun i => reads_section hi i (reads_owner z _))
    (fun {_} w a v _ => full G A φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl)
      (blockCoeff G A ℏ z u c B) hc (Marked.resize hi (innerMarks D B)) w a v)
  rw [selected_clusters G A φ ℏ L D hc z u c hm hi ho hd hL hz,slice,← he,full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hf : (unused q).Nonempty
  · unfold cluster
    dsimp only
    rw [amplitude_residual G A φ ℏ L hG hA hd _ _ _ _ q z
      (reads_owner z) (Finset.card_pos.mpr hf)]
    simp only [Function.comp_assoc,blockCoeff]
  · simp [cluster,output,hf]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
