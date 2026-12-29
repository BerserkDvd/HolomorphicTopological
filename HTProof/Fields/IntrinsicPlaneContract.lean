module

public import HTProof.Fields.IntrinsicMixedContract
public import HTProof.Fields.IntrinsicPlaneClass

/-!
# The insertion of the bracket of the theory on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. In a term of the anomaly an inner graph is
contracted to one vertex, the last vertex of the outer graph. Let the inner vertices carry words `y`
on the defect with coefficients `v`, and let the other vertices of the outer graph carry the words
`x`. Then the sum over the matchings of the letters of `y` (`contracted`) is the insertion of the
bracket of the words `y` in the theory on the defect at the last vertex (`plane_contract`).

In `contracted` the sign for moving the coefficients of the words `x` past the interaction at the
last vertex is the same for all matchings. It is also the sign in the insertion, because the parity
of the letters which a matching leaves is determined by the parities of the coefficients `v`
(`output_cross`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 180000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial
variable (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)

variable (d : ℕ) (c : R) (y : Fin (k+1) → JetWord (Label ι κ r) h)
  (u : Fin (k+1) → ℕ) (v : Fin (k+1) → R)

/-- **The inner graphs with all vertices on the defect insert the bracket of the theory on the
defect.** The words `y` have, together with their coefficients, the parity `h+t`. -/
theorem plane_contract
    (hp : Profile (degree (theory G.odd A r).odd ∘ y) u (width Finset.univ h t r s)) :
    LoopPolynomial.carry (defectMap G A φ ℏ L D x (Marked.crossed d c) ht hc hL hn hd)
      ((theory G.odd A r).wordBracket ht y u v ℏ) =
    contracted G A φ ℏ L D x hc d c Finset.univ (defectWord ∘ y) u v := by
  have hw : JetWord.labels (defectWord ∘ y) = Prod.fst ∘ asJet ∘ JetWord.labels y := rfl
  have he : degree (Sum.elim G.odd A.odd) ∘ (defectWord ∘ y) =
      degree (theory G.odd A r).odd ∘ y := funext fun _ => defect_degree _ _ _
  rw [← plane_bracket G A ℏ ht y u v,map_sum,contracted,hw,he]
  have hj : jets (defectWord ∘ y) = (fun i : Fin (size y) =>
      rename (Fin.castAdd r) (jets y i) * Marked.normalMonomial h ((asJet ∘ JetWord.labels y) i)) := rfl
  rw [hj]
  change _ = _ • full G A φ ℏ L D x _ hc Finset.univ (JetWord.owner y)
    (Prod.fst ∘ asJet ∘ JetWord.labels y) (fun i => rename (Fin.castAdd r) (jets y i) * Marked.normalMonomial h ((asJet ∘ JetWord.labels y) i))
  rw [full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Marked.lift_tensor (a := asJet ∘ JetWord.labels y) (jets y),carry_tmul,last_output,last_cross,PairingData.matchWeight]
  let a := Prod.fst ∘ asJet ∘ JetWord.labels y
  let Q := Marked.liftJets h (asJet ∘ JetWord.labels y) (tensorJets (jets y))
  by_cases hz : output G A Finset.univ hc a q Q = 0
  · rw [hz,map_zero,smul_zero,smul_zero]
  · have hu : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) (JetWord.owner y)) u
        (width Finset.univ h t r s) := by
      unfold a
      rw [Transfer.plane_odd,count_owner]
      exact hp
    rw [output_cross G A a Finset.univ hc u q Q ht Finset.univ_nonempty d hu hz]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
