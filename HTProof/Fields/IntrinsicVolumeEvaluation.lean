module

public import HTProof.Fields.IntrinsicVolumeAmplitude
public import HTProof.Fields.IntrinsicJetRule

/-!
# The mixed part of the effective action as a sum over matchings

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part of the effective action is the
value without cut-off of a formal sum of graphs with bulk and defect vertices. It is obtained by
integrating over the positions and then over the times in `(0, L]` (`integrate`, `effective_eq`).

For given words at the vertices this is the sum `amplitude` over the matchings of their letters, at
the product of the coefficients of the words in the order of the vertices, with the sign for moving
the coefficients past the letters (`effective_block`). The signs of the graphs are those of
`volumeOrientation`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 140000

open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
open HTProof.Pairing.Defect.Intrinsic.Momentum
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))

open Graph.Defect.Intrinsic

/-- The amplitudes at the scale `L` of a formal sum of graphs: the integrals over the positions and
then over the times in `(0, L]`. -/
def integrate (L : ℝ) : Mixed h t r s σ R →ₗ[ℂ] Response σ R :=
  Graph.Defect.Intrinsic.Series.eval fun d => Graph.Defect.Intrinsic.graphValue d.D d.G d.E d.q d.a L

omit [LinearOrder σ] [Fintype σ] in
/-- The value without cut-off of a formal sum of graphs is given by `integrate`. -/
theorem effective_eq (x : Mixed h t r s σ R) : x.effective L = integrate L x := by
  unfold Graph.Defect.Intrinsic.Series.effective integrate
  suffices (fun d : Graph.Defect.Intrinsic.Diagram h t r s => Graph.Defect.value d.density L) =
      (fun d => Graph.Defect.Intrinsic.graphValue d.D d.G d.E d.q d.a L) by rw [this]
  funext d
  unfold Graph.Defect.Intrinsic.Diagram.density Graph.Defect.Intrinsic.density
  rw [output_top]
  rfl

section
variable (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (w : Fin k → Fin (n+1))
  (a : Fin k → ι ⊕ κ) (b : R) (B : Graph (n+1) m) (hg : B.Connected)
  (hk : 0 < k) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)

/-- The amplitude of a graph for a polynomial in the shifts of the edges and in the derivatives of
the letters. -/
theorem effective_polynomial (hm : 0 < m) (U : EdgeJets m (Fin k) (h+r)) :
    integrate L (polynomial φ D hd hu a w b B hg hk E he U) =
      Transfer.evaluateEdges φ a w D B E L U ⊗ₜ[ℂ] b := by
  cases m with
  | zero => omega
  | succ m =>
    conv_rhs => rw [U.as_sum,map_sum,TensorProduct.sum_tmul]
    simp only [polynomial,map_sum,map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show monomial p (U.coeff p) = U.coeff p • monomial p (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,← TensorProduct.smul_tmul',
      Transfer.evaluateEdges_apply,TensorProduct.sum_tmul]
    simp only [edgeWord,integrate,map_sum,Graph.Defect.Intrinsic.Series.eval,Finsupp.lsum_single,
      LinearMap.smul_apply,LinearMap.id_apply,Transfer.edgeValue_monomial,
      ← TensorProduct.smul_tmul']
    rfl

/-- The amplitude of the term of a matching of the letters of the words `x` is the contribution
`matching`. -/
theorem effective_term (hn : 0 < n) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    integrate L (term D hd hu G A φ (volumeOrientation h t r s) ℏ x u c p) =
      matching G A φ ℏ L D (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)
        (JetWord.labels x) p (tensorJets (jets x)) := by
  rw [matching_eq,term]
  split
  · rename_i hp
    have hm : 0 < p.val.card := by
      have ht := edge_bound _ hp.1
      omega
    dsimp only
    rw [map_smul,effective_polynomial G A φ L D hd hu _ _ _ _ _ _ _ _ hm]
    rfl
  · exact map_zero _
end

/-- The contribution of a matching for the coefficient `z * b * c` is obtained from that for the
coefficient `1`: the powers of the loop parameter stand in front of `z`. -/
theorem matching_weight {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ) (p : Matching w)
    (U : Jets (Fin l) (h+r)) (z b c : R) :
    WordSum.weight _ z c (matching G A φ ℏ L D 1 a p U) b =
      matching G A φ ℏ L D (z * b * c) a p U := by
  rw [matching_eq,matching_eq]
  split
  · rw [mul_one,map_smul,LinearMap.smul_apply,WordSum.weight_tmul]
  · simp

/-- **The amplitude for given words at the vertices**: the sum over the matchings for the
coefficient `1`, times the sign for moving the coefficients past the letters, with the product of
the coefficients inserted. -/
theorem effective_block (hn : 0 < n) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (degree (Sum.elim G.odd A.odd) ∘ x) u (width D h t r s)) :
    integrate L (∑ p, term D hd hu G A φ (volumeOrientation h t r s) ℏ x u c p) =
      WordSum.weight _ 1 1
        (WordSum.phase h t r s D (degree (Sum.elim G.odd A.odd) ∘ x) •
          amplitude G A φ ℏ L D 1 (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)))
        (List.ofFn c).prod := by
  rw [map_sum,amplitude,LinearMap.sum_apply,map_smul,map_sum,
    LinearMap.smul_apply,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [effective_term G A φ ℏ L D hd hu hn,WordSum.collect_eq _ _ _ hp,
    matching_weight,one_mul,mul_one,matching_eq,matching_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
    rfl
  · rw [smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
