module

public import HTProof.Fields.DefectAmplitudeSymmetry
public import HTProof.Fields.DefectLastEval

/-!
# The sum over the graphs as the amplitude of the words at the vertices

Layer F, for the statements D2 and D3 of `SPEC.md` with a defect (section 7). For given words at the
vertices the sum over the matchings of the integrals (`term`) is the amplitude `evaluate` of these
words (`integral_evaluate`). There are at least two vertices, so a connected graph has an edge. The
amplitude as a function of the word at the last vertex is `last_word`: one takes the function `last`
for the other words, and multiplies on the right by the coefficient of the last word.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct Koszul Operator JetWord Pairing.Defect
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s l : ℕ}

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

variable (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The value of the sum over the matchings** at the scale `L` is the amplitude of the words `x v`
with the coefficients `c v`. -/
theorem integral_evaluate (hn : 0 < n) (hd : D.Nonempty) :
    graphSeries L (∑ p, term D hd G φ ℏ x u c p) = evaluate G φ ℏ L D x u c := by
  rw [map_sum,evaluate,amplitude,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [term,matchingAmplitude_eq]
  split
  · rename_i hp
    have hm : 0 < p.val.card := lt_of_lt_of_le hn (Nat.le_of_succ_le_succ (edge_bound _ hp.1))
    rw [map_smul]
    exact congrArg (wickFactor (oddPlaces G.odd (JetWord.labels x))
      (G.fields.coeff (JetWord.labels x)) p • ·)
      (integral_polynomial φ _ _ D _ L _ hp.2 hd hp.1 hm _)
  · rw [map_zero]

/-- For a real scale `L` the sum over the matchings of the integrals over the times up to `L` is the
amplitude of the words `x v`. -/
theorem effective_evaluate (L : ℝ) (D : Finset (Fin (n+1))) (x : Fin (n+1) → JetWord ι (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (hn : 0 < n) (hd : D.Nonempty) :
    (∑ p, term D hd G φ ℏ x u c p).effective L = evaluate G φ ℏ L D x u c :=
  integral_evaluate G φ ℏ L D x u c hn hd

/-- The amplitude is linear in its coefficient. -/
theorem amplitude_smul (z : ℂ) (b : R) :
    amplitude G φ ℏ L D (z • b) (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)) =
      z • amplitude G φ ℏ L D b (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)) := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matchingAmplitude_eq,matchingAmplitude_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
  · rw [smul_zero]

/-- **The amplitude as a function of the word `y` at the last vertex**, with the coefficient `a` of
parity `j`. The words `w v` with the coefficients `b v` of parities `v v` are at the other
vertices. -/
theorem last_word (hG : G.fields.Compatible) (hc : 0 < r+s)
    (w : Fin n → JetWord ι (h+r)) (v : Fin n → ℕ) (b : Fin n → R)
    (y : JetWord ι (h+r)) (j : ℕ) (a : R) :
    LoopPolynomial.times a (last G φ ℏ L D w
      (crossed (∑ i, v i) (collect (degree G.odd ∘ w) v b Finset.univ))
      y.label (tensorJets y.jet)) =
    evaluate G φ ℏ L D (finalWord w y) (finalWord v j) (finalWord b a) := by
  rw [last_cross,evaluate,final_comp,collect_final_any,amplitude_smul]
  exact congrArg (interchange (∑ i, v i) (degree G.odd y) • ·)
    (amplitude_last G φ ℏ L D w hG hc _ _ _ _ _ (reads_owner (finalWord w y))).symm

end HTProof.Pairing.Marked
end
