module

public import HTProof.Fields.IntrinsicCutWeight
public import HTProof.Fields.IntrinsicWick
public import HTProof.Universal.IntrinsicAllCuts

/-!
# The contributions of the contracted sets as linear maps of the coefficient

Layer F, for statement D8 of `SPEC.md`, section 7. A formal sum of graphs with vertices in the bulk
and on the defect has coefficients in `Grassmann σ ⊗ R`. The linear map `evaluate hc L` replaces
each graph by the sum over the proper subsets `C` of its vertices of the weight of the graph on `C`,
inserted into the integral of the contracted graph at the scale `L`.

For one graph and one set `C` the contribution is a linear function of the coefficient in `R`.

* `wordMap` is this function for the derivatives of the edges in a word `q` and the derivatives of
  the remaining letters in a word `l`. `jetMap` is the function for a polynomial in these
  derivatives. The sign of the insertion is not contained in them.
* `word_contractions`, `jet_contractions`: `evaluate`, applied to the graphs of one matching, is the
  sum over `C` of these functions at the coefficient times the sign of the insertion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator TensorProduct Koszul
open scoped Classical
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] {odd : ι → Bool}
  (φ : TestField odd (h+r) (t+s) σ J)
  (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (E : Finset (Fin m))
  (he : E ⊆ B.edgeSet D) (hc : 0 < r+s) (L : ℝ)
  (a : Fin k → ι) (w : Fin k → Fin (n+1))

/-- The sum over the proper subsets `C` of the vertices of the weight of the graph on `C`, inserted
into the integral of the contracted graph at the scale `L`, as a linear map on formal sums of
graphs. Its value at `expansion` is `quotientSum`. -/
def evaluate (hc : 0 < r+s) (L : ℝ) : Mixed h t r s σ R →ₗ[ℂ] Response σ R :=
  Series.eval (fun d => allCuts d.D d.G d.E d.allowed h t r s hc d.q d.a L)

/-- The contribution of the set `C` as a linear function of the coefficient in `R`, without the sign
of the insertion. The remaining letters have the labels `a` and the vertices `w`. The word `q` lists
the derivatives of the edges and the word `l` those of the remaining letters. -/
def wordMap (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    R →ₗ[ℂ] Response σ R :=
  ∑ j : Fin k → J,
    contracted D B E C q.get (φ.remainderForm a j w l) L (localOperator D C B E q.get t he hc) •
      TensorProduct.mk ℂ _ R (φ.coefficient a j)

/-- The contribution of the set `C` for a polynomial `P` in the derivatives of the edges and of the
remaining letters. -/
def jetMap (P : EdgeJets m (Fin k) (h+r)) : R →ₗ[ℂ] Response σ R :=
  ∑ p ∈ P.support, P.coeff p • wordMap φ D C B E he hc L a w (shiftWord p) (freeWord p)

variable (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hg : B.Connected) (hk : 0 < k) (b : R)

/-- `evaluate` for one graph with the derivatives `q` and `l`, as a sum over the sets `C`. -/
theorem word_contractions (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    evaluate hc L (edgeWord φ D hd hu a w b B hg hk E he q l) =
      ∑ S ∈ Finset.univ.erase Finset.univ,
        if active S B ∧ Graph.Defect.Intrinsic.tau D B E S h t r s = 0 then
          wordMap φ D S B E he hc L a w q l (insertionOrientation D B E S h t r s • b)
        else 0 := by
  cases m with
  | zero =>
    have hn (S : Finset (Fin (n+1))) : ¬ active S B := fun h =>
      let ⟨i,_⟩ := h.2.1
      Fin.elim0 i
    simp [evaluate,edgeWord,hn]
  | succ m =>
    simp only [evaluate,edgeWord,Series.eval,map_sum,Finsupp.lsum_single,
      LinearMap.smul_apply,LinearMap.id_apply]
    simp only [allCuts,Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [split_operator D S B E _ he hc hg]
    split
    · simp only [map_smul,wordMap,LinearMap.sum_apply,LinearMap.smul_apply,
        TensorProduct.mk_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
    · simp

/-- **The contractions of a graph with a polynomial in the derivatives**: the sum over the sets `C`
with an edge, a connected graph and `τ = 0` of `jetMap`, at the coefficient times the sign of the
insertion. -/
theorem jet_contractions (P : EdgeJets m (Fin k) (h+r)) :
    evaluate hc L (polynomial φ D hd hu a w b B hg hk E he P) =
      ∑ S ∈ Finset.univ.erase Finset.univ,
        if active S B ∧ Graph.Defect.Intrinsic.tau D B E S h t r s = 0 then
          jetMap φ D S B E he hc L a w P (insertionOrientation D B E S h t r s • b)
        else 0 := by
  simp only [polynomial,map_sum,map_smul]
  simp_rw [word_contractions,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split
  · simp only [jetMap,LinearMap.sum_apply,LinearMap.smul_apply,map_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · simp

end HTProof.Pairing.Defect.Intrinsic
end
