module

public import HTProof.Fields.DefectSquareSign

/-!
# Upper-face expansion by proper blocks

Section 7, D1. Expand the adjusted sum over cuts into the two independent Wick
matchings. The coefficient of the contracted graph uses its face sign.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
open Koszul JetWord
variable {n m k l h t r s : ℕ}

variable (hc : 0 < r+s) (L : ℝ)

def traced (d : Diagram h t r s) (L : ℝ) : ℂ :=
  ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin d.n)),
    adjustment (Upper.mk L) (outerMarks d.D B) h t r s *
      contractAt d.D d.G B d.q d.a (Upper.mk L) (cutOperator d.D d.G B d.q t hc)

theorem split_trace {M : Type} [AddCommGroup M] [Module ℂ M]
    {k : ℕ} (A : Graph (n+1) (m+1)) (D : Finset (Fin (n+1))) (hd : D.Nonempty)
    (hg : A.Connected) (b : TestForm (n+1) (h+r) (t+s)) (hb : IsTestData b)
    (u : Fin k → Fin (m+1) × Fin (h+r)) (v : M) :
    let d : Graph.Defect.Diagram h t r s := ⟨n+1,m,k,D,hd,A,hg,b,hb,u⟩
    Graph.Defect.Series.eval (fun d => traced hc d L) (Finsupp.single d v) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        adjustment (Upper.mk L) (outerMarks D B) h t r s • Graph.Defect.Series.eval (atCut B hc (Upper.mk L)) (Finsupp.single d v) else 0 := by
  intro d
  simp only [Graph.Defect.Series.eval,Finsupp.lsum_single,LinearMap.smul_apply,
    LinearMap.id_apply,traced,Finset.sum_smul,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : active B A
  · simp only [hB,d,atCut,dite_true,eq_self,ite_true]
    rw [mul_smul]
  · have hz : Graph.Defect.cutOperator D A B u t hc = 0 :=
      dite_eq_right fun he => hB ⟨hg,cut_edges D B A he.1 he.2.1 he.2.2,he.2.2⟩
    simp [d,hB,hz]

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {k : ℕ} {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (z : Fin k → ι) (v : Fin k → Fin (n+1)) (b : R)
  (A : Graph (n+1) m) (hg : A.Connected) (hk : 0 < k)

open Graph.Defect.Series in
theorem edgeWord_trace (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    eval (fun d => traced hc d L) (edgeWord φ D hd z v b A hg hk q l) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        adjustment (Upper.mk L) (outerMarks D B) h t r s • eval (atCut B hc (Upper.mk L)) (edgeWord φ D hd z v b A hg hk q l) else 0 := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    simp only [edgeWord,map_sum,Finset.smul_sum]
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
    exact split_trace hc L A D hd hg _ (φ.remainder_test z j hk v l) q.get _

open Graph.Defect.Series

theorem polynomial_trace (P : EdgeJets m (Fin k) (h+r)) :
    eval (fun d => traced hc d L) (polynomial φ D hd z v b A hg hk P) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        adjustment (Upper.mk L) (outerMarks D B) h t r s • eval (atCut B hc (Upper.mk L)) (polynomial φ D hd z v b A hg hk P) else 0 := by
  rw [← Finset.sum_filter]
  simp only [polynomial,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edgeWord_trace,← Finset.sum_filter,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (X : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (r₀ : Fin (n+1) → R)

theorem term_trace (p : Matching (JetWord.owner X)) :
    eval (fun d => traced hc d L) (term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B (graph p) ∧ 0 < (unused p).card then
        adjustment (Upper.mk L) (outerMarks D B) h t r s • eval (atCut B hc (Upper.mk L)) (term D hd G ψ ℏ X u r₀ p) else 0 := by
  unfold term
  split
  · rename_i hp
    simp only [map_smul,hp.2,and_true]
    rw [polynomial_trace,← Finset.sum_filter,Finset.smul_sum,← Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · simp

theorem matching_trace :
    eval (fun d => traced hc d L) (∑ p, term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, adjustment (Upper.mk L) (outerMarks D B) h t r s •
        nestedCut hc (Upper.mk L) D hd G ψ ℏ X u r₀ B := by
  rw [map_sum]
  simp_rw [term_trace]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [joined_sum B (fun p => adjustment (Upper.mk L) (outerMarks D B) h t r s •
    eval (atCut B hc (Upper.mk L)) (term D hd G ψ ℏ X u r₀ p))]
  simp only [nestedCut,Finset.smul_sum,smul_ite,smul_zero]


end HTProof.Pairing.Defect.Oriented
end
