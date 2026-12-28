module

public import HTProof.Universal.IntrinsicList

/-!
# Logarithmic differential on the confined locus

Section 7, U1. Each omitted normal one-form has zero coefficient
in the logarithmic differential there, even before projection.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
  (hp : ∀ e, 0 < p.2 e)

include he ho in
theorem normal_zero {e : Fin m} (hi : e ∈ E) :
    (∀ a : Fin r, (G.edgeMap e p).1.1 (Fin.natAdd h a) = 0) ∧
    (∀ b : Fin s, (G.edgeMap e p).1.2 (Fin.natAdd t b) = 0) := by
  obtain ⟨ha,hb⟩ := (G.mem_edgeSet D e).mp (he hi)
  simp [edgeMap_apply,(ho _ ha).1,(ho _ hb).1,(ho _ ha).2,(ho _ hb).2]

include he ho hp in
theorem log_edge (e : Fin m) :
    Form.LogDiffIn (graphFrame n m (h+r) (t+s)) (spanAt G E p)
      (fun q => weightAt 0 (G.edgeMap e q)) p := by
  let F := graphFrame n m (h+r) (t+s)
  let φ : X n m h t r s →L[ℝ] SpaceTime (h+r) (t+s) := G.edgeMap e
  have ht : 0 < (φ p).2 := hp e
  have hW := (hasFDerivAt_weightAt 0 ht).comp p φ.hasFDerivAt
  have hy (a : Fin (h+r)) :
      (φ p).1.1 a • F.sym ((yD a (φ p)).comp φ) ∈ spanAt G E p := by
    by_cases ha : e ∈ E → a.val < h
    · rw [← Form.d_ofFun_eq_sym F ((hasFDerivAt_yCoord a ht.ne').comp p φ.hasFDerivAt)]
      exact Submodule.smul_mem _ _ (has_y G E e a ha)
    push Not at ha
    let i : Fin r := ⟨a.val-h,by omega⟩
    have hz : (φ p).1.1 a = 0 := by
      rw [show a = Fin.natAdd h i by ext; simp [i]; omega]
      exact (normal_zero D G E he ho ha.1).1 _
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hs (b : Fin (t+s)) :
      sCoord b (φ p) • F.sym ((sD b (φ p)).comp φ) ∈ spanAt G E p := by
    by_cases hb : e ∈ E → b.val < t
    · rw [← Form.d_ofFun_eq_sym F ((hasFDerivAt_sCoord b ht).comp p φ.hasFDerivAt)]
      exact Submodule.smul_mem _ _ (has_s G E e b hb)
    push Not at hb
    let i : Fin s := ⟨b.val-t,by omega⟩
    have hz : (φ p).1.2 b = 0 := by
      rw [show b = Fin.natAdd t i by ext; simp [i]; omega]
      exact (normal_zero D G E he ho hb.1).2 _
    simp [sCoord,hz]
  have hol (a : Fin (h+r)) : F.sym ((cx a).comp φ) = 0 := G.edgeMap_hol e a
  refine ⟨hW.differentiableAt,F.sym ((weightAtD 0 (φ p)).comp φ),?_,?_⟩
  · rw [weightAtD,ContinuousLinearMap.sub_comp,ContinuousLinearMap.neg_comp,F.sym_sub,
      F.sym_neg,sym_comp_sum,sym_comp_sum]
    simp only [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,F.sym_add,
      F.sym_smul,hol,smul_zero,add_zero,Pi.zero_apply]
    exact Submodule.sub_mem _
      (Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ => Submodule.add_mem _ (hs b) (hs b)))
      (Submodule.sum_mem _ fun a _ => hy a)
  · change Form.d F (Form.ofFun (weightAt 0 ∘ φ)) p = _
    rw [Form.d_ofFun_eq_sym F hW,ContinuousLinearMap.smul_comp,F.sym_smul]

end HTProof.Graph.Defect.Intrinsic
end
