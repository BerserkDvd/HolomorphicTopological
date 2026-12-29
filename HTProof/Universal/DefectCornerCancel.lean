module

public import HTProof.Universal.DefectCornerIntegral
public import HTProof.Universal.DefectCornerSum

/-!
# The sum over all upper faces

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). For every edge `i` of a graph take
the face `{t_i = L}` (`markTime`) and its boundary term, `Corner.boundary`. This contains integrals
over the faces of codimension two where also `t_j = L` for another edge `j` (`doubleUpper`). They
cancel in the sum over `i`, because the flux with `dt_i dt_j` is antisymmetric in the two edges
(`double_swap`, `double_zero`). There remains the integral for the differential `𝐝 a` of the test
form over the upper faces of the graph, `surface`, multiplied by `-L` (`boundary_sum`). The factor
`L` comes from the time which is not used (`DefectCornerIntegral.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Diagram h t r s) {L : ℝ} (hL : 0 < L)

/-- The graph `d` together with the face `{t_i = L}`. -/
def markTime (hL : 0 < L) (i : Fin (d.m+1)) : Corner h t r s := ⟨d,i,L,hL⟩

/-- The integral of the flux over the part of the cube where the times of `i` and `j` are `L`. The
time of `i` is kept as a variable which is not used. -/
def doubleUpper (hL : 0 < L) (i j : Fin (d.m+1)) :=
  ∫ u in Set.Icc (fun _ : Fin d.m => (0 : ℝ)) (fun _ => L), (d.markTime hL i).faces j L u

/-- **The integral `doubleUpper` changes its sign** when `i` and `j` are exchanged. -/
theorem double_swap (i j : Fin (d.m+1)) :
    d.doubleUpper hL i j = -d.doubleUpper hL j i := by
  obtain ⟨τ,hτ⟩ := exists_face_perm (Equiv.swap j i) j
  rw [Equiv.swap_apply_left] at hτ
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin d.m => ℝ) τ
  have hφ (u : Fin d.m → ℝ) (k : Fin d.m) : φ u (τ k) = u k :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin d.m => ℝ) τ u k
  have he (u : Fin d.m → ℝ) :
      update (j.insertNth (α := fun _ => ℝ) L u) i L =
        update (i.insertNth (α := fun _ => ℝ) L (φ u)) j L := by
    funext v
    by_cases hv : v = j
    · subst v
      by_cases h : j = i
      · subst i
        simp
      rw [update_of_ne h, Fin.insertNth_apply_same, update_self]
    by_cases hw : v = i
    · subst v
      rw [update_self, update_of_ne hv, Fin.insertNth_apply_same]
    rw [update_of_ne hw, update_of_ne hv]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hv
    have h := hτ k
    rw [Equiv.swap_apply_of_ne_of_ne hv hw] at h
    rw [Fin.insertNth_apply_succAbove, h, Fin.insertNth_apply_succAbove, hφ]
  let B := Set.Icc (fun _ : Fin d.m => (0 : ℝ)) (fun _ => L)
  have hpre : φ ⁻¹' B = B := by
    ext u
    constructor
    · intro hu
      exact ⟨fun k => (hφ u k) ▸ hu.1 (τ k), fun k => (hφ u k) ▸ hu.2 (τ k)⟩
    · intro hu
      have hx (v) : 0 ≤ φ u v ∧ φ u v ≤ L := by
        obtain ⟨k,rfl⟩ := τ.surjective v
        rw [hφ]
        exact ⟨hu.1 k,hu.2 k⟩
      exact ⟨fun k => (hx k).1, fun k => (hx k).2⟩
  have hmp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin d.m => ℝ) τ
  have hint := hmp.setIntegral_preimage_emb φ.measurableEmbedding
    ((d.markTime hL j).faces i L) B
  rw [hpre] at hint
  unfold doubleUpper
  rw [← hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  simp only [Corner.faces,Corner.frozen,Corner.vector,Corner.freeze,markTime,comp_apply,he]
  rw [Second.flow_swap,mul_neg]

/-- The sum of the integrals `doubleUpper` over all pairs of edges is zero. -/
theorem double_zero : ∑ i, ∑ j, d.doubleUpper hL i j = 0 := by
  have h : (∑ i, ∑ j, d.doubleUpper hL i j) = -∑ i, ∑ j, d.doubleUpper hL i j := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => d.double_swap hL i j
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, ∑ j, d.doubleUpper hL i j) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

/-- **The sum of the boundary terms over all upper faces** is `-L` times the sum `surface` of the
integrals over the upper faces for the differential of the test form. -/
theorem boundary_sum :
    (∑ i, (d.markTime hL i).boundary) =
      -((L : ℂ) * surface d.D d.G d.q (Form.d (posFrame _ _ _) d.a) L) := by
  have hb (i : Fin (d.m+1)) :
      (d.markTime hL i).boundary = (∑ j, d.doubleUpper hL i j) -
        ∫ u in cube (d.m+1) L, (d.markTime hL i).divergence u := by
    unfold Corner.boundary
    change defect _ _ _ (fun _ => L) = _
    simp only [defect,side,Pi.zero_apply,hL,↓reduceIte,lt_self_iff_false,sub_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_region_eq _ _ _
  simp only [hb,Finset.sum_sub_distrib,d.double_zero hL,zero_sub]
  rw [surface,ite_eq_left hL,← sum_freeze _ hL]
  rfl

end HTProof.Graph.Defect.Diagram
end
