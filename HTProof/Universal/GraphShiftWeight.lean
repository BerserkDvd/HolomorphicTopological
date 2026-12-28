module

public import HTProof.Universal.GraphPlaneOperator
public import HTProof.Universal.GraphShift

/-!
# The shift identity for the integrated weights

Layer U, statements U4(b) and U6. At positive times the edge currents
solve Kirchhoff's equation with sources λ. The identity for the formal
shift derivatives therefore survives integration on every face.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Grassmann MvPolynomial

variable {n m H T : ℕ}
variable (G : Graph (n + 1) m)

/-- Outgoing minus incoming derivatives at a vertex, including the root. -/
noncomputable def vertexShift (v : Fin (n + 1)) (a : Fin H) :
    MvPolynomial (Fin m × Fin H) ℂ :=
  ∑ e, ((if G.src e = v then X (e,a) else 0) - (if G.tgt e = v then X (e,a) else 0))

theorem eval_vertexShift_castSucc (hg : G.Connected) (lam : Fin n → Fin H → ℂ)
    (v : Fin n) (a : Fin H) {t : Fin m → ℝ} (ht : ∀ i, 0 < t i)
    {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B) :
    eval (fun j => -edgeCurrent B lam j.1 j.2) (G.vertexShift v.castSucc a) = -lam v a := by
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective (G.kirchhoff_injective hg ht)
    (fun i => lam i a)
  have hJ (e : Fin m) : G.current t p e = edgeCurrent B lam e a := by
    rw [hB p e, hp]
    rfl
  rw [← show G.kirchhoff t p v = lam v a from congrFun hp v, kirchhoff_eq_sum_current,
    ← Finset.sum_neg_distrib, vertexShift, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hJ, incidence, map_sub, apply_ite (eval _), apply_ite (eval _), eval_X, map_zero]
  split_ifs <;> simp

theorem eval_vertexShift (hg : G.Connected) (lam : Fin n → Fin H → ℂ)
    (v : Fin (n + 1)) (a : Fin H) {t : Fin m → ℝ} (ht : ∀ i, 0 < t i)
    {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B) :
    eval (fun j => -edgeCurrent B lam j.1 j.2) (G.vertexShift v a) = -extLam lam v a := by
  refine Fin.lastCases ?_ (fun i => ?_) v
  · have hz : ∑ i, G.vertexShift i a = 0 := by
      unfold vertexShift
      rw [Finset.sum_comm]
      simp [Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc] at hz
    rw [eq_neg_of_add_eq_zero_right hz, map_neg, map_sum, extLam_last]
    simp only [Pi.neg_apply, Finset.sum_apply, G.eval_vertexShift_castSucc hg lam _ a ht hB,
      Finset.sum_neg_distrib]
  · rw [extLam_castSucc]
    exact G.eval_vertexShift_castSucc hg lam i a ht hB

theorem coeff_omegaP_vertexShift (hg : G.Connected) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (v : Fin (n + 1)) (a : Fin H)
    (R : MvPolynomial (Fin m × Fin H) ℂ) (K : Finset (Fin m))
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    coeff K (G.omegaP T lam z (G.vertexShift v a * R) t) =
      -extLam lam v a * coeff K (G.omegaP T lam z R t) := by
  obtain ⟨B,hB⟩ := G.exists_response hg ht
  have he := fun P => G.coeff_omegaP_response hg T K lam z ht hB P (k := 0) Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at he
  rw [he, he R, map_mul, G.eval_vertexShift hg lam v a ht hB, mul_assoc]

/-- U4(b) for any polynomial in formal derivatives of the weight I. -/
theorem Iz_vertexShift (F : Graph (n + 1) (m + 1)) (hg : F.Connected) (hl : F.Laman H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ) (v : Fin (n + 1)) (a : Fin H)
    (R : MvPolynomial (Fin (m + 1) × Fin H) ℂ) :
    F.Iz hg hl lam z (F.vertexShift v a * R) = -extLam lam v a * F.Iz hg hl lam z R := by
  change F.IP T lam z _ = -extLam lam v a * F.IP T lam z R
  rw [IP, IP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_timeCube fun t ht => ?_
  simp only [faceDensityP, coeff_univ_θ_mul_eq]
  rw [F.coeff_omegaP_vertexShift hg T lam z v a R _ (faceTimes_pos e ht)]
  ring

end HTProof.Graph
