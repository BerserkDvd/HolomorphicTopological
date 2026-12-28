module

public import HTProof.Universal.GraphCurrentIter
public import HTProof.Analysis.UniformTests

/-!
# Uniform estimates for Gaussian moments

U8(a,b). The constants are uniform in a family of tests
and depend on the length of the insertion word, not on its labels.
-/

@[expose] public section
namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ} {ι : Type} {g : (Fin n → Space H T) → ℝ}
  {f : ι → (Fin n → Space H T) → ℂ}

theorem UniformTests.wirt (hf : UniformTests g f) (v : Fin n) (a : Fin H) :
    UniformTests g (fun i => HTProof.wirt v a (f i)) := by
  have hu := ((hf.deriv (Pi.single v (Pi.single a 1,0))).add
    ((hf.deriv (Pi.single v (Pi.single a (-I),0))).const_mul I)).const_mul (1/2)
  convert hu using 1
  funext i x
  unfold HTProof.wirt
  ring

theorem Graph.uniform_wirtBound (hg : ∀ x, 0 ≤ g x) (hc : Continuous g)
    (hf : UniformTests g f) (k : ℕ) (dirs : Fin k → Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph (n+1) m) (t : Fin m → ℝ), (∀ e, 0 < t e) →
      G.GaussEnv t g → ∀ R : Finset (Fin m × Fin T), ∀ i,
        G.wirtBound t R k dirs (f i) ≤ C * ∫ x : Fin n → Space H T,
          g x * (‖G.sProd R (x,t)‖ * ‖G.anchoredWeight 0 0 (x,t)‖) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,hC,h⟩ := hf.norm
    refine ⟨C,hC,fun G t ht he R i => ?_⟩
    rw [wirtBound,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((he.integrable_mul hg hc ht R).const_mul C)
      (.of_forall fun x => ?_)
    simp only [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h i x) (norm_nonneg _)) (norm_nonneg _)
  | succ k ih =>
    choose C h0 h using fun v : Fin n => ih (hf.wirt v (dirs 0)) (Fin.tail dirs)
    refine ⟨4 * ∑ v, C v,mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => h0 i),
      fun G t ht he R i => ?_⟩
    rw [wirtBound,mul_assoc,Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => h v G t ht he R i)
      (by norm_num)

theorem Graph.uniform_ysProd (hg : ∀ x, 0 ≤ g x) (hc : Continuous g)
    (hf : UniformTests g f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph (n+1) m) (t : Fin m → ℝ), (∀ e, 0 < t e) →
      G.GaussEnv t g → ∀ {κ : Type} (S : Finset κ) (fy : κ → Fin m × Fin H)
        (R : Finset (Fin m × Fin T)), S.card = k → ∀ i,
        ‖∫ x : Fin n → Space H T,
            f i x * (G.ysProd S fy R (x,t) * G.anchoredWeight 0 0 (x,t))‖
          ≤ C * ∫ x : Fin n → Space H T,
            g x * (‖G.sProd R (x,t)‖ * ‖G.anchoredWeight 0 0 (x,t)‖) := by
  choose C h0 h using fun dirs => Graph.uniform_wirtBound (m := m) hg hc hf k dirs
  refine ⟨∑ d, C d,Finset.sum_nonneg fun d _ => h0 d,fun G t ht he κ S fy R hk i => ?_⟩
  subst k
  let q := fun j : Fin S.card => fy (S.equivFin.symm j)
  simp_rw [G.ysProd_eq_univ S fy R]
  refine (G.norm_integral_ysProd_le ht hg he R _ q _ (hf.each i)).trans
    ((h (fun j => (q j).2) G t ht he R i).trans (mul_le_mul_of_nonneg_right ?_ ?_))
  · exact Finset.single_le_sum (f := C) (fun d _ => h0 d) (Finset.mem_univ _)
  · exact integral_nonneg fun x => mul_nonneg (hg x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end HTProof
