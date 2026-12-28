module

public import HTProof.Universal.DefectCornerMove
public import HTProof.Universal.DefectCornerFreeze

/-!
# Uniform estimates with an upper mark

Section 7, U7. The unused coordinate in a face integral supplies a factor
of the ratio of its time to the fixed upper time.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

theorem freeze_le {u : Times (d.m+1)} (ht : ∀ i, u i ≤ d.L) (i) : d.freeze u i ≤ d.L := by
  by_cases hi : i = d.ω
  · simp [freeze,hi]
  · simpa [freeze,hi] using ht i

theorem le_freeze {u : Times (d.m+1)} (ht : ∀ i, u i ≤ d.L) (i) : u i ≤ d.freeze u i := by
  by_cases hi : i = d.ω
  · simpa [freeze,hi] using ht d.ω
  · simp [freeze,hi]

theorem freeze_prod {u : Times (d.m+1)} (he : e ≠ d.ω) :
    (∏ j ∈ Finset.univ.erase e, u j) * d.L =
    (∏ j ∈ Finset.univ.erase e, d.freeze u j) * u d.ω := by
  let K := Finset.univ.erase e
  have hm : d.ω ∈ K := Finset.mem_erase.mpr ⟨he.symm,Finset.mem_univ _⟩
  have heq : (∏ j ∈ K, u j) * d.L = (∏ j ∈ K, d.freeze u j) * u d.ω := by
    rw [← Finset.mul_prod_erase _ u hm,← Finset.mul_prod_erase _ (d.freeze u) hm,
      Finset.prod_congr (rfl : K.erase d.ω = K.erase d.ω)
        (fun j hj => show d.freeze u j = u j from update_of_ne (Finset.mem_erase.mp hj).1 _ _),
      show d.freeze u d.ω = d.L from update_self _ _ _]
    ring
  exact heq

theorem shrink_bound {u : Times (d.m+1)} (hp : ∀ i, 0 < u i) (ht : ∀ i, u i ≤ d.L)
    {A C : ℝ} (hC : 0 ≤ C) (he : e ≠ d.ω) (i : Fin (d.m+1))
    (hb : A * (∏ j ∈ Finset.univ.erase e, d.freeze u j) ≤ C * Real.sqrt (d.freeze u i)) :
    A * (∏ j ∈ Finset.univ.erase e, u j) ≤ C * Real.sqrt (u i) := by
  have heq := d.freeze_prod (u := u) he
  have hsq : Real.sqrt (d.freeze u i) * u d.ω ≤ Real.sqrt (u i) * d.L := by
    by_cases hi : i = d.ω
    · subst i
      rw [freeze,update_self]
      have h := Real.sqrt_le_sqrt (ht d.ω)
      have g := mul_le_mul_of_nonneg_left h (mul_nonneg (Real.sqrt_nonneg d.L)
        (Real.sqrt_nonneg (u d.ω)))
      nlinarith [Real.sq_sqrt (hp d.ω).le,Real.sq_sqrt d.pos.le,
        congrArg (· * Real.sqrt d.L) (Real.sq_sqrt (hp d.ω).le),
        congrArg (· * Real.sqrt (u d.ω)) (Real.sq_sqrt d.pos.le)]
    rw [freeze,update_of_ne hi]
    exact mul_le_mul_of_nonneg_left (ht _) (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ d.pos
  rw [mul_assoc,heq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (hp _).le).trans (by
    rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hC)

theorem faces_continuous (e : Fin (d.m+1)) (a : ℝ) (ha : 0 < a) (_ : a ≤ d.L) :
    ContinuousOn (d.faces e a) (BoxTrace.cube _ d.L) := by
  have hi : Continuous (Fin.insertNth (α := fun _ => ℝ) e a) :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  exact fun u hu => ((d.frozen_diff
    (insertNth_pos e ha fun i => (hu i (Set.mem_univ _)).1) e).continuousAt.comp
      hi.continuousAt).continuousWithinAt

include hc

theorem marked_bound : MarkedBound d.faces d.L := by
  intro e
  obtain ⟨C,hC,hb⟩ := d.interior_bound hc d.pos e
  refine ⟨C,hC,fun a ha hle u hu i => ?_⟩
  by_cases he : e = d.ω
  · subst e
    simp only [faces,frozen,Function.comp_apply,d.vector_self,norm_zero,zero_mul]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  let v := Fin.insertNth (α := fun _ => ℝ) e a u
  have ht : ∀ j, v j ≤ d.L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [v,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨hle,fun j => (hu j (Set.mem_univ _)).2⟩
  let σ := Tuple.sort (d.freeze v)
  have hp : ∀ j, 0 < v j := insertNth_pos e ha fun i => (hu i (Set.mem_univ _)).1
  have h := hb _ (d.freeze_pos hp) (d.freeze_le ht) σ (Tuple.monotone_sort _) (σ.symm e)
    (fun _ _ h1 h2 => False.elim (by simp at h2; omega)) i
  rw [σ.apply_symm_apply,show d.freeze v e = a from
    (update_of_ne he _ _).trans (Fin.insertNth_apply_same _ _ _),mul_right_comm] at h
  have h' := d.shrink_bound hp ht hC he i h
  rw [mul_right_comm] at h'
  simpa only [v,prod_erase_insertNth] using! h'

end HTProof.Graph.Defect.Corner
end
