module

public import HTProof.Universal.GraphCollisionBlocks
public import HTProof.Universal.GraphCollisionTimeSign

/-!
# Berezin coefficients of marked products

Layer U, statement U8(d). The two normalized fibre integrals multiply
with the time shuffle and the interchange of inner times and quotient
positions. The position functional includes the moving root.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex GraphDir Grassmann

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)

include hE in
theorem coeff_erased_time_product (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (e : Fin (a + 1)) (x : Grassmann (Fin (a + 1))) (y : Grassmann (Fin b)) :
    coeff (Finset.univ.erase (S.ein e)) (Grassmann.ext S.ein x * Grassmann.ext S.eout y) =
      (-1 : ℂ) ^ S.timeInv e * (coeff (Finset.univ.erase e) x * coeff Finset.univ y) := by
  have h := S.coeff_marked_product hE hi ho e x y
  rw [coeff_univ_θ_mul_eq, coeff_univ_θ_mul_eq] at h
  apply mul_left_cancel₀ (show (-1 : ℂ) ^ (S.ein e).val ≠ 0 by simp)
  rw [h, ← mul_assoc ((-1 : ℂ) ^ (S.ein e).val), ← pow_add, Nat.add_comm (S.ein e).val, S.timeInv_mark hE hi e, pow_add]
  ring

include hE in
theorem eval_ordered_refElt (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (h : S.InBlockOrder) (e : Fin (a + 1)) :
    S.markedFunctional e
      (Grassmann.ext S.relDir (refElt s H T (Finset.univ.erase e)) *
        Grassmann.ext S.quotDir (refElt (r + 1) H T Finset.univ)) =
      (-1 : ℂ) ^ (a * ((H + T) * (r + 1))) * (-1) ^ S.timeInv e *
        ((Real.pi ^ (-((H * (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
  let t := (time : Fin (m + 1) → GraphDir (n + 1) (m + 1) H T)
  have hber (z : Grassmann (Fin (m + 1))) :
      berezin posList ((posList.map θ).prod * Grassmann.ext t z) = Grassmann.ext t z := by
    refine berezin_prod_θ_mul _ posList_nodup _ fun i hi => ?_
    exact contract_ext_of_notMem _ (fun e he => time_notMem_posList e (he ▸ hi)) _
  rw [S.ordered_refElt h, Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, map_smul, smul_eq_mul,
    markedFunctional, LinearMap.comp_apply, fibreMap_apply, hber, timePart_ext_time,
    map_smul, smul_eq_mul, S.coeff_erased_time_product hE hi ho e]
  simp [coeff]
  ring

include hE in
theorem marked_product (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (h : S.InBlockOrder) (e : Fin (a + 1)) (x : Grassmann (GraphDir s (a + 1) H T))
    (y : Grassmann (GraphDir (r + 1) b H T)) :
    S.markedFunctional e (Grassmann.ext S.relDir x * Grassmann.ext S.quotDir y) =
      (-1 : ℂ) ^ (a * ((H + T) * (r + 1))) * (-1) ^ S.timeInv e *
        ((coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) x *
          (coeff Finset.univ ∘ₗ fibreMap (r + 1) b H T) y) := by
  have key := apply_ext_mul_ext S.relDir_injective S.quotDir_injective S.relDir_ne_quotDir
    (S.markedFunctional e) (fibreSet (Finset.univ.erase (S.ein e)))
    (fun κ _ η => coeff_fibreMap_scale _ κ η)
    (coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) (fibreSet (Finset.univ.erase e))
    (fun κ _ η => coeff_fibreMap_scale _ κ η) (S.mem_relDir e)
    (coeff Finset.univ ∘ₗ fibreMap (r + 1) b H T) (fibreSet Finset.univ)
    (fun κ _ η => coeff_fibreMap_scale _ κ η) (S.mem_quotDir e)
    x (refElt s H T (Finset.univ.erase e)) y (refElt (r + 1) H T Finset.univ)
  have hπ : ((Real.pi ^ (-((H * s : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((Real.pi ^ (-((H * (r + 1) : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((Real.pi ^ (-((H * (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, ← S.card_vert]
    congr 2
    push_cast
    ring
  have hπ0 : ((Real.pi ^ (-((H * (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [coeff_fibreMap_refElt, coeff_fibreMap_refElt, hπ, S.eval_ordered_refElt hE hi ho h e] at key
  apply mul_right_cancel₀ hπ0
  rw [key]
  ring

end HTProof.Graph.Split
