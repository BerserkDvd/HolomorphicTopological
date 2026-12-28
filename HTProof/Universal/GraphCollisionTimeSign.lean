module

public import HTProof.Universal.GraphCollisionShuffle

/-!
# The time coefficient of a split marked product

Layer U, statement U8(d). Compute the Grassmann coefficient on arbitrary
time forms. The marked time is already included on both sides, so the
time permutation is the full shuffle and does not depend on the mark.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Grassmann

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)

private theorem top_monomial (N : ℕ) :
    monomial (Finset.univ : Finset (Fin N)) = ((List.finRange N).map θ).prod := by
  have h : (Finset.univ : Finset (Fin N)).card = N := by simp
  have e : (id : Fin N → Fin N) = (Finset.univ : Finset (Fin N)).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun _ => Finset.mem_univ _) strictMono_id
  rw [monomial_eq_prod_θ _ h, ← e, List.ofFn_eq_map]
  rfl

include hE in
theorem top_time_monomial (hi : StrictMono S.ein) (ho : StrictMono S.eout) :
    monomial (Finset.univ : Finset (Fin (m + 1))) =
      (-1 : ℂ) ^ crossings E Eᶜ •
      (Grassmann.ext S.ein (monomial Finset.univ) *
        Grassmann.ext S.eout (monomial Finset.univ)) := by
  let p := fun i => (S.edge i).isLeft = true
  have hn : invCount p (List.finRange (m + 1)) = crossings E Eᶜ := by
    have h₁ : (List.finRange (m + 1)).toFinset.filter p = E := by
      ext i
      simp [p, S.isLeft_iff hE]
    have h₂ : (List.finRange (m + 1)).toFinset.filter (fun i => ¬p i) = Eᶜ := by
      ext i
      simp [p, S.isLeft_iff hE]
    rw [invCount_ordered p _ (List.sortedLT_finRange _).pairwise, h₁, h₂]
    rfl
  have h := prod_map_ι_shuffle p (fun i => Pi.single i (1 : ℂ)) (List.finRange (m + 1))
  rw [hn] at h
  unfold p at h
  rw [S.filter_finRange_inner hi, S.filter_finRange_outer ho] at h
  rw [top_monomial, top_monomial, top_monomial, map_list_prod, map_list_prod]
  simp only [List.map_map, Function.comp_def, ext_θ S.ein_injective, ext_θ S.eout_injective]
  simp only [List.map_map, Function.comp_def] at h
  exact h

include hE in
theorem coeff_time_product (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (x : Grassmann (Fin (a + 1))) (y : Grassmann (Fin b)) :
    coeff Finset.univ (Grassmann.ext S.ein x * Grassmann.ext S.eout y) =
      (-1 : ℂ) ^ crossings E Eᶜ * (coeff Finset.univ x * coeff Finset.univ y) := by
  have h := apply_ext_mul_ext S.ein_injective S.eout_injective S.ein_ne_eout
    (coeff Finset.univ) Finset.univ (fun κ _ => coeff_scale κ _)
    (coeff Finset.univ) Finset.univ (fun κ _ => coeff_scale κ _) (fun j => by simp)
    (coeff Finset.univ) Finset.univ (fun κ _ => coeff_scale κ _) (fun j => by simp)
    x (monomial Finset.univ) y (monomial Finset.univ)
  have he : Grassmann.ext S.ein (monomial Finset.univ) *
        Grassmann.ext S.eout (monomial Finset.univ) =
      (-1 : ℂ) ^ crossings E Eᶜ • monomial Finset.univ := by
    rw [S.top_time_monomial hE hi ho, smul_smul, ← mul_pow]
    simp
  rw [he, map_smul] at h
  simpa [coeff] using h

include hE in
theorem coeff_marked_product (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (e : Fin (a + 1)) (x : Grassmann (Fin (a + 1))) (y : Grassmann (Fin b)) :
    coeff Finset.univ (θ (S.ein e) * (Grassmann.ext S.ein x * Grassmann.ext S.eout y)) =
      (-1 : ℂ) ^ crossings E Eᶜ * (coeff Finset.univ (θ e * x) * coeff Finset.univ y) := by
  rw [← ext_θ S.ein_injective, ← mul_assoc, ← map_mul, S.coeff_time_product hE hi ho]

end HTProof.Graph.Split
