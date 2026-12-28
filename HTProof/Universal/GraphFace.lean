module

public import HTProof.Universal.GraphCount
public import HTProof.Universal.GraphInsert
public import HTProof.Analysis.CoeffHomogeneous
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The bound of `∂_z^q ω_Γ` on the faces of the cube of Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

`Graph.face_bound`: let `Γ` be connected and let the heads of every reordering of its edges
satisfy the rank inequality of `Graph.sector_bound`. Then on the face of the cube where the
time of the edge `e₀` is `1` and the other times are at most `1`, the coefficient of the
differentials of the other times, multiplied by these times, is at most a constant times the
square root of each time. The proof reorders the edges by increasing times
(`exists_sort_last`) and uses the behaviour under a permutation of the edges
(`Graph.omegaD_permEdges`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- A permutation which sorts a tuple and puts a given largest entry last. -/
theorem exists_sort_last (t : Fin (m + 1) → ℝ) (e₀ : Fin (m + 1)) (h : ∀ e, t e ≤ t e₀) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), Monotone (t ∘ σ) ∧ σ (Fin.last m) = e₀ := by
  classical
  obtain ⟨t', ht'⟩ : ∃ t' : Fin (m + 1) → ℝ, t' = Function.update t e₀ (t e₀ + 1) := ⟨_, rfl⟩
  have hmono : Monotone (t' ∘ Tuple.sort t') := Tuple.monotone_sort t'
  have hval0 : t' e₀ = t e₀ + 1 := by rw [ht', Function.update_self]
  have hval : ∀ e, e ≠ e₀ → t' e = t e := fun e he => by rw [ht', Function.update_of_ne he]
  have hlast : Tuple.sort t' (Fin.last m) = e₀ := by
    by_contra hne
    have h1 := hmono (Fin.le_last ((Tuple.sort t').symm e₀))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    rw [hval0, hval _ hne] at h1
    linarith [h (Tuple.sort t' (Fin.last m))]
  refine ⟨Tuple.sort t', ?_, hlast⟩
  intro i j hij
  simp only [Function.comp_apply]
  by_cases hj : j = Fin.last m
  · rw [hj, hlast]
    exact h _
  · have hi : i ≠ Fin.last m := fun hi => hj (le_antisymm (Fin.le_last j) (hi ▸ hij))
    have hσi : Tuple.sort t' i ≠ e₀ := fun h' =>
      hi ((Tuple.sort t').injective (h'.trans hlast.symm))
    have hσj : Tuple.sort t' j ≠ e₀ := fun h' =>
      hj ((Tuple.sort t').injective (h'.trans hlast.symm))
    have h2 := hmono hij
    simp only [Function.comp_apply] at h2
    rw [hval _ hσi, hval _ hσj] at h2
    exact h2

/-- A reordering of the edges of a connected graph is connected. -/
theorem Graph.Connected.permEdges {N M : ℕ} {G : Graph N M} (hG : G.Connected)
    (σ : Equiv.Perm (Fin M)) : (G.permEdges σ).Connected := by
  intro v w
  refine Relation.ReflTransGen.mono ?_ v w (hG v w)
  rintro a b ⟨e, he⟩
  refine ⟨σ.symm e, ?_⟩
  simpa [Graph.permEdges] using he

/-- **The bound on every face of the cube.** -/
theorem Graph.face_bound (G : Graph (n + 1) (m + 1)) (hG : G.Connected)
    (hrank : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ N : ℕ, 1 ≤ N → N ≤ m →
      (H + T) * N + 1
        ≤ (H + T) * ((G.permEdges σ).tree.filter fun j => j.val < N).card + N)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e₀ : Fin (m + 1)) (t : Fin (m + 1) → ℝ), (∀ e, 0 < t e) →
      (∀ e, t e ≤ t e₀) → t e₀ = 1 → ∀ e₁ : Fin (m + 1),
      ‖Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t)‖
          * ∏ e ∈ Finset.univ.erase e₀, t e
        ≤ C * Real.sqrt (t e₁) := by
  classical
  choose Cs hCs0 hCs using fun σ : Equiv.Perm (Fin (m + 1)) =>
    (G.permEdges σ).sector_bound (T := T) (hG.permEdges σ) (hrank σ) lam (z ∘ σ)
      (Prod.map σ.symm id ∘ q)
  choose c hc using fun σ : Equiv.Perm (Fin (m + 1)) =>
    Grassmann.exists_coeff_map_perm σ (Finset.univ.erase (Fin.last m))
  refine ⟨∑ σ, ‖c σ‖ * Cs σ,
    Finset.sum_nonneg fun σ _ => mul_nonneg (norm_nonneg _) (hCs0 σ), ?_⟩
  intro e₀ t ht hmax hone e₁
  obtain ⟨σ, hmono, hlast⟩ := exists_sort_last t e₀ hmax
  have hKmap : (Finset.univ.erase (Fin.last m)).map σ.toEmbedding = Finset.univ.erase e₀ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact fun h => hi (σ.injective (h.trans hlast.symm))
    · intro hj
      refine ⟨σ.symm j, fun h => hj ?_, σ.apply_symm_apply j⟩
      rw [← hlast, ← h, σ.apply_symm_apply]
  have hperm := G.omegaD_permEdges T hG σ lam z (Prod.map σ.symm id ∘ q) (t := t ∘ σ)
    (fun e => ht _)
  have hfun : (fun e => (t ∘ σ) (σ.symm e)) = t := funext fun e => by simp
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  rw [hfun, hq] at hperm
  have hs : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)‖ = 1 := by
    rw [norm_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hnorm1 : ‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
        ((G.permEdges σ).omegaD T lam (z ∘ σ) (Prod.map σ.symm id ∘ q) (t ∘ σ))‖
      = ‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
        (Grassmann.relabel (⇑σ) (G.omegaD T lam z q t))‖ := by
    rw [hperm, map_smul, norm_smul, hs, one_mul]
  have hnorm2 : ‖Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t)‖
      = ‖c σ‖ * ‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
        ((G.permEdges σ).omegaD T lam (z ∘ σ) (Prod.map σ.symm id ∘ q) (t ∘ σ))‖ := by
    rw [hnorm1, ← hKmap, hc σ, norm_mul]
  have hprod : ∏ e ∈ Finset.univ.erase e₀, t e
      = ∏ e ∈ Finset.univ.erase (Fin.last m), (t ∘ σ) e := by
    rw [← hKmap, Finset.prod_map]
    rfl
  have hsect := hCs σ (t ∘ σ) (fun e => ht _) hmono (by
    simp only [Function.comp_apply, hlast, hone])
  have hsqrt : Real.sqrt ((t ∘ σ) 0) ≤ Real.sqrt (t e₁) := by
    refine Real.sqrt_le_sqrt ?_
    have h := hmono (Fin.zero_le (σ.symm e₁))
    simpa using h
  have hterm : ‖c σ‖ * Cs σ ≤ ∑ σ', ‖c σ'‖ * Cs σ' :=
    Finset.single_le_sum (f := fun σ' => ‖c σ'‖ * Cs σ')
      (fun σ' _ => mul_nonneg (norm_nonneg _) (hCs0 σ')) (Finset.mem_univ σ)
  calc ‖Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t)‖
        * ∏ e ∈ Finset.univ.erase e₀, t e
      = ‖c σ‖ * (‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
          ((G.permEdges σ).omegaD T lam (z ∘ σ) (Prod.map σ.symm id ∘ q) (t ∘ σ))‖
        * ∏ e ∈ Finset.univ.erase (Fin.last m), (t ∘ σ) e) := by
        rw [hnorm2, hprod, mul_assoc]
    _ ≤ ‖c σ‖ * (Cs σ * Real.sqrt (t e₁)) :=
        mul_le_mul_of_nonneg_left
          (hsect.trans (mul_le_mul_of_nonneg_left hsqrt (hCs0 σ))) (norm_nonneg _)
    _ = (‖c σ‖ * Cs σ) * Real.sqrt (t e₁) := by ring
    _ ≤ (∑ σ', ‖c σ'‖ * Cs σ') * Real.sqrt (t e₁) :=
        mul_le_mul_of_nonneg_right hterm (Real.sqrt_nonneg _)

end HTProof
