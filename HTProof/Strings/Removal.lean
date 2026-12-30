module

public import HTProof.Strings.Algebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Module

/-!
# Removing a word

For section 8 of `SPEC.md`. For a word `w` which is not empty, `remove w` is the
derivation of the algebra of cyclic words which replaces a word by the number of its rotations that
are equal to `w`, with signs. If all these derivations vanish on `x`, then so does the derivation
`euler`, which counts the words that are not empty (`euler_eq_zero`).

The elements which are combinations of products with at most `b` nonempty words are the subspace
`low b`. The derivations `remove w` map it to `low (b-1)`, and `euler` is multiplication by `b` up
to `low (b-1)`. So the only elements of `low b` on which all `remove w` vanish are in `low 0`, the
polynomials in the empty word (`mem_low_of_remove`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (par)
open scoped Classical

variable {I : Type} (odd : I → Bool)

/-! ## The derivations -/

/-- The number of rotations of `u` which are equal to `w`, with the signs of Koszul. -/
def count (w u : List I) : ℂ := around odd (fun a => if a = w then (1 : ℂ) else 0) u

@[simp] theorem count_nil (w : List I) : count odd w [] = 0 := rfl

theorem count_cyclic (w : List I) : IsCyclic odd (count odd w) := around_cyclic odd _

theorem count_deg {w u : List I} (h : count odd w u ≠ 0) : deg odd u = deg odd w := by
  by_contra hd
  refine h ?_
  have h₀ : around odd (fun a => if a = w then (1 : ℂ) else 0) u =
      around odd (fun _ => (0 : ℂ)) u := by
    simp only [around_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_right]
    rintro hw
    refine hd ?_
    rw [← hw, deg_append, add_comm, ← deg_append, List.take_append_drop]
  rw [count, h₀, around_apply]
  simp

theorem count_hom (w u : List I) :
    Hom odd (deg odd u + deg odd w) (algebraMap ℂ (Str odd) (count odd w u)) := by
  by_cases h : count odd w u = 0
  · rw [h, map_zero]; exact .zero
  · refine (Hom.scalar _).congr ?_
    rw [count_deg odd h]
    exact ⟨deg odd w, by ring⟩

theorem count_scalar_cyclic (w : List I) :
    IsCyclic odd fun u => algebraMap ℂ (Str odd) (count odd w u) :=
  (count_cyclic odd w).map (Algebra.linearMap ℂ (Str odd))

/-- The derivation which removes a cyclic word equal to `w`. -/
def remove (w : List I) : Str odd →ₗ[ℂ] Str odd :=
  deriv (deg odd w) (fun u => algebraMap ℂ _ (count odd w u)) (count_hom odd w)
    (count_scalar_cyclic odd w)

@[simp] theorem remove_scalar (w : List I) (z : ℂ) : remove odd w (algebraMap ℂ _ z) = 0 :=
  deriv_scalar _ _ _ _ _

theorem remove_cons (w u : List I) (x : Str odd) : remove odd w (word odd u * x) =
    count odd w u • x + (-1 : ℂ) ^ (deg odd w * deg odd u) • (word odd u * remove odd w x) := by
  rw [remove, deriv_cons, ← Algebra.smul_def]

/-- The derivation which counts the words that are not empty. -/
def euler : Str odd →ₗ[ℂ] Str odd :=
  deriv 0 (fun u => if u = [] then 0 else word odd u)
    (fun u => by
      split
      · exact .zero
      · exact .word u)
    (isCyclic_iff.mpr fun i u => by simpa using isCyclic_iff.mp (word_cyclic odd) i u)

@[simp] theorem euler_scalar (z : ℂ) : euler odd (algebraMap ℂ _ z) = 0 :=
  deriv_scalar _ _ _ _ _

theorem euler_empty (x : Str odd) : euler odd (word odd [] * x) = word odd [] * euler odd x := by
  rw [euler, deriv_cons]
  simp

theorem euler_cons {u : List I} (hu : u ≠ []) (x : Str odd) :
    euler odd (word odd u * x) = word odd u * x + word odd u * euler odd x := by
  rw [euler, deriv_cons]
  simp [hu]

/-! ## The sum over all words -/

variable [Fintype I] {odd}

theorem sum_words {M : Type*} [AddCommMonoid M] (k : ℕ) (a : List I) (F : List I → M) :
    ∑ v : Fin k → I, (if a = List.ofFn v then F (List.ofFn v) else 0) =
      if a.length = k then F a else 0 := by
  split
  · rename_i h
    subst h
    rw [Finset.sum_eq_single a.get]
    · simp
    · intro v _ hv
      refine ite_eq_right fun h => hv (List.ofFn_injective ?_)
      rw [← h, List.ofFn_get]
    · simp
  · rename_i h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun ha => h ?_
    rw [ha, List.length_ofFn]

/-- The rotations of a word are found among all words of its length. -/
theorem sum_count (k : ℕ) (u : List I) :
    ∑ v : Fin k → I, count odd (List.ofFn v) u • word odd (List.ofFn v) =
      if u.length = k then (k : ℂ) • word odd u else 0 := by
  have h (v : Fin k → I) : count odd (List.ofFn v) u • word odd (List.ofFn v) =
      around odd (fun a => if a = List.ofFn v then word odd (List.ofFn v) else 0) u := by
    have h := around_map odd (LinearMap.toSpanSingleton ℂ (Str odd) (word odd (List.ofFn v)))
      (fun a => if a = List.ofFn v then (1 : ℂ) else 0) u
    rw [LinearMap.toSpanSingleton_apply] at h
    rw [count, ← h]
    refine congrArg (around odd · u) (funext fun a => ?_)
    simp [Function.comp_apply]
  simp only [h, ← around_sum, sum_words]
  split
  · rename_i hu
    rw [← hu, ← (word_cyclic odd).around u]
    simp only [around_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_left]
    rw [List.length_append, add_comm, ← List.length_append, List.take_append_drop]
  · rename_i hu
    simp only [around_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right, smul_zero]
    rwa [List.length_append, add_comm, ← List.length_append, List.take_append_drop]

/-- The derivation `euler` in terms of the derivations `remove w`, for the words of length at most
`m`, if `m` is large. -/
theorem euler_eq (x : Str odd) : ∃ N, ∀ m ≥ N, euler odd x = ∑ k ∈ Finset.range m,
    ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ v : Fin (k + 1) → I,
      word odd (List.ofFn v) * remove odd (List.ofFn v) x := by
  induction x using str_induction with
  | scalar z => exact ⟨0, fun m _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun m hm => ?_⟩
    rw [map_add, hN m (le_of_max_le_left hm), hN' m (le_of_max_le_right hm)]
    simp only [map_add, mul_add, Finset.sum_add_distrib, smul_add]
  | cons u x ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N u.length, fun m hm => ?_⟩
    have h (k : ℕ) : ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ v : Fin (k + 1) → I,
        word odd (List.ofFn v) * remove odd (List.ofFn v) (word odd u * x) =
          (if u.length = k + 1 then word odd u * x else 0) +
            word odd u * ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ v : Fin (k + 1) → I,
              word odd (List.ofFn v) * remove odd (List.ofFn v) x := by
      have h₁ (v : Fin (k + 1) → I) :
          word odd (List.ofFn v) * remove odd (List.ofFn v) (word odd u * x) =
            (count odd (List.ofFn v) u • word odd (List.ofFn v)) * x +
              word odd u * (word odd (List.ofFn v) * remove odd (List.ofFn v) x) := by
        rw [remove_cons, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, word_comm,
          smul_mul_assoc, smul_mul_assoc, smul_smul, Pairing.Koszul.negOne_sq, one_smul, mul_assoc]
      simp only [h₁, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_count,
        smul_add, mul_smul_comm]
      congr 1
      split
      · rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.succ_ne_zero),
          one_smul]
      · rw [zero_mul, smul_zero]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← hN m (le_of_max_le_left hm)]
    cases u with
    | nil =>
      rw [euler_empty]
      simp
    | cons i u =>
      rw [euler_cons odd (List.cons_ne_nil i u), Finset.sum_eq_single u.length]
      · simp
      · intro k _ hk
        refine ite_eq_right fun h => hk ?_
        simpa using h.symm
      · intro hu
        exact absurd (Finset.mem_range.mpr (le_of_max_le_right hm)) hu

theorem euler_eq_zero {x : Str odd} (h : ∀ i w, remove odd (i :: w) x = 0) : euler odd x = 0 := by
  obtain ⟨N, hN⟩ := euler_eq x
  rw [hN N le_rfl]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_eq_zero fun v _ => ?_, smul_zero]
  rw [List.ofFn_succ, h, mul_zero]

/-! ## The shift of the empty word -/

omit [Fintype I]

theorem empty_mul (x : Str odd) : word odd [] * x = x * word odd [] := by
  have h : twist odd 0 x = x := by
    induction x using str_induction with
    | scalar z => rw [AlgHom.commutes]
    | add x y hx hy => rw [map_add, hx, hy]
    | cons w x ih => rw [map_mul, twist_word, ih, zero_mul, pow_zero, one_smul]
  rw [mul_word, deg_nil, h]

variable (odd) in
/-- Add the number `c` to the variable of the empty word. -/
def shift (c : ℂ) : Str odd →ₐ[ℂ] Str odd :=
  lift odd (fun u => if u = [] then word odd [] + algebraMap ℂ _ c else word odd u)
    (fun u v => by
      have h (x : Str odd) : (word odd [] + algebraMap ℂ _ c) * x =
          x * (word odd [] + algebraMap ℂ _ c) := by
        rw [add_mul, mul_add, empty_mul, Algebra.commutes]
      by_cases hu : u = []
      · rw [ite_eq_left hu, h, hu, deg_nil, zero_mul, pow_zero, one_smul]
      by_cases hv : v = []
      · rw [ite_eq_left hv, ← h, hv, deg_nil, mul_zero, pow_zero, one_smul]
      rw [ite_eq_right hu, ite_eq_right hv, word_comm])
    (isCyclic_iff.mpr fun i u => by simpa using isCyclic_iff.mp (word_cyclic odd) i u)

@[simp] theorem shift_empty (c : ℂ) :
    shift odd c (word odd []) = word odd [] + algebraMap ℂ _ c := by
  rw [shift, lift_word, ite_eq_left rfl]

theorem shift_word (c : ℂ) {u : List I} (hu : u ≠ []) : shift odd c (word odd u) = word odd u := by
  rw [shift, lift_word, ite_eq_right hu]

theorem shift_neg (c : ℂ) (x : Str odd) : shift odd (-c) (shift odd c x) = x := by
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons u x ih =>
    by_cases hu : u = []
    · rw [hu, map_mul, map_mul, ih, shift_empty, map_add, shift_empty, AlgHom.commutes, map_neg,
        neg_add_cancel_right]
    · rw [map_mul, map_mul, ih, shift_word c hu, shift_word _ hu]

theorem shift_injective (c : ℂ) : Function.Injective (shift odd c) :=
  Function.LeftInverse.injective (shift_neg c)

theorem remove_empty (w : List I) (x : Str odd) :
    remove odd w (word odd [] * x) = word odd [] * remove odd w x := by
  rw [remove_cons, count_nil, zero_smul, zero_add, deg_nil, mul_zero, pow_zero, one_smul]

theorem remove_shift (w : List I) (c : ℂ) (x : Str odd) :
    remove odd w (shift odd c x) = shift odd c (remove odd w x) := by
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes, remove_scalar, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | cons u x ih =>
    by_cases hu : u = []
    · rw [hu, map_mul, shift_empty, add_mul, map_add, remove_empty, ← Algebra.smul_def, map_smul,
        ih, remove_empty, map_mul, shift_empty, add_mul, Algebra.smul_def]
    · rw [map_mul, shift_word c hu, remove_cons, ih, remove_cons, map_add, map_smul, map_smul,
        map_mul, shift_word c hu]

/-! ## The filtration by the number of words -/

variable (odd) in
/-- The combinations of products with at most `b` words which are not empty. -/
def low : ℕ → Submodule ℂ (Str odd)
  | 0 => LinearMap.range (Polynomial.aeval (R := ℂ) (word odd [])).toLinearMap
  | b + 1 => low b ⊔ Submodule.span ℂ {z | ∃ u x, u ≠ [] ∧ x ∈ low b ∧ word odd u * x = z}

theorem low_succ_le {b : ℕ} {S : Submodule ℂ (Str odd)} (h₁ : low odd b ≤ S)
    (h₂ : ∀ u x, u ≠ [] → x ∈ low odd b → word odd u * x ∈ S) : low odd (b + 1) ≤ S :=
  sup_le h₁ (Submodule.span_le.mpr fun _ ⟨u, x, hu, hx, h⟩ => h ▸ h₂ u x hu hx)

theorem low_le (b : ℕ) : low odd b ≤ low odd (b + 1) := le_sup_left

theorem word_mul_low {b : ℕ} {u : List I} (hu : u ≠ []) {x : Str odd} (hx : x ∈ low odd b) :
    word odd u * x ∈ low odd (b + 1) :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨u, x, hu, hx, rfl⟩)

theorem low_mono {b b' : ℕ} (h : b ≤ b') : low odd b ≤ low odd b' :=
  monotone_nat_of_le_succ low_le h

theorem empty_mul_low {b : ℕ} {x : Str odd} (hx : x ∈ low odd b) :
    word odd [] * x ∈ low odd b := by
  suffices h : low odd b ≤ (low odd b).comap (LinearMap.mulLeft ℂ (word odd [])) from h hx
  clear hx
  induction b with
  | zero =>
    rintro _ ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by simp⟩
  | succ b ih =>
    refine low_succ_le (fun x hx => low_le b (ih hx)) fun u x hu hx => ?_
    change word odd [] * (word odd u * x) ∈ low odd (b + 1)
    rw [← mul_assoc, empty_mul (word odd u), mul_assoc]
    exact word_mul_low hu (ih hx)

theorem scalar_mem_low (z : ℂ) (b : ℕ) : algebraMap ℂ (Str odd) z ∈ low odd b :=
  low_mono b.zero_le ⟨Polynomial.C z, by simp⟩

/-- Every element is in one of these subspaces. -/
theorem exists_low (x : Str odd) : ∃ b, x ∈ low odd b := by
  induction x using str_induction with
  | scalar z => exact ⟨0, scalar_mem_low z 0⟩
  | add x y hx hy =>
    obtain ⟨b, hb⟩ := hx
    obtain ⟨b', hb'⟩ := hy
    exact ⟨max b b', add_mem (low_mono (le_max_left _ _) hb) (low_mono (le_max_right _ _) hb')⟩
  | cons u x ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases hu : u = []
    · exact ⟨b, hu ▸ empty_mul_low hb⟩
    · exact ⟨b + 1, word_mul_low hu hb⟩

/-- A linear map which commutes with the empty word and vanishes on `1` vanishes on `low 0`. -/
theorem zero_on_low {T : Str odd →ₗ[ℂ] Str odd} (h₁ : T 1 = 0)
    (h₂ : ∀ x, T (word odd [] * x) = word odd [] * T x) {x : Str odd} (hx : x ∈ low odd 0) :
    T x = 0 := by
  obtain ⟨p, rfl⟩ := hx
  have h (k : ℕ) : T (word odd [] ^ k) = 0 := by
    induction k with
    | zero => rw [pow_zero, h₁]
    | succ k ih => rw [pow_succ', h₂, ih, mul_zero]
  rw [AlgHom.toLinearMap_apply, Polynomial.aeval_eq_sum_range, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, h, smul_zero]

theorem remove_low_zero (w : List I) {x : Str odd} (hx : x ∈ low odd 0) : remove odd w x = 0 :=
  zero_on_low (by simpa using remove_scalar odd w 1) (remove_empty w) hx

theorem remove_low (w : List I) {b : ℕ} {x : Str odd} (hx : x ∈ low odd (b + 1)) :
    remove odd w x ∈ low odd b := by
  suffices h : low odd (b + 1) ≤ (low odd b).comap (remove odd w) from h hx
  clear hx
  induction b with
  | zero =>
    refine low_succ_le (fun x hx => ?_) fun u x _ hx => ?_
    · change remove odd w x ∈ low odd 0
      rw [remove_low_zero w hx]
      exact zero_mem _
    · change remove odd w (word odd u * x) ∈ low odd 0
      rw [remove_cons, remove_low_zero w hx, mul_zero, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ hx
  | succ b ih =>
    refine low_succ_le (fun x hx => low_le b (ih hx)) fun u x hu hx => ?_
    change remove odd w (word odd u * x) ∈ low odd (b + 1)
    rw [remove_cons]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ (word_mul_low hu (ih hx)))

theorem shift_low (c : ℂ) {b : ℕ} {x : Str odd} (hx : x ∈ low odd b) :
    shift odd c x ∈ low odd b := by
  suffices h : low odd b ≤ (low odd b).comap (shift odd c).toLinearMap from h hx
  clear hx
  induction b with
  | zero =>
    rintro _ ⟨p, rfl⟩
    refine ⟨p.comp (Polynomial.X + Polynomial.C c), ?_⟩
    simp only [AlgHom.toLinearMap_apply]
    rw [Polynomial.aeval_comp, ← Polynomial.aeval_algHom_apply, shift_empty]
    simp
  | succ b ih =>
    refine low_succ_le (fun x hx => low_le b (ih hx)) fun u x hu hx => ?_
    change shift odd c (word odd u * x) ∈ low odd (b + 1)
    rw [map_mul, shift_word c hu]
    exact word_mul_low hu (ih hx)

theorem euler_low_zero {x : Str odd} (hx : x ∈ low odd 0) : euler odd x = 0 :=
  zero_on_low (by simpa using euler_scalar odd 1) (euler_empty odd) hx

theorem euler_low {b : ℕ} {x : Str odd} (hx : x ∈ low odd (b + 1)) :
    euler odd x - ((b + 1 : ℕ) : ℂ) • x ∈ low odd b := by
  suffices h : low odd (b + 1) ≤
      (low odd b).comap (euler odd - ((b + 1 : ℕ) : ℂ) • LinearMap.id) from h hx
  clear hx
  induction b with
  | zero =>
    refine low_succ_le (fun x hx => ?_) fun u x hu hx => ?_
    · change euler odd x - ((0 + 1 : ℕ) : ℂ) • x ∈ low odd 0
      rw [euler_low_zero hx, zero_sub]
      exact neg_mem (Submodule.smul_mem _ _ hx)
    · change euler odd (word odd u * x) - ((0 + 1 : ℕ) : ℂ) • (word odd u * x) ∈ low odd 0
      rw [euler_cons odd hu, euler_low_zero hx]
      simp
  | succ b ih =>
    refine low_succ_le (fun x hx => ?_) fun u x hu hx => ?_
    · have h : euler odd x - ((b + 1 : ℕ) : ℂ) • x ∈ low odd b := ih hx
      have e : euler odd x - ((b + 1 + 1 : ℕ) : ℂ) • x =
          (euler odd x - ((b + 1 : ℕ) : ℂ) • x) - x := by
        push_cast
        module
      change euler odd x - ((b + 1 + 1 : ℕ) : ℂ) • x ∈ low odd (b + 1)
      rw [e]
      exact sub_mem (low_le b h) hx
    · have h : euler odd x - ((b + 1 : ℕ) : ℂ) • x ∈ low odd b := ih hx
      have e : euler odd (word odd u * x) - ((b + 1 + 1 : ℕ) : ℂ) • (word odd u * x) =
          word odd u * (euler odd x - ((b + 1 : ℕ) : ℂ) • x) := by
        rw [euler_cons odd hu, mul_sub, mul_smul_comm]
        push_cast
        module
      change euler odd (word odd u * x) - ((b + 1 + 1 : ℕ) : ℂ) • (word odd u * x) ∈
        low odd (b + 1)
      rw [e]
      exact word_mul_low hu h

/-- If no nonempty word can be removed from `x`, then `x` has no such words. -/
theorem mem_low_of_remove [Fintype I] {b : ℕ} {x : Str odd} (hx : x ∈ low odd (b + 1))
    (h : ∀ i w, remove odd (i :: w) x = 0) : x ∈ low odd b := by
  have hb := euler_low hx
  rw [euler_eq_zero h, zero_sub] at hb
  have h₂ := Submodule.smul_mem _ (-((b + 1 : ℕ) : ℂ)⁻¹) hb
  rwa [smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr b.succ_ne_zero), one_smul] at h₂

end HTProof.Strings
end
