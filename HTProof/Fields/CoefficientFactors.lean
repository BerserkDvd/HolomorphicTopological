module

public import HTProof.Fields.CoefficientWords

/-!
# Factors of the product of the coefficients

Layer F, for the vector fields in section 7 of `SPEC.md`. The product `collect f t c B` of the
coefficients `c i` of a tuple of words, in their order, contains the signs for moving the
coefficients to the right. Here `f i` is the parity of the word `i`, and `t i` is the parity of its
coefficient.

* `collect_parity_zero`: for coefficients of parity zero it is the product without a sign. For
  multiples of one parameter it is a multiple of a power (`collect_multiples`).
* `collect_congr`: only the parities of the numbers `f i` and `t i` matter, and the parity `t i` of
  a coefficient which is zero does not matter.
* `collect_of_zero`: if one coefficient is zero, the product is zero. This holds also if two
  coefficients are in ideals whose products are zero (`collect_eq_zero`), for example if both
  contain the same central factor whose square is zero (`collect_square_zero`).
* `collect_central`: central factors of the coefficients, for example even parameters, can be
  written in front of the product. For a factor of a single coefficient this is `collect_update`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Function
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {c : Fin n → R}

/-- Coefficients of parity zero are multiplied in their order. -/
theorem collect_parity_zero (f : Fin n → ℕ) (r : Fin n → R) :
    collect f (fun _ => 0) r Finset.univ = (List.ofFn r).prod := by
  have h1 : koszulPairs (fun i j => interchange 0 (f j)) (indices (Finset.univ : Finset (Fin n))) =
      1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  rw [collect, h1, one_smul, indices_univ, List.map_ofFn]
  rfl

/-- The product of coefficients which are multiples of one parameter `r` of parity zero. -/
theorem collect_multiples (f : Fin n → ℕ) (c : Fin n → ℂ) (r : R) :
    collect f (fun _ => 0) (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  rw [collect_parity_zero]
  exact ((MultilinearMap.mkPiAlgebraFin ℂ n R).map_smul_univ c fun _ => r).trans
    (congrArg _ (MultilinearMap.mkPiAlgebraFin_apply_const r))

/-- If one coefficient is zero, the product is zero. -/
theorem collect_of_zero (f t : Fin n → ℕ) {B : Finset (Fin n)} {j : Fin n} (hj : j ∈ B)
    (h : c j = 0) : collect f t c B = 0 := by
  rw [collect, List.prod_eq_zero, smul_zero]
  exact List.mem_map.mpr ⟨j, (mem_indices _ j).mpr hj, h⟩

/-- **The product of the coefficients depends only on the parities**, and the parities which are
given for the coefficients that are zero do not matter. -/
theorem collect_congr {f f' t t' : Fin n → ℕ} {B : Finset (Fin n)}
    (hf : ∀ i ∈ B, (-1 : ℂ)^f i = (-1 : ℂ)^f' i)
    (ht : ∀ i ∈ B, c i = 0 ∨ (-1 : ℂ)^t i = (-1 : ℂ)^t' i) :
    collect f t c B = collect f' t' c B := by
  by_cases h0 : ∃ i ∈ B, c i = 0
  · obtain ⟨i, hi, h0⟩ := h0
    rw [collect_of_zero f t hi h0, collect_of_zero f' t' hi h0]
  · have hB := B.orderEmbOfFin_mem rfl
    rw [collect, collect, indices, pairs_ofFn, pairs_ofFn]
    refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    rw [interchange, interchange, pow_mul, (ht _ (hB i)).resolve_left fun h => h0 ⟨_, hB i, h⟩,
      ← pow_mul, pow_mul', hf _ (hB j), ← pow_mul']

/-- The product of multiples of one parameter `r`, if the multiples which are not zero have parity
zero. -/
theorem collect_multiples_even (f t : Fin n → ℕ) (c : Fin n → ℂ) (ht : ∀ v, c v ≠ 0 → t v = 0)
    (r : R) : collect f t (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  refine (collect_congr (fun _ _ => rfl) fun v _ => ?_).trans (collect_multiples f c r)
  by_cases h : c v = 0
  · exact .inl (by rw [h, zero_smul])
  · exact .inr (by rw [ht v h])

/-- An ordered product of coefficients with a factor in `J` and another factor in `J'` is zero. -/
theorem collect_eq_zero {J J' : Ideal R} (h1 : ∀ x ∈ J, ∀ y ∈ J', x * y = 0)
    (h2 : ∀ x ∈ J, ∀ y ∈ J', y * x = 0) (f t : Fin n → ℕ) {r : Fin n → R} {i j : Fin n}
    (hij : i ≠ j) (hi : r i ∈ J) (hj : r j ∈ J') : collect f t r Finset.univ = 0 := by
  have h {k l : Fin n} (hz : ∀ x, r k * x * r l = 0) (s u v : List (Fin n)) :
      ((s ++ k :: (u ++ l :: v)).map r).prod = 0 := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc (r k), ← mul_assoc (r k * _), hz, zero_mul, mul_zero]
  have hp : ((indices (Finset.univ : Finset (Fin n))).map r).prod = 0 := by
    obtain ⟨s, u, hs⟩ := List.append_of_mem ((mem_indices _ i).mpr (Finset.mem_univ i))
    have hm : j ∈ s ++ i :: u := hs ▸ (mem_indices _ j).mpr (Finset.mem_univ j)
    rw [hs]
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨u', v, rfl⟩ := List.append_of_mem hm
      rw [List.append_assoc, List.cons_append]
      exact h (fun x => (mul_assoc _ _ _).trans (h2 _ (Ideal.mul_mem_left _ x hi) _ hj)) _ _ _
    · obtain ⟨u', v, rfl⟩ := List.append_of_mem ((List.mem_cons.mp hm).resolve_left hij.symm)
      exact h (fun x => (mul_assoc _ _ _).trans (h1 _ hi _ (Ideal.mul_mem_left _ x hj))) _ _ _
  rw [collect, hp, smul_zero]

/-- **If two coefficients contain the same central factor whose square is zero**, the product of the
coefficients is zero. -/
theorem collect_square_zero {r : R} (hr : ∀ s, Commute r s) (h2 : r * r = 0) (f t : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j) {y y' : R} (hi : c i = r * y) (hj : c j = r * y') :
    collect f t c Finset.univ = 0 := by
  have h3 : ∀ x ∈ Ideal.span {r}, ∀ y ∈ Ideal.span {r}, x * y = 0 := fun x hx y hy => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, (hr _).left_comm, h2, mul_zero, mul_zero]
  have h4 (y : R) : r * y ∈ Ideal.span {r} :=
    (hr y).eq ▸ Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self r)
  exact collect_eq_zero h3 (fun x hx y hy => h3 y hy x hx) f t hij (hi ▸ h4 y) (hj ▸ h4 y')

/-- **Central factors of the coefficients** can be written in front of the product. -/
theorem collect_central {z : Fin n → R} (hz : ∀ i s, Commute (z i) s) (f t : Fin n → ℕ)
    (r : Fin n → R) (B : Finset (Fin n)) : collect f t (fun i => z i * r i) B =
      ((indices B).map z).prod * collect f t r B := by
  have h1 (l : List (Fin n)) :
      (l.map fun i => z i * r i).prod = (l.map z).prod * (l.map r).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      refine (Commute.list_prod_right _ _ fun x hx => ?_).mul_mul_mul_comm _ _
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact (hz j _).symm
  rw [collect, collect, h1, mul_smul_comm]

/-- **A central factor of one coefficient** is a factor of the product. -/
theorem collect_update {r : R} (hr : ∀ s, Commute r s) (f t : Fin n → ℕ) (c : Fin n → R)
    (i : Fin n) (y : R) : collect f t (update c i (r * y)) Finset.univ =
      r * collect f t (update c i y) Finset.univ := by
  have h1 : update c i (r * y) = fun j => update (1 : Fin n → R) i r j * update c i y j := by
    funext j
    by_cases hj : j = i
    · rw [hj, update_self, update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj, update_of_ne hj, Pi.one_apply, one_mul]
  have h2 : ((indices Finset.univ).map (update (1 : Fin n → R) i r)).prod = r := by
    obtain ⟨l, l', hl⟩ := List.append_of_mem ((mem_indices _ i).mpr (Finset.mem_univ i))
    have h3 := (List.nodup_cons.mp (List.nodup_middle.mp (hl ▸ indices_nodup _))).1
    have h4 (k : List (Fin n)) (hk : ∀ j ∈ k, j ∈ l ++ l') :
        (k.map (update (1 : Fin n → R) i r)).prod = 1 := List.prod_eq_one fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact update_of_ne (fun h : j = i => h3 (h ▸ hk j hj)) _ _
    rw [hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons, update_self, h4 l
      fun _ => List.mem_append_left _, h4 l' fun _ => List.mem_append_right _, one_mul, mul_one]
  rw [h1, collect_central, h2]
  intro j s
  by_cases hj : j = i
  · rw [hj, update_self]
    exact hr s
  · rw [update_of_ne hj]
    exact Commute.one_left s

end HTProof.Pairing.Koszul
end
