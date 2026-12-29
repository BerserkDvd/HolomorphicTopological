module

public import HTProof.Fields.JetWord
public import HTProof.Fields.OperatorDerivations
public import HTProof.Fields.TreeLevel

/-!
# The replacement of a letter in a matching

Layer F of `SPEC.md`, for statement D22. An odd linear map `φ^i ↦ ∑_j d_(ij) φ^j` of the letters
acts on the functions of the labels of a list of letters: the letter `x` is replaced by its image,
with the sign of the odd letters in front of it (`replaceAt`). For two letters the replacements
anticommute if `d² = 0` (`replaceAt_anticommute`).

* **The Leibniz rule for a matching** (`sum_replaceAt`). The value of a matching is the product of
  the pairings of its pairs, with the sign for the order of the letters, and a function of the
  labels of the letters which are not paired (`matchingValue`). Replace one letter by its image, and
  take the sum over all letters. If `d` preserves the pairing, the two letters of a pair give
  opposite terms. So only the letters which are not paired are left.
* If the letters are in a set of letters without pairings, except for fewer letters than there are
  pairs, all these terms are zero (`sum_replaceAt_eq_zero`).

The sign of a matching compares two orders of the odd letters, the order of the words and the order
of the pairs. If one letter changes its parity, this sign changes by the signs of the odd letters in
front of it in both orders (`signs_update`). In the order of the pairs the two letters of a pair are
neighbours (`signBefore_pair`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct
open scoped Classical

/-! ### The sign of the letters in front of a letter -/

section Signs

variable {ν : Type} {l n m : ℕ} (odd : ν → Bool)

/-- The sign `(-1)^q`, where `q` is the number of the odd letters in front of the letter `x` in the
order `r`. The labels of the letters are `a`. -/
def signBefore (r : Order l) (a : Fin l → ν) (x : Fin l) : ℂ :=
  ∏ y ∈ oddPlaces odd a, if r y x then -1 else 1

variable {odd}

/-- The square of the sign is one. -/
theorem signBefore_sq (r : Order l) (a : Fin l → ν) (x : Fin l) :
    signBefore odd r a x * signBefore odd r a x = 1 := by
  rw [signBefore, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun y _ => by split_ifs <;> norm_num

/-- A product of signs over the odd letters, if the letter `x` gets a label of the other parity. -/
theorem prod_oddPlaces_update (a : Fin l → ν) {x : Fin l} {j : ν} (hj : odd j ≠ odd (a x))
    (f : Fin l → ℂ) (hf : f x * f x = 1) :
    ∏ y ∈ oddPlaces odd (Function.update a x j), f y = f x * ∏ y ∈ oddPlaces odd a, f y := by
  rw [oddPlaces, oddPlaces, Finset.prod_filter, Finset.prod_filter,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun y hy => ?_)
  · rw [Function.update_self]
    cases h1 : odd j <;> cases h2 : odd (a x) <;> simp_all
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

/-- The sign for the odd letters in front of `y`, if the letter `x` gets a label of the other
parity. -/
theorem signBefore_update (r : Order l) (a : Fin l → ν) {x y : Fin l} {j : ν}
    (hj : odd j ≠ odd (a x)) : signBefore odd r (Function.update a x j) y =
      (if r x y then -1 else 1) * signBefore odd r a y :=
  prod_oddPlaces_update a hj _ (by split_ifs <;> norm_num)

/-- **The Koszul sign of two orders, if the letter `x` gets a label of the other parity.** It
changes by the signs for the odd letters in front of `x` in both orders. -/
theorem signs_update (w : Fin l → Fin n) (w' : Fin l → Fin m) (a : Fin l → ν) {x : Fin l} {j : ν}
    (hj : odd j ≠ odd (a x)) :
    signs (oddPlaces odd (Function.update a x j)) (grouped w) (grouped w') =
      signs (oddPlaces odd a) (grouped w) (grouped w') *
        (signBefore odd (grouped w) a x * signBefore odd (grouped w') a x) := by
  let F (i k : Fin l) : ℂ := if i < k then Koszul.flip (grouped w i k) (grouped w' i k) else 1
  have hF (i k : Fin l) : F i k * F i k = 1 := by
    simp only [F, Koszul.flip]
    split_ifs <;> norm_num
  have h1 (s : Finset (Fin l)) (i : Fin l) : (∏ k ∈ s, F i k) * ∏ k ∈ s, F i k = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => hF i k
  have h2 : signBefore odd (grouped w) a x * signBefore odd (grouped w') a x =
      ∏ y ∈ oddPlaces odd a, F x y * F y x := by
    rw [signBefore, signBefore, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · simp only [F, h, h.not_gt, grouped_rev h.ne, ↓reduceIte, mul_one, Koszul.flip]
      by_cases h3 : grouped w x y <;> by_cases h4 : grouped w' x y <;> simp [h3, h4]
    · simp [F, h, grouped]
    · simp only [F, h, h.not_gt, ↓reduceIte, one_mul, Koszul.flip]
      by_cases h3 : grouped w y x <;> by_cases h4 : grouped w' y x <;> simp [h3, h4]
  change ∏ i ∈ _, ∏ k ∈ _, F i k = (∏ i ∈ _, ∏ k ∈ _, F i k) * _
  rw [Finset.prod_congr rfl fun i _ => prod_oddPlaces_update a hj (F i) (hF i x),
    prod_oddPlaces_update a hj _ (by rw [mul_mul_mul_comm, hF, h1, one_mul]), h2,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, show F x x = 1 by simp [F]]
  ring

end Signs

/-! ### The replacement of letters -/

section Replace

variable {ν E : Type} [Fintype ν] [AddCommGroup E] [Module ℂ E] {l n : ℕ} (odd : ν → Bool)
  (d : ν → ν → ℂ)

/-- **The replacement of the letter `x`**, for functions `M` of the labels of `l` letters. The label
`i` of this letter is replaced by the linear combination `∑_j d i j · j` of labels. Every odd letter
in front of `x` in the order `r` gives a sign `-1`. -/
def replaceAt (r : Order l) (x : Fin l) : ((Fin l → ν) → E) →ₗ[ℂ] (Fin l → ν) → E where
  toFun M a := signBefore odd r a x • ∑ j, d (a x) j • M (Function.update a x j)
  map_add' M N := funext fun a => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c M := funext fun a => by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

variable {odd d}

theorem replaceAt_apply (r : Order l) (x : Fin l) (M : (Fin l → ν) → E) (a : Fin l → ν) :
    replaceAt odd d r x M a =
      signBefore odd r a x • ∑ j, d (a x) j • M (Function.update a x j) := rfl

/-- **The replacements of two letters anticommute**, if the matrix `d` is odd and its square is
zero. -/
theorem replaceAt_anticommute (hd : ∀ i j, d i j ≠ 0 → odd j ≠ odd i)
    (hdd : ∀ i k, ∑ j, d i j * d j k = 0) (w : Fin l → Fin n) (x y : Fin l) (M : (Fin l → ν) → E)
    (a : Fin l → ν) : replaceAt odd d (grouped w) x (replaceAt odd d (grouped w) y M) a +
      replaceAt odd d (grouped w) y (replaceAt odd d (grouped w) x M) a = 0 := by
  let N (x y : Fin l) : E := ∑ j, ∑ k, (d (a x) j * d (Function.update a x j y) k) •
    M (Function.update (Function.update a x j) y k)
  have h1 (x y : Fin l) : replaceAt odd d (grouped w) x (replaceAt odd d (grouped w) y M) a =
      ((if grouped w x y then -1 else 1) *
        (signBefore odd (grouped w) a x * signBefore odd (grouped w) a y)) • N x y := by
    simp only [replaceAt_apply, N, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    by_cases hj : d (a x) j = 0
    · rw [hj]
      ring
    · rw [signBefore_update _ _ (hd _ _ hj)]
      split_ifs <;> ring
  rcases eq_or_ne x y with rfl | hxy
  · have h2 : N x x = 0 := by
      simp only [N, Function.update_self, Function.update_idem]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hdd, zero_smul, Finset.sum_const_zero]
    rw [h1, h2, smul_zero, add_zero]
  · have h2 : N x y = N y x := by
      simp only [N, Function.update_of_ne hxy, Function.update_of_ne hxy.symm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm, Function.update_comm hxy]
    rw [h1, h1, h2, ← add_smul]
    refine smul_eq_zero_of_left ?_ _
    by_cases h3 : grouped w x y
    · rw [ite_eq_left h3, ite_eq_right fun h => (grouped_rev hxy w).mp h h3]
      ring
    · rw [ite_eq_right h3, ite_eq_left ((grouped_rev hxy w).mpr h3)]
      ring

end Replace

/-! ### The Leibniz rule for a matching -/

section Matching

variable {ν E : Type} [AddCommGroup E] [Module ℂ E] {l n : ℕ} (odd : ν → Bool)
  (g : ν → ν → ℂ) {w : Fin l → Fin (n + 1)} (p : Matching w)

/-- **The value of a matching** as a function of the labels `a` of the letters: the Koszul sign,
the number `g i j` for every pair with the labels `i` and `j`, and a function `f` of the labels of
the letters which are not paired. -/
def matchingValue (f : (Fin (unused p).card → ν) → E) (a : Fin l → ν) : E :=
  (signs (oddPlaces odd a) (grouped w) (grouped (rankOf p)) *
    ∏ e ∈ p.val, g (a (ofLex e).1) (a (ofLex e).2)) • f (a ∘ freeLabel p)

variable {odd g}

/-- In the order of the pairs the second letter of a pair is directly behind the first one. -/
theorem signBefore_pair {e : Edge l} (he : e ∈ p.val) (a : Fin l → ν) :
    signBefore odd (grouped (rankOf p)) a (ofLex e).2 =
      (-1) ^ (odd (a (ofLex e).1)).toNat * signBefore odd (grouped (rankOf p)) a (ofLex e).1 := by
  obtain ⟨j, rfl⟩ := label_surj p e he
  set s := (ofLex (label p j)).1
  set t := (ofLex (label p j)).2
  have hst : s < t := p.prop.ordered _ he
  have hs : rankOf p s = j.castSucc := (rank_fibre p j s).mpr (by simp [ends, s])
  have ht : rankOf p t = j.castSucc := (rank_fibre p j t).mpr (by simp [ends, t])
  have hr (y : Fin l) (hy : y ≠ s) : grouped (rankOf p) y t ↔ grouped (rankOf p) y s := by
    by_cases h : rankOf p y = j.castSucc
    · have h1 := (rank_fibre p j y).mp h
      rw [ends, Finset.mem_insert, Finset.mem_singleton] at h1
      obtain rfl : y = t := h1.resolve_left hy
      simp [grouped, hs, ht, hst.not_gt]
    · simp [grouped, hs, ht, h]
  rw [signBefore, signBefore, oddPlaces, Finset.prod_filter, Finset.prod_filter,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun y hy => ?_)
  · cases odd (a s) <;> simp [grouped, hs, ht, hst]
  · rw [hr y (Finset.ne_of_mem_erase hy)]

variable [Fintype ν] {d : ν → ν → ℂ} (hd : ∀ i j, d i j ≠ 0 → odd j ≠ odd i)
  (hg : ∀ i j, ∑ k, d i k * g k j + (-1) ^ (odd i).toNat * ∑ k, d j k * g i k = 0)

include hd

/-- The replacement of a letter `x` of the pair `e` in the value of a matching. -/
theorem replaceAt_paired (f : (Fin (unused p).card → ν) → E) (a : Fin l → ν) {e : Edge l}
    (he : e ∈ p.val) {x : Fin l} (hx : x ∈ ends e) :
    replaceAt odd d (grouped w) x (matchingValue odd g p f) a =
      (signBefore odd (grouped (rankOf p)) a x * ∑ j, d (a x) j *
        g (Function.update a x j (ofLex e).1) (Function.update a x j (ofLex e).2)) •
        (signs (oddPlaces odd a) (grouped w) (grouped (rankOf p)) *
          ∏ e' ∈ p.val.erase e, g (a (ofLex e').1) (a (ofLex e').2)) • f (a ∘ freeLabel p) := by
  have h1 (j : ν) : Function.update a x j ∘ freeLabel p = a ∘ freeLabel p := by
    refine funext fun i => Function.update_of_ne (fun h : freeLabel p i = x => ?_) _ _
    exact (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl i)).2 e he (h.symm ▸ hx)
  have h2 (j : ν) : ∏ e' ∈ p.val, g (Function.update a x j (ofLex e').1)
      (Function.update a x j (ofLex e').2) =
        g (Function.update a x j (ofLex e).1) (Function.update a x j (ofLex e).2) *
          ∏ e' ∈ p.val.erase e, g (a (ofLex e').1) (a (ofLex e').2) := by
    rw [← Finset.mul_prod_erase _ _ he]
    refine congrArg _ (Finset.prod_congr rfl fun e' he' => ?_)
    have h3 := Finset.disjoint_left.mp (p.prop.unique e he e' (Finset.mem_of_mem_erase he')
      (Finset.ne_of_mem_erase he').symm) hx
    rw [Function.update_of_ne fun h => h3 (by simp [ends, h]),
      Function.update_of_ne fun h => h3 (by simp [ends, h])]
  rw [replaceAt_apply, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matchingValue, h1, h2, smul_smul, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  by_cases hj : d (a x) j = 0
  · simp only [hj, zero_mul, mul_zero]
  · rw [signs_update _ _ _ (hd _ _ hj)]
    linear_combination (d (a x) j * signs (oddPlaces odd a) (grouped w) (grouped (rankOf p)) *
      signBefore odd (grouped (rankOf p)) a x *
      g (Function.update a x j (ofLex e).1) (Function.update a x j (ofLex e).2) *
      ∏ e' ∈ p.val.erase e, g (a (ofLex e').1) (a (ofLex e').2)) * signBefore_sq (grouped w) a x

include hg

/-- **The Leibniz rule for a matching.** Let the matrix `d` be odd, and let it preserve the numbers
`g i j` of the pairs, with the signs of an odd derivation. In the sum of the replacements at all
letters the two letters of a pair give opposite terms. So only the letters which are not paired are
left. -/
theorem sum_replaceAt (f : (Fin (unused p).card → ν) → E) (a : Fin l → ν) :
    ∑ x, replaceAt odd d (grouped w) x (matchingValue odd g p f) a =
      ∑ x ∈ unused p, replaceAt odd d (grouped w) x (matchingValue odd g p f) a := by
  have h1 : (unused p)ᶜ = p.val.biUnion ends := by
    ext x
    simp [unused]
  rw [← Finset.sum_add_sum_compl (unused p), h1, Finset.sum_biUnion fun e he e' he' hne =>
    p.prop.unique e he e' he' hne]
  refine (congrArg _ (Finset.sum_eq_zero fun e he => ?_)).trans (add_zero _)
  have h2 := p.prop.ordered e he
  rw [ends, Finset.sum_pair h2.ne, replaceAt_paired p hd f a he (by simp [ends]),
    replaceAt_paired p hd f a he (by simp [ends]), ← add_smul, signBefore_pair p he a]
  refine smul_eq_zero_of_left ?_ _
  simp only [Function.update_self, Function.update_of_ne h2.ne, Function.update_of_ne h2.ne']
  linear_combination signBefore odd (grouped (rankOf p)) a (ofLex e).1 *
    hg (a (ofLex e).1) (a (ofLex e).2)

/-- **Not enough letters for the pairs.** Let `d` be as in `sum_replaceAt`, and let `g i j = 0` for
all `i` and `j` in the set `S`. Let every word have at most one letter which is not in `S`, and let
the word `v` have none. If a matching of the `n+1` words has more than `n` pairs, the sum of the
replacements at all letters is zero. -/
theorem sum_replaceAt_eq_zero {S : Set ν} (hS : ∀ i ∈ S, ∀ j ∈ S, g i j = 0)
    (f : (Fin (unused p).card → ν) → E) (hp : n < p.val.card) {a : Fin l → ν} {v : Fin (n + 1)}
    (hv : ∀ x, w x = v → a x ∈ S) (ha : ∀ x y, w x = w y → a x ∉ S → a y ∉ S → x = y) :
    ∑ x, replaceAt odd d (grouped w) x (matchingValue odd g p f) a = 0 := by
  have h1 : ∏ e ∈ p.val, g (a (ofLex e).1) (a (ofLex e).2) = 0 := by
    by_contra h
    have h2 := card_pairs_le p (fun x => a x ∉ S) (Finset.univ.erase v) (fun e he => ?_) ha
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
      omega
    · obtain ⟨x, hx, hxS⟩ : ∃ x ∈ ends e, a x ∉ S := by
        by_contra h2
        push Not at h2
        exact Finset.prod_ne_zero_iff.mp h e he
          (hS _ (h2 _ (by simp [ends])) _ (h2 _ (by simp [ends])))
      exact ⟨x, hx, hxS, Finset.mem_erase.mpr ⟨fun h => hxS (hv x h), Finset.mem_univ _⟩⟩
  rw [sum_replaceAt p hd hg f a]
  refine Finset.sum_eq_zero fun x hx => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ =>
    smul_eq_zero_of_right _ (smul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _))
  refine Eq.trans (Finset.prod_congr rfl fun e he => ?_) h1
  have h2 := (Finset.mem_filter.mp hx).2 e he
  rw [Function.update_of_ne fun h => h2 (by simp [ends, h]),
    Function.update_of_ne fun h => h2 (by simp [ends, h])]

end Matching

end HTProof.Pairing
end
