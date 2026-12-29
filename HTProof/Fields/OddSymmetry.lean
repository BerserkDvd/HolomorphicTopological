module

public import HTProof.Examples.Consistency
public import HTProof.Fields.TreeDensities

/-!
# Odd symmetries of the pairing and terms with loops

Layer F, for statement D22 of `SPEC.md`. Let `δ φ^i = ∑_j d_(ij) φ^j` be an odd vector field which
is linear in the fields, preserves the pairing and has the square zero (`PairingData.OddSymmetry`).
Let `S` be a set of fields without pairings among themselves, and let `W` be a density in the fields
of `S`. Then the terms with loops in the brackets of the density `δ W` cancel, in every dimension
(`OddSymmetry.eta_variation`). So `δ W` defines a theory if and only if it solves the classical
master equation (`OddSymmetry.consistent_iff`).

**The proof.** The terms cancel for every matching of the letters separately. No property of the
integrals is used for this. In a word of `δ W` one letter of a word of `W` is replaced by its image
under `δ`. The sign is that of the odd letters in front of this letter. So a bracket of `n+1` words
of `δ W` is a sum over the choices of one letter in every word. A term with a loop is a matching
with more than `n` pairs. Consider the contribution of such a matching as a function of the labels
of all letters.

* **The Leibniz rule for a matching** (`sum_replaceAt`). Replace one letter by its image under `δ`,
  and take the sum over all letters. Because `δ` preserves the pairing, the two letters of a pair
  give opposite terms. So only the letters which are not paired are left.
* First replace one letter in each of the words `1, …, n`, and none in the word `0`. Then at most
  `n` letters are not in `S`. Every pair needs such a letter, and there are more than `n` pairs. So
  the terms of the letters which are not paired are zero as well, and the sum over one more
  replacement is zero (`sum_replaceAt_eq_zero`).
* The part of this sum with the additional replacement in the word `0` is the sum over the choices
  of one letter in every word. In the other part there are two replacements in one of the words
  `1, …, n`. This part is zero, because the replacements of two letters anticommute
  (`replaceAt_anticommute`): the vector field `δ` is odd and has the square zero. So the sum over
  the choices is zero (`JetWord.sum_replace`).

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

/-! ### Words with a replaced letter -/

/-- Let `C v` be finite sets. A sum over the functions `c` with `c v ∈ C v` is zero if the sum over
these functions and over all changes of the value `c u` is zero. -/
theorem sum_eq_zero_of_update {I E : Type} [Fintype I] [DecidableEq I] {C : I → Type}
    [∀ v, Fintype (C v)] [AddCommGroup E] [Module ℂ E] (u : I) {f : (∀ v, C v) → E}
    (h : ∑ c, ∑ q, f (Function.update c u q) = 0) : ∑ c, f c = 0 := by
  let e : (∀ v, C v) × C u → (∀ v, C v) × C u := fun p => (Function.update p.1 u p.2, p.1 u)
  have he : Function.Involutive e := fun p => by simp [e]
  have h1 := Equiv.sum_comp he.toPerm fun p => f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right] at h1
  have h2 : ∑ _q : C u, ∑ c, f c = 0 := h1.symm.trans h
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h2
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h3)
    exact Finset.sum_eq_zero fun c _ => isEmptyElim (c u)
  · exact h3

namespace Operator.JetWord

variable {ν : Type} {H n : ℕ}

/-- The word in which the letter `q.1` has the new label `q.2`. -/
def replace (y : JetWord ν H) (q : Fin y.len × ν) : JetWord ν H :=
  ⟨y.len, y.pos, Function.update y.label q.1 q.2, y.jet⟩

/-- The coefficient of the word `y.replace q` in the image of the word `y` under the odd derivation
with the matrix `d`. -/
def replaceCoeff (odd : ν → Bool) (d : ν → ν → ℂ) (y : JetWord ν H) (q : Fin y.len × ν) : ℂ :=
  (-1) ^ oddBefore (odd ∘ y.label) q.1 * d (y.label q.1) q.2

/-- A new label of the other parity changes the parity of the word. -/
theorem degree_replace {odd : ν → Bool} (y : JetWord ν H) (q : Fin y.len × ν)
    (hq : odd q.2 ≠ odd (y.label q.1)) :
    (-1 : ℂ) ^ degree odd (y.replace q) = -(-1) ^ degree odd y := by
  have h1 := prod_oddPlaces_update y.label hq (fun _ => (-1 : ℂ)) (by norm_num)
  rwa [Finset.prod_const, Finset.prod_const, neg_one_mul] at h1

variable (x : Fin n → JetWord ν H)

/-- The labels of all letters of the words `x v`, if the word `x v` gets the labels `b v`. -/
def joinLabels (b : ∀ v, Fin (x v).len → ν) : Fin (size x) → ν :=
  fun z => b (owner x z) (ofLex (index x z)).2

/-- The label of the letter `i` of the word `v`. -/
theorem joinLabels_place (b : ∀ v, Fin (x v).len → ν) (v : Fin n) (i : Fin (x v).len) :
    joinLabels x b (place x v i) = b v i :=
  congrArg (fun q : Places x => b (ofLex q).1 (ofLex q).2)
    ((index x).apply_symm_apply (toLex ⟨v, i⟩))

/-- A new label of the letter `i` of the word `v`. -/
theorem joinLabels_update (b : ∀ v, Fin (x v).len → ν) (v : Fin n) (i : Fin (x v).len) (j : ν) :
    Function.update (joinLabels x b) (place x v i) j =
      joinLabels x (Function.update b v (Function.update (b v) i j)) := by
  funext z
  obtain ⟨k, hz⟩ := place_surj x (rfl : owner x z = owner x z)
  generalize owner x z = u at k hz
  rw [← hz, joinLabels_place]
  rcases eq_or_ne u v with rfl | hu
  · rw [Function.update_self]
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne ((place_strict x u).injective.ne hk),
        joinLabels_place]
  · rw [Function.update_of_ne hu, Function.update_of_ne fun h => hu ?_, joinLabels_place]
    have h1 := congrArg (owner x) h
    rwa [owner_place, owner_place] at h1

/-- A product over the letters of all words. -/
@[to_additive /-- A sum over the letters of all words. -/]
theorem prod_all_letters {K : Type*} [CommMonoid K] (f : Fin (size x) → K) :
    ∏ z, f z = ∏ v, ∏ i, f (place x v i) :=
  ((index x).symm.toEquiv.prod_comp f).symm.trans
    (Fintype.prod_sigma fun q : Σ v, Fin (x v).len => f ((index x).symm (toLex q)))

/-- The sign for the odd letters of the words in front of the word `v`. -/
def signWords (odd : ν → Bool) (b : ∀ v, Fin (x v).len → ν) (v : Fin n) : ℂ :=
  ∏ u, ∏ k, if u < v ∧ odd (b u k) = true then -1 else 1

/-- The sign for the odd letters in front of the letter `i` of the word `v`. -/
theorem signBefore_place (odd : ν → Bool) (b : ∀ v, Fin (x v).len → ν) (v : Fin n)
    (i : Fin (x v).len) : signBefore odd (grouped (owner x)) (joinLabels x b) (place x v i) =
      signWords x odd b v * (-1) ^ oddBefore (odd ∘ b v) i := by
  have h1 : (-1 : ℂ) ^ oddBefore (odd ∘ b v) i = ∏ u, if u = v then
      ∏ k, if place x u k < place x v i ∧ odd (b u k) = true then -1 else 1 else 1 := by
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ v), oddBefore,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [(place_strict x v).lt_iff_lt, Function.comp_apply]
    by_cases h2 : k < i <;> cases h3 : odd (b v k) <;> simp [h2]
  rw [h1, signWords, ← Finset.prod_mul_distrib, signBefore, oddPlaces, Finset.prod_filter,
    prod_all_letters]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [joinLabels_place, grouped, owner_place]
  rcases lt_trichotomy u v with h | h | h
  · simp [h, h.ne]
  · subst h
    simp [← ite_and, and_comm]
  · simp [h.not_gt, h.ne']

section Sums

variable {E : Type} [Fintype ν] [AddCommGroup E] [Module ℂ E] (odd : ν → Bool) (d : ν → ν → ℂ)

/-- **The replacement of one letter in the word `v`**, summed over the letters of this word. -/
def replaceWord (v : Fin n) : ((Fin (size x) → ν) → E) →ₗ[ℂ] (Fin (size x) → ν) → E :=
  ∑ i, replaceAt odd d (grouped (owner x)) (place x v i)

variable {odd d}

/-- The replacement of one letter in the word `v` is the sum over the words `(x v).replace q`, up to
the sign of the words in front of it. The other words can have any labels `b u`. -/
theorem replaceWord_label (v : Fin n) (M : (Fin (size x) → ν) → E)
    (b : ∀ v, Fin (x v).len → ν) :
    replaceWord x odd d v M (joinLabels x (Function.update b v (x v).label)) =
      signWords x odd (Function.update b v (x v).label) v • ∑ q, replaceCoeff odd d (x v) q •
        M (joinLabels x (Function.update b v (Function.update (x v).label q.1 q.2))) := by
  simp only [replaceWord, LinearMap.sum_apply, Finset.sum_apply, replaceAt_apply,
    signBefore_place, joinLabels_place, joinLabels_update, Function.update_self,
    Function.update_idem, Fintype.sum_prod_type, replaceCoeff, Finset.smul_sum, smul_smul,
    mul_assoc]

variable (hd : ∀ i j, d i j ≠ 0 → odd j ≠ odd i) (hdd : ∀ i k, ∑ j, d i j * d j k = 0)

include hd hdd

/-- A second replacement in the same word gives zero. -/
theorem replaceWord_twice (v : Fin n) (M : (Fin (size x) → ν) → E) (a : Fin (size x) → ν) :
    replaceWord x odd d v (replaceWord x odd d v M) a = 0 := by
  have h1 := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => Finset.sum_eq_zero fun j
    (_ : j ∈ Finset.univ) => replaceAt_anticommute hd hdd (owner x) (place x v i) (place x v j) M a
  simp only [Finset.sum_add_distrib] at h1
  rw [Finset.sum_comm, ← two_smul ℂ] at h1
  simpa only [replaceWord, LinearMap.sum_apply, map_sum, Finset.sum_apply] using
    (smul_eq_zero.mp h1).resolve_left two_ne_zero

/-- **The sum over one replaced letter in every word.** Let all letters of the `n+1` words `x v` be
in the set `S`. Let `M` be a function of the labels of the letters. Assume that the sum of its
replacements at all letters is zero whenever every word has at most one letter which is not in `S`
and the word `0` has none. Replace one letter in every word. Then the sum of the values of `M` over
the replaced letters and their new labels, with the product of the coefficients `replaceCoeff` of
the words, is zero. -/
theorem sum_replace {S : Set ν} (x : Fin (n + 1) → JetWord ν H) (hx : ∀ v i, (x v).label i ∈ S)
    {M : (Fin (size x) → ν) → E} (hM : ∀ a, (∀ z, owner x z = 0 → a z ∈ S) →
      (∀ y z, owner x y = owner x z → a y ∉ S → a z ∉ S → y = z) →
        ∑ z, replaceAt odd d (grouped (owner x)) z M a = 0) :
    ∑ c : ∀ v, Fin (x v).len × ν, (∏ v, replaceCoeff odd d (x v) (c v)) •
      M (joinLabels x fun v => ((x v).replace (c v)).label) = 0 := by
  let κ (v : Fin (n + 1)) (q : Fin (x v).len × ν) : ℂ := replaceCoeff odd d (x v) q
  -- the labels after the replacements, and the same without the replacement in the word `0`
  let B (c : ∀ v, Fin (x v).len × ν) (v : Fin (n + 1)) : Fin (x v).len → ν :=
    Function.update (x v).label (c v).1 (c v).2
  let B' (c : ∀ v, Fin (x v).len × ν) := Function.update (B c) 0 (x 0).label
  have hB (c : ∀ v, Fin (x v).len × ν) (u : Fin (n + 1)) (q : Fin (x u).len × ν) :
      B (Function.update c u q) =
        Function.update (B c) u (Function.update (x u).label q.1 q.2) :=
    funext fun v => Function.apply_update (fun v (q : Fin (x v).len × ν) =>
      Function.update (x v).label q.1 q.2) c u q v
  have hκ (s : Finset (Fin (n + 1))) (c : ∀ v, Fin (x v).len × ν) {u : Fin (n + 1)} (hu : u ∈ s)
      (q : Fin (x u).len × ν) : ∏ v ∈ s, κ v (Function.update c u q v) =
        (∏ v ∈ s.erase u, κ v (c v)) * κ u q := by
    rw [← Finset.prod_erase_mul _ _ hu, Function.update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun v hv => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)])
  -- in the sum over the replacements in the word `0` use the other words
  have h1 (c : ∀ v, Fin (x v).len × ν) : ∑ q, κ 0 q • M (joinLabels x (B (Function.update c 0 q))) =
      -∑ u ∈ Finset.univ.erase 0, replaceWord x odd d u M (joinLabels x (B' c)) := by
    have h3 (z : Fin (size x)) (hz : joinLabels x (B' c) z ∉ S) :
        owner x z ≠ 0 ∧ z = place x (owner x z) (c (owner x z)).1 := by
      obtain ⟨i, hi⟩ := place_surj x (rfl : owner x z = owner x z)
      generalize owner x z = v at i hi
      rw [← hi, joinLabels_place] at hz
      have hv : v ≠ 0 := fun h => by
        subst h
        exact hz (by simp only [B', Function.update_self, hx])
      refine ⟨hv, hi ▸ congrArg (place x v) (by_contra fun h => hz ?_)⟩
      simp only [B', B, Function.update_of_ne hv, Function.update_of_ne h, hx]
    have h4 : ∑ u, replaceWord x odd d u M (joinLabels x (B' c)) = 0 := by
      simp only [replaceWord, LinearMap.sum_apply, Finset.sum_apply]
      refine (sum_all_letters x _).symm.trans (hM _ (fun z hz => by_contra fun h => (h3 z h).1 hz)
        fun y z hyz hy hz => (h3 y hy).2.trans ?_)
      rw [hyz]
      exact (h3 z hz).2.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), replaceWord_label,
      show signWords x odd _ 0 = 1 from Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun k _ =>
        ite_eq_right fun h => Fin.not_lt_zero u h.1, one_smul] at h4
    simp only [hB]
    exact eq_neg_of_add_eq_zero_left h4
  let T (u : Fin (n + 1)) (c : ∀ v, Fin (x v).len × ν) : E :=
    (∏ v ∈ Finset.univ.erase 0, κ v (c v)) • replaceWord x odd d u M (joinLabels x (B' c))
  have h3 (c : ∀ v, Fin (x v).len × ν) : ∑ q, (∏ v, κ v (Function.update c 0 q v)) •
      M (joinLabels x (B (Function.update c 0 q))) = -∑ u ∈ Finset.univ.erase 0, T u c := by
    simp only [hκ _ c (Finset.mem_univ 0), mul_smul, ← Finset.smul_sum, h1, smul_neg, T]
  -- a second replacement in the word `u`
  have h4 (u : Fin (n + 1)) (hu : u ∈ Finset.univ.erase 0) : ∑ c, T u c = 0 := by
    refine sum_eq_zero_of_update u (Finset.sum_eq_zero fun c _ => ?_)
    have h5 (q : Fin (x u).len × ν) : B' (Function.update c u q) =
        Function.update (B' c) u (Function.update (x u).label q.1 q.2) := by
      simp only [B', hB]
      exact Function.update_comm (Finset.ne_of_mem_erase hu) _ _ _
    simp only [T, hκ _ c hu, mul_smul, ← Finset.smul_sum, h5]
    refine smul_eq_zero_of_right _ ((smul_eq_zero.mp ((replaceWord_label x u _ (B' c)).symm.trans
      (replaceWord_twice x hd hdd u M _))).resolve_left ?_)
    exact Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs <;> norm_num
  refine sum_eq_zero_of_update 0 ((Finset.sum_congr rfl fun c _ => h3 c).trans ?_)
  rw [Finset.sum_neg_distrib, Finset.sum_comm, Finset.sum_eq_zero h4, neg_zero]

end Sums

end Operator.JetWord

namespace Operator

/-- **An odd derivation which is linear in the letters, on a word.** Every letter is replaced by its
image, with the sign for the odd letters in front of it. -/
theorem derivation_word {ν : Type} [Fintype ν] {odd : ν → Bool} {H n : ℕ} {d : ν → ν → ℂ}
    {V : ν → (Fin H → ℕ) → Alg odd H} (hV : ∀ i p, Homogeneous odd ((odd i).toNat + 1) (V i p))
    (h : ∀ i p, V i p = ∑ j, d i j • jet odd j p) (a : Fin n → ν) (p : Fin n → Fin H → ℕ) :
    derivation odd 1 V hV (product odd a p) = ∑ i, ∑ j,
      ((-1) ^ oddBefore (odd ∘ a) i * d (a i) j) • product odd (Function.update a i j) p := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero, show product odd a p = algebraMap ℂ _ 1 from (map_one _).symm,
      derivation_scalar]
  | succ n ih =>
    rw [product_succ, derivation_mul, derivation_jet, ih, h, Fin.sum_univ_succ, Finset.sum_mul,
      twist_homogeneous 1 (homogeneous_jet odd (a 0) (p 0)), one_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [oddBefore_zero, pow_zero, one_mul, smul_mul_assoc, product_succ, Function.update_self]
      exact congrArg (fun a' => _ • (_ * product odd a' _))
        (funext fun i => (Function.update_of_ne (Fin.succ_ne_zero i) j a).symm)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, product_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        oddBefore_succ, pow_add, mul_assoc]
      exact congrArg (fun a' => _ • (_ * product odd a' _))
        (Function.update_comp_eq_of_injective a (Fin.succ_injective n) i j).symm

namespace PairingData

open JetWord

/-! ### Brackets and eta of words with replaced letters -/

section Brackets

variable {ν R : Type} [Ring R] [Algebra ℂ R] {H T n l : ℕ} (G : PairingData ν H T)

/-- The contribution of a matching to a bracket of words is a function of the labels as in
`matchingValue`. -/
theorem output_matchingValue {w : Fin l → Fin (n + 1)} (p : Matching w) (P : Jets (Fin l) H) :
    ∃ f : (Fin (unused p).card → ν) → In G.odd H, ∀ a,
      G.realizeClass (a ∘ freeLabel p) (G.output a 1 p P) = matchingValue G.odd G.pair p f a := by
  by_cases h : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · refine ⟨fun f => diagonal (H + T) (n + 1) • G.realizeClass f (jetClass _ _ (wickJet p T P)),
      fun a => ?_⟩
    have h1 : ∏ e ∈ p.val, G.fields.coeff a e =
        ∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2) :=
      Finset.prod_congr rfl fun e he => ite_eq_right (p.prop.ordered e he).ne
    rw [output, ite_eq_left h, one_pow, one_smul, map_smul, matchingValue, wickFactor, h1,
      smul_smul, mul_comm (diagonal _ _)]
  · refine ⟨0, fun a => ?_⟩
    rw [output, ite_eq_right h, map_zero, matchingValue, Pi.zero_apply, smul_zero]

/-- The product of coefficients which are multiples of one parameter `r` of parity zero. -/
theorem collect_multiples (f : Fin n → ℕ) (c : Fin n → ℂ) (r : R) :
    collect f (fun _ => 0) (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  have h1 : koszulPairs (fun i j => interchange 0 (f j)) (indices (Finset.univ : Finset (Fin n))) =
      1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  rw [collect, h1, one_smul, indices_univ, List.map_ofFn]
  exact ((MultilinearMap.mkPiAlgebraFin ℂ n R).map_smul_univ c fun _ => r).trans
    (congrArg _ (MultilinearMap.mkPiAlgebraFin_apply_const r))

/-- Words with the coefficient zero do not contribute to eta. -/
theorem finiteEta_nonzero {β : Type} [Fintype β] (hT : 0 < H + T) (h : R) (X : β → JetWord ν H)
    (c : β → ℂ) (r : R) (m : ℕ) :
    G.finiteEta hT h (fun i : {i // c i ≠ 0} => X i) (fun _ => 0) (fun i => c i • r) m =
      G.finiteEta hT h X (fun _ => 0) (fun i => c i • r) m := by
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Fintype.sum_of_injective (fun e : Fin (k + 2) → {i // c i ≠ 0} => Subtype.val ∘ e)
    Subtype.val_injective.comp_left _ _ (fun e he => ?_) fun e => rfl
  obtain ⟨v, hv⟩ : ∃ v, c (e v) = 0 := by
    by_contra h0
    exact he ⟨fun v => ⟨e v, fun h1 => h0 ⟨v, h1⟩⟩, rfl⟩
  rw [G.wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 : collect (JetWord.degree G.odd ∘ X ∘ e) ((fun _ => 0) ∘ e) ((fun i => c i • r) ∘ e)
      Finset.univ = 0 := (collect_multiples _ (c ∘ e) r).trans
    (smul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) hv) _)
  rw [h1, mul_zero, tmul_zero]

end Brackets

section Symmetry

variable {ν R : Type} [Fintype ν] [Ring R] [Algebra ℂ R] {H T n : ℕ}

/-- **An odd linear symmetry of the pairing**: an odd vector field `δ φ^i = ∑_j d_(ij) φ^j` with
`δ² = 0` and `⟨δ φ^i, φ^j⟩ + (-1)^|i| ⟨φ^i, δ φ^j⟩ = 0`. -/
structure OddSymmetry (G : PairingData ν H T) where
  /-- The matrix `d_(ij)`. -/
  matrix : ν → ν → ℂ
  /-- The vector field is odd. -/
  odd : ∀ i j, matrix i j ≠ 0 → G.odd j ≠ G.odd i
  /-- The square of the vector field is zero. -/
  square : ∀ i k, ∑ j, matrix i j * matrix j k = 0
  /-- The vector field preserves the pairing. -/
  pair : ∀ i j, ∑ k, matrix i k * G.pair k j +
    (-1) ^ (G.odd i).toNat * ∑ k, matrix j k * G.pair i k = 0

namespace OddSymmetry

variable {G : PairingData ν H T} (δ : G.OddSymmetry)

/-- The image `δ φ^i = ∑_j d_(ij) φ^j` of a field. -/
def value (i : ν) : Alg G.odd H := ∑ j, δ.matrix i j • jet G.odd j 0

/-- The vector field `δ` is odd. -/
theorem value_parity (i : ν) : Homogeneous G.odd ((G.odd i).toNat + 1) (δ.value i) := by
  refine Homogeneous.sum _ fun j _ => ?_
  by_cases h0 : δ.matrix i j = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine ((homogeneous_jet G.odd j 0).congr ?_).smul _
    have h1 := δ.odd i j h0
    cases h2 : G.odd i <;> cases h3 : G.odd j <;> simp_all

/-- The action of the vector field `δ` on local operators. -/
def variation : Alg G.odd H →ₗ[ℂ] Alg G.odd H := G.evolution δ.value δ.value_parity

variable {S : Set ν} (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0)

section

include hS

/-- **The terms with loops cancel.** Take `n+1` words with letters in `S`, where the pairings of the
fields in `S` are zero. In every word replace one letter by its image under `δ`. The sum of the
brackets over the replaced letters and their new labels does not contain the loop parameter. -/
theorem sum_wordBracket (hT : 0 < H + T) (x : Fin (n + 1) → JetWord ν H)
    (hx : ∀ v i, (x v).label i ∈ S) (z : Fin (n + 1) → ℂ) (r h : R) :
    ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) h =
      ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) 0 := by
  have key (h : R) : ∑ c : ∀ v, Fin (x v).len × ν, G.wordBracket hT
      (fun v => (x v).replace (c v)) (fun _ => 0)
        (fun v => (z v * replaceCoeff G.odd δ.matrix (x v) (c v)) • r) h =
      ∑ p : Matching (JetWord.owner x), (∑ c : ∀ v, Fin (x v).len × ν,
        (∏ v, replaceCoeff G.odd δ.matrix (x v) (c v)) •
          G.realizeClass ((joinLabels x fun v => ((x v).replace (c v)).label) ∘ freeLabel p)
            (G.output (joinLabels x fun v => ((x v).replace (c v)).label) 1 p
              (tensorJets (jets x)))) ⊗ₜ[ℂ]
          (h ^ loops (n + 1) p.val.card * (∏ v, z v) • r ^ (n + 1)) := by
    simp only [sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [G.wordBracket_sum, collect_multiples, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_smul, ← smul_tmul', ← tmul_smul, ← mul_smul_comm, smul_comm]
    rfl
  rw [key, key]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : n < p.val.card
  · obtain ⟨f, hf⟩ := G.output_matchingValue p (tensorJets (jets x))
    simp only [hf]
    rw [sum_replace δ.odd δ.square x hx fun a hv ha =>
      sum_replaceAt_eq_zero p δ.odd δ.pair hS f hp hv ha, zero_tmul, zero_tmul]
  · rw [show loops (n + 1) p.val.card = 0 by unfold loops; omega, pow_zero, pow_zero]

/-- Eta of the words with one replaced letter does not contain the loop parameter. -/
theorem finiteEta_replace {β : Type} [Fintype β] (hT : 0 < H + T) (X : β → JetWord ν H)
    (hX : ∀ m i, (X m).label i ∈ S) (z : β → ℂ) (r h : R) (N : ℕ) :
    G.finiteEta hT h (fun q : Σ m, Fin (X m).len × ν => (X q.1).replace q.2) (fun _ => 0)
        (fun q => (z q.1 * replaceCoeff G.odd δ.matrix (X q.1) q.2) • r) N =
      G.finiteEta hT 0 (fun q : Σ m, Fin (X m).len × ν => (X q.1).replace q.2) (fun _ => 0)
        (fun q => (z q.1 * replaceCoeff G.odd δ.matrix (X q.1) q.2) • r) N := by
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  let E : (Fin (k + 2) → Σ m, Fin (X m).len × ν) ≃
      Σ e : Fin (k + 2) → β, ∀ v, Fin (X (e v)).len × ν :=
    ⟨fun t => ⟨fun v => (t v).1, fun v => (t v).2⟩, fun s v => ⟨s.1 v, s.2 v⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [← E.symm.sum_comp, ← E.symm.sum_comp, Fintype.sum_sigma, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => δ.sum_wordBracket hS hT (X ∘ e) (fun v => hX (e v))
    (z ∘ e) r h

end

/-- The words of a density `W` with one replaced letter present the interaction `δ W`. -/
theorem present_replace {k : ℕ} {C : (n : ℕ) → (Fin n → ν) → Prop} (w : Words G.odd H k C)
    (r : R) : ∑ q : Σ m, Fin (w.input m).len × ν, G.wordClass ((w.input q.1).replace q.2) ⊗ₜ[ℂ]
        ((w.coeff q.1.val * replaceCoeff G.odd δ.matrix (w.input q.1) q.2) • r) =
      G.localClass (δ.variation w.value) ⊗ₜ[ℂ] r := by
  have h1 (m : {m // 0 < w.len m}) (q : Fin (w.len m.val) × ν) :
      G.wordClass ((w.input m).replace q) = G.localClass (product G.odd
        (Function.update (w.label m.val) q.1 q.2) (w.order m.val)) := G.localClass_word m.prop _ _
  have h2 (i : ν) (p : Fin H → ℕ) : iterD G.odd p (δ.value i) =
      ∑ j, δ.matrix i j • jet G.odd j p := by
    rw [value, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, iterD_jet, zero_add]
  rw [Words.value, map_sum, map_sum, sum_tmul, Fintype.sum_sigma]
  refine Eq.trans ?_ (G.sum_input w (fun m => G.localClass (δ.variation
    (w.coeff m • product G.odd (w.label m) (w.order m))) ⊗ₜ[ℂ] r) fun m hm => ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    have h3 : δ.variation (product G.odd (w.label m.val) (w.order m.val)) = _ :=
      derivation_word (fun i p => (δ.value_parity i).iterD p) h2 _ _
    rw [map_smul, map_smul, h3, map_sum, Fintype.sum_prod_type, Finset.smul_sum, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum, sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (congrArg (· ⊗ₜ[ℂ] _) (h1 m (i, j))).trans ?_
    rw [tmul_smul, smul_tmul', map_smul, smul_smul]
    rfl
  · have h3 (n : ℕ) (hn : n = 0) (a : Fin n → ν) (p : Fin n → Fin H → ℕ) :
        δ.variation (product G.odd a p) = 0 := by
      subst hn
      exact (congrArg _ (map_one _).symm).trans (G.evolution_scalar _ _ 1)
    rw [map_smul, h3 _ hm, smul_zero, map_zero, zero_tmul]

variable (hT : 0 < H + T) (hG : G.fields.Compatible) {W : Alg G.odd H}
  (hW : W ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet G.odd i p = y})
  (hp : Homogeneous G.odd (H + T + 1) W) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)
  (h : G.localClass F = G.localClass (δ.variation W))

include hS hW hp h

/-- **The interaction `δ W` has no terms with loops.** Let `δ` be an odd linear symmetry of the
pairing. Let `S` be a set of fields without pairings among themselves, and let `W` be a density in
these fields. If `F` is equal to `δ W` up to total derivatives and constants, eta of `F ⊗ r` is the
classical bracket of `F` with itself, in every dimension. -/
theorem eta_variation (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    (G.eta hT hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.selfBracket F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd (adjoin_wordSpan _ S hW) hp
  let Q := Σ m, Fin (w.input m).len × ν
  let c (q : Q) : ℂ := w.coeff q.1.val * replaceCoeff G.odd δ.matrix (w.input q.1) q.2
  let X (q : Q) : JetWord ν H := (w.input q.1).replace q.2
  -- a word with a nonzero coefficient has the right parity
  have h1 (q : {q // c q ≠ 0}) : (-1 : ℂ) ^ (degree G.odd (X q) + 0) = (-1) ^ (H + T) := by
    have h2 := degree_replace (w.input q.val.1) q.val.2
      (δ.odd _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul q.prop)))
    have h3 := G.degree_input w q.val.1
    rw [add_zero] at h3 ⊢
    rw [h2, h3, pow_succ, mul_neg_one, neg_neg]
  have h2 : G.present (fun q : {q // c q ≠ 0} => X q) (fun q => c q • r) =
      G.localClass F ⊗ₜ[ℂ] r := by
    rw [h, ← δ.present_replace w r]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun q hq => ?_)
      fun q => rfl
    have h3 : c q = 0 := by
      by_contra h4
      exact hq ⟨⟨q, h4⟩, rfl⟩
    exact (congrArg (fun z : ℂ => _ ⊗ₜ[ℂ] (z • r)) h3).trans (by rw [zero_smul, tmul_zero])
  -- eta does not depend on the loop parameter
  have h3 (P : Parameters R) (hr : r ∈ P.ideal) (he : P.parity r = r) :
      (G.eta hT hG P (G.coupling P hF hr he)).val =
        G.finiteEta hT 0 X (fun _ => 0) (fun q => c q • r) P.bound := by
    rw [G.eta_eq hT hG P _ (fun q : {q // c q ≠ 0} => X q) (fun _ => 0) (fun q => c q • r) P.nil h1
      (fun q => (P.ideal.restrictScalars ℂ).smul_mem (c q) hr)
        (fun q => (map_smul P.parity _ _).trans (by rw [he, pow_zero, one_smul])) h2,
      G.finiteEta_nonzero hT _ X c r]
    exact δ.finiteEta_replace hS hT w.input (fun m => w.good m.val) (fun m => w.coeff m.val) r _ _
  exact (h3 P hr he).trans ((h3 (P.withLoop 0) hr he).symm.trans
    (G.eta_classical_limit hT hG (P.withLoop 0) (zero_smul _ _) hF hr he))

include hT hG hF in
/-- **The interaction `δ W` defines a theory if and only if it solves the classical master
equation**, in every dimension. The hypotheses are those of `eta_variation`. -/
theorem consistent_iff : G.Consistent F ↔ G.selfBracket F = 0 := by
  refine ⟨fun h0 => h0.classical, fun h0 => ⟨hT, hG, hF, fun R _ _ P r hr he => Subtype.ext ?_⟩⟩
  rw [δ.eta_variation hS hT hG hW hp hF h P hr he, h0, zero_tmul, smul_zero]
  rfl

end OddSymmetry

end Symmetry

end PairingData

end Operator

end HTProof.Pairing
end
