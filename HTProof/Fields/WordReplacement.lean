module

public import HTProof.Fields.LetterReplacement
public import HTProof.Fields.WordPlaces
public import HTProof.Fields.WordSums

/-!
# Words with a replaced letter

Layer F of `SPEC.md`, for statement D22. An odd derivation which is linear in the letters,
`φ^i ↦ ∑_j d_(ij) φ^j`, maps a word to the sum of the words in which one letter is replaced by its
image, with the sign of the odd letters in front of it (`Operator.derivation_word`). Here
`y.replace q` is the word `y` in which the letter `q.1` has the new label `q.2`, and `replaceCoeff`
is its coefficient.

**The sum over one replaced letter in every word** (`JetWord.sum_replace`). Take a function of the
labels of all letters of `n+1` words, for example the value of a matching. Replace one letter in
each of the words, and take the sum over all choices of these letters and their new labels, with the
coefficients. This sum is zero under the following condition: the sum over one replacement at all
letters is zero, whenever one letter has been replaced in each of the words `1, …, n` and none in
the word `0`.

The proof. The part of the sum with the additional replacement in the word `0` is the sum over the
choices of one letter in every word. In the other part there are two replacements in one of the
words `1, …, n`. This part is zero, because the replacements of two letters anticommute
(`JetWord.replaceWord_twice`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct
open scoped Classical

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

/-- The sign for the odd letters of the words in front of the word `v`. -/
def signWords (odd : ν → Bool) (b : ∀ v, Fin (x v).len → ν) (v : Fin n) : ℂ :=
  ∏ u, ∏ k, if u < v ∧ odd (b u k) = true then -1 else 1

/-- The sign for the odd letters in front of the letter `i` of the word `v`. -/
theorem signBefore_place (odd : ν → Bool) (b : ∀ v, Fin (x v).len → ν) (v : Fin n)
    (i : Fin (x v).len) : signBefore odd (grouped (owner x)) (labelsOfWords x b) (place x v i) =
      signWords x odd b v * (-1) ^ oddBefore (odd ∘ b v) i := by
  have h1 : (-1 : ℂ) ^ oddBefore (odd ∘ b v) i = ∏ u, if u = v then
      ∏ k, if place x u k < place x v i ∧ odd (b u k) = true then -1 else 1 else 1 := by
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ v), oddBefore,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [(place_strict x v).lt_iff_lt, Function.comp_apply]
    by_cases h2 : k < i <;> cases h3 : odd (b v k) <;> simp [h2]
  rw [h1, signWords, ← Finset.prod_mul_distrib, signBefore, oddPlaces, Finset.prod_filter,
    prod_places]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [labelsOfWords_place, grouped, owner_place]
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
    replaceWord x odd d v M (labelsOfWords x (Function.update b v (x v).label)) =
      signWords x odd (Function.update b v (x v).label) v • ∑ q, replaceCoeff odd d (x v) q •
        M (labelsOfWords x (Function.update b v (Function.update (x v).label q.1 q.2))) := by
  simp only [replaceWord, LinearMap.sum_apply, Finset.sum_apply, replaceAt_apply,
    signBefore_place, labelsOfWords_place, labelsOfWords_update, Function.update_self,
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
      M (labelsOfWords x fun v => ((x v).replace (c v)).label) = 0 := by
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
  have h1 (c : ∀ v, Fin (x v).len × ν) :
      ∑ q, κ 0 q • M (labelsOfWords x (B (Function.update c 0 q))) =
      -∑ u ∈ Finset.univ.erase 0, replaceWord x odd d u M (labelsOfWords x (B' c)) := by
    have h3 (z : Fin (size x)) (hz : labelsOfWords x (B' c) z ∉ S) :
        owner x z ≠ 0 ∧ z = place x (owner x z) (c (owner x z)).1 := by
      obtain ⟨i, hi⟩ := place_surj x (rfl : owner x z = owner x z)
      generalize owner x z = v at i hi
      rw [← hi, labelsOfWords_place] at hz
      have hv : v ≠ 0 := fun h => by
        subst h
        exact hz (by simp only [B', Function.update_self, hx])
      refine ⟨hv, hi ▸ congrArg (place x v) (by_contra fun h => hz ?_)⟩
      simp only [B', B, Function.update_of_ne hv, Function.update_of_ne h, hx]
    have h4 : ∑ u, replaceWord x odd d u M (labelsOfWords x (B' c)) = 0 := by
      simp only [replaceWord, LinearMap.sum_apply, Finset.sum_apply]
      refine (sum_places x _).symm.trans (hM _ (fun z hz => by_contra fun h => (h3 z h).1 hz)
        fun y z hyz hy hz => (h3 y hy).2.trans ?_)
      rw [hyz]
      exact (h3 z hz).2.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), replaceWord_label,
      show signWords x odd _ 0 = 1 from Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun k _ =>
        ite_eq_right fun h => Fin.not_lt_zero u h.1, one_smul] at h4
    simp only [hB]
    exact eq_neg_of_add_eq_zero_left h4
  let T (u : Fin (n + 1)) (c : ∀ v, Fin (x v).len × ν) : E :=
    (∏ v ∈ Finset.univ.erase 0, κ v (c v)) • replaceWord x odd d u M (labelsOfWords x (B' c))
  have h3 (c : ∀ v, Fin (x v).len × ν) : ∑ q, (∏ v, κ v (Function.update c 0 q v)) •
      M (labelsOfWords x (B (Function.update c 0 q))) = -∑ u ∈ Finset.univ.erase 0, T u c := by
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

end Operator

end HTProof.Pairing
end
