module

public import HTProof.Strings.Matrices
public import HTProof.Strings.Removal
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A polynomial in cyclic words is determined by its values on matrices

For section 8 of `SPEC.md`. If the values of `x` for the matrices of all sizes are
zero, then `x = 0` (`eq_of_value`). So there are no relations between the traces which hold for all
sizes, except for those in the definition of the algebra.

For the proof let `w` be a word with the first letter `i` and `k + 1` letters. Add `k + 1` indices
`0, …, k` to the index set `n`. Differentiate the value of `x` with respect to the entry `(k, 0)` of
the matrix `a^i`. In the new block keep only the entries `(p, q)` with `p < q`. No trace depends on
them, because a closed path would need an entry with `p ≥ q`. So the traces which have not been
differentiated are those for `n`, except that the empty word is shifted by `ħ (k + 1)`. In the
trace which has been differentiated a path from `0` to `k` remains. Its derivative along the other
letters of `w` is the number of rotations equal to `w` (`corner_along_product`). Therefore the value
of `remove w x` for `n` vanishes, up to the shift (`probe_value`). By induction on the number of
words in `x` all `remove w x` are zero, and `x` is a polynomial in the empty word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (Poly var par pd subst rename)
open Pairing.Operator (Homogeneous homogeneous_commute twist_homogeneous)
open scoped Classical

variable {I : Type} (odd : I → Bool)

/-! ## Maps between the polynomials in the entries -/

section Reindex

variable {n n' : Type} [Fintype n] [Fintype n'] (e : n ≃ n')

/-- A bijection of the index sets renames the entries. -/
def reindex : Entries odd n →ₐ[ℂ] Entries odd n' :=
  rename (fun x : I × n × n => (x.1, e x.2.1, e x.2.2)) fun _ => rfl

theorem reindex_product (w : List I) (p q : n) :
    reindex odd e (product (letters odd n) w p q) = product (letters odd n') w (e p) (e q) := by
  induction w generalizing p with
  | nil => simp [Matrix.one_apply, apply_ite (reindex odd e)]
  | cons i w ih =>
    rw [product_cons, product_cons, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, ih]
    exact congrArg (· * _) (Point.rename_var _ _ _)

theorem reindex_value (ħ : ℂ) (x : Str odd) :
    reindex odd e (value odd n ħ x) = value odd n' ħ x := by
  induction x using str_induction with
  | scalar z => simp only [AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons w x ih =>
    rw [map_mul, map_mul, map_mul, ih, value_word, value_word, map_smul]
    congr 2
    rw [trace, trace, Matrix.trace, Matrix.trace, map_sum, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ => reindex_product odd e w p p

end Reindex

variable (n : Type) (K : ℕ)

/-- The entries of a matrix with a new block which are kept. The new block becomes strictly upper
triangular. -/
def Kept : n ⊕ Fin K → n ⊕ Fin K → Prop
  | .inl _, .inl _ => True
  | .inr p, .inr q => p < q
  | _, _ => False

/-- Set the entries which are not kept to zero. -/
def triangular : Entries odd (n ⊕ Fin K) →ₐ[ℂ] Entries odd (n ⊕ Fin K) :=
  subst (fun e => if Kept n K e.2.1 e.2.2 then var _ e else 0) fun e => by
    split
    · exact Point.homogeneous_var _ e
    · exact .zero

/-- Set all entries outside the old block to zero. -/
def corner : Entries odd (n ⊕ Fin K) →ₐ[ℂ] Entries odd n :=
  subst (fun e => match e.2.1, e.2.2 with
    | .inl p, .inl q => var (entryOdd odd n) (e.1, p, q)
    | _, _ => 0) fun e => by
    obtain ⟨i, p | p, q | q⟩ := e
    · exact Point.homogeneous_var (entryOdd odd n) (i, p, q)
    all_goals exact .zero

/-- The entries of the old block. -/
def old : Entries odd n →ₐ[ℂ] Entries odd (n ⊕ Fin K) :=
  rename (fun x : I × n × n => (x.1, .inl x.2.1, .inl x.2.2)) fun _ => rfl

variable {n K}

theorem corner_old (x : Entries odd n) : corner odd n K (old odd n K x) = x := by
  refine Point.algHom_ext (f := (corner odd n K).comp (old odd n K)) (g := AlgHom.id ℂ _)
    (fun e => ?_) x
  rw [AlgHom.comp_apply, old, Point.rename_var, corner, Point.subst_var]
  rfl

theorem corner_triangular (x : Entries odd (n ⊕ Fin K)) :
    corner odd n K (triangular odd n K x) = corner odd n K x := by
  refine Point.algHom_ext (f := (corner odd n K).comp (triangular odd n K)) (g := corner odd n K)
    (fun e => ?_) x
  rw [AlgHom.comp_apply, triangular, Point.subst_var]
  obtain ⟨i, p | p, q | q⟩ := e
  · simp [Kept]
  · simp [Kept, corner, Point.subst_var]
  · simp [Kept, corner, Point.subst_var]
  · split
    · rfl
    · simp [corner, Point.subst_var]

theorem triangular_var (e : I × (n ⊕ Fin K) × (n ⊕ Fin K)) :
    triangular odd n K (var _ e) = if Kept n K e.2.1 e.2.2 then var _ e else 0 :=
  Point.subst_var _ _ _

theorem old_letters [Fintype n] (i : I) (p q : n) : old odd n K (letters odd n i p q) =
    var (entryOdd odd (n ⊕ Fin K)) (i, .inl p, .inl q) := by
  change old odd n K (var (entryOdd odd n) (i, p, q)) = _
  rw [old, Point.rename_var]

theorem old_homogeneous {k : ℕ} {x : Entries odd n} (hx : Homogeneous (entryOdd odd n) k x) :
    Homogeneous (entryOdd odd (n ⊕ Fin K)) k (old odd n K x) := Point.rename_homogeneous _ _ hx

section Derivatives

variable [Fintype I] [Fintype n]

theorem pd_old (i : I) (p : Fin K) (q : n ⊕ Fin K) (x : Entries odd n) :
    pd (entryOdd odd (n ⊕ Fin K)) (i, .inr p, q) (old odd n K x) = 0 :=
  Point.pd_rename_of_notMem _ _ (by rintro ⟨e, he⟩; simp [Prod.ext_iff] at he) x

theorem pd_triangular {e : I × (n ⊕ Fin K) × (n ⊕ Fin K)} (he : Kept n K e.2.1 e.2.2)
    (x : Entries odd (n ⊕ Fin K)) : pd (entryOdd odd (n ⊕ Fin K)) e (triangular odd n K x) =
      triangular odd n K (pd (entryOdd odd (n ⊕ Fin K)) e x) := by
  rw [triangular, Point.pd_subst, Finset.sum_eq_single e]
  · rw [ite_eq_left he, Point.pd_var, ite_eq_left rfl, one_mul]
  · intro f _ hf
    split
    · rw [Point.pd_var, ite_eq_right hf, zero_mul]
    · rw [map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ e) h

end Derivatives

/-! ## The values with a triangular block -/

variable [Fintype n]

theorem triangular_product (u : List I) :
    (∀ p q : n, triangular odd n K (product (letters odd (n ⊕ Fin K)) u (.inl p) (.inl q)) =
      old odd n K (product (letters odd n) u p q)) ∧
    (∀ (p : n) (q : Fin K),
      triangular odd n K (product (letters odd (n ⊕ Fin K)) u (.inl p) (.inr q)) = 0) ∧
    (∀ (p : Fin K) (q : n),
      triangular odd n K (product (letters odd (n ⊕ Fin K)) u (.inr p) (.inl q)) = 0) ∧
    ∀ p q : Fin K, q ≤ p → u ≠ [] →
      triangular odd n K (product (letters odd (n ⊕ Fin K)) u (.inr p) (.inr q)) = 0 := by
  induction u with
  | nil =>
    refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_, fun p q _ h => absurd rfl h⟩
    · simp [Matrix.one_apply, apply_ite (triangular odd n K), apply_ite (old odd n K)]
    · simp
    · simp
  | cons i u ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have hl (p r : n ⊕ Fin K) : triangular odd n K (letters odd (n ⊕ Fin K) i p r) =
        if Kept n K p r then var _ (i, p, r) else 0 := triangular_var odd (i, p, r)
    have e (p q : n ⊕ Fin K) :
        triangular odd n K (product (letters odd (n ⊕ Fin K)) (i :: u) p q) =
          ∑ r, (if Kept n K p r then var _ (i, p, r) else 0) *
            triangular odd n K (product (letters odd (n ⊕ Fin K)) u r q) := by
      rw [product_cons, Matrix.mul_apply, map_sum]
      simp only [map_mul, hl]
    refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_, fun p q hpq _ => ?_⟩
    · rw [e, Fintype.sum_sum_type, product_cons, Matrix.mul_apply, map_sum]
      simp only [h₁, h₃, mul_zero, Finset.sum_const_zero, add_zero, map_mul]
      refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ((ite_eq_left trivial).trans ?_)
      exact (old_letters odd i p r).symm
    · rw [e, Fintype.sum_sum_type]
      simp [h₂, Kept]
    · rw [e, Fintype.sum_sum_type]
      simp [h₃, Kept]
    · rw [e, Fintype.sum_sum_type]
      have h (r : Fin K) : (if Kept n K (.inr p) (.inr r) then
          var (entryOdd odd (n ⊕ Fin K)) (i, .inr p, .inr r) else 0) *
            triangular odd n K (product (letters odd (n ⊕ Fin K)) u (.inr r) (.inr q)) = 0 := by
        by_cases hr : p < r
        · have hq : q < r := lt_of_le_of_lt hpq hr
          by_cases hu : u = []
          · rw [hu, product_nil]
            simp [hq.ne']
          · rw [h₄ r q hq.le hu, mul_zero]
        · rw [ite_eq_right (show ¬Kept n K (.inr p) (.inr r) from hr), zero_mul]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun r _ => ?_)
        (Finset.sum_eq_zero fun r _ => h r)).trans (add_zero 0)
      rw [ite_eq_right (show ¬Kept n K (.inr p) (.inl r) from id), zero_mul]

/-- The traces do not depend on a strictly triangular block. -/
theorem triangular_trace (u : List I) : triangular odd n K (trace odd (n ⊕ Fin K) u) =
    old odd n K (trace odd n u) + if u = [] then (K : Entries odd (n ⊕ Fin K)) else 0 := by
  obtain ⟨h₁, -, -, h₄⟩ := triangular_product (n := n) (K := K) odd u
  rw [trace, Matrix.trace, map_sum, Fintype.sum_sum_type, trace, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, h₁]
  congr 1
  split
  · rename_i hu
    simp [hu]
  · rename_i hu
    exact Finset.sum_eq_zero fun p _ => h₄ p p le_rfl hu

theorem triangular_value (ħ : ℂ) (x : Str odd) :
    triangular odd n K (value odd (n ⊕ Fin K) ħ x) =
      old odd n K (value odd n ħ (shift odd (ħ * K) x)) := by
  induction x using str_induction with
  | scalar z => simp only [AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons u x ih =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih, value_word, map_smul, triangular_trace]
    congr 1
    by_cases hu : u = []
    · rw [ite_eq_left hu, hu, shift_empty, map_add, map_add, value_word, map_smul, smul_add,
        AlgHom.commutes, AlgHom.commutes, map_mul, map_natCast, ← Algebra.smul_def]
    · rw [ite_eq_right hu, add_zero, shift_word _ hu, value_word, map_smul]

/-! ## Derivatives along a path -/

/-- The derivatives with respect to the entries on the path with the vertices `q 0, q 1, …` whose
steps carry the letters of a word. -/
def along {m : Type} : (ℕ → m) → List I → Entries odd m →ₗ[ℂ] Entries odd m
  | _, [] => LinearMap.id
  | q, j :: w => along (fun s => q (s + 1)) w ∘ₗ pd (entryOdd odd m) (j, q 0, q 1)

omit [Fintype n] in
theorem along_cons {m : Type} (q : ℕ → m) (j : I) (w : List I) (x : Entries odd m) :
    along odd q (j :: w) x =
      along odd (fun s => q (s + 1)) w (pd (entryOdd odd m) (j, q 0, q 1) x) := rfl

omit [Fintype n] in
/-- A variable of the new block which does not begin at a vertex of the path is not removed. -/
theorem corner_along_var (w : List I) (q : ℕ → n ⊕ Fin K) {e : I × (n ⊕ Fin K) × (n ⊕ Fin K)}
    (he : corner odd n K (var _ e) = 0) (hq : ∀ s < w.length, q s ≠ e.2.1)
    (x : Entries odd (n ⊕ Fin K)) : corner odd n K (along odd q w (var _ e * x)) = 0 := by
  induction w generalizing q x with
  | nil => rw [along, LinearMap.id_apply, map_mul, he, zero_mul]
  | cons j w ih =>
    have h : e ≠ (j, q 0, q 1) := fun h => hq 0 (by simp) (by rw [h])
    rw [along_cons, Point.pd_cons, ite_eq_right h, zero_add, map_smul, map_smul,
      ih _ fun s hs => hq (s + 1) (by simpa using hs), smul_zero]

omit [Fintype n] in
theorem corner_new (i : I) (p : Fin K) (q : n ⊕ Fin K) :
    corner odd n K (var _ (i, .inr p, q)) = 0 := by
  rw [corner, Point.subst_var]

/-- The derivatives along a path in the new block detect the word of its letters. -/
theorem corner_along_product (w : List I) (q : ℕ → n ⊕ Fin K)
    (hq : ∀ s ≤ w.length, ∃ p, q s = .inr p) (hd : ∀ s t, s < t → t < w.length → q s ≠ q t)
    (u : List I) : corner odd n K (along odd q w
      (product (letters odd (n ⊕ Fin K)) u (q 0) (q w.length))) = if u = w then 1 else 0 := by
  induction w generalizing q u with
  | nil =>
    obtain ⟨p, hp⟩ := hq 0 le_rfl
    rw [along, LinearMap.id_apply, List.length_nil, hp]
    cases u with
    | nil => simp
    | cons i u =>
      rw [product_cons, Matrix.mul_apply, map_sum, ite_eq_right (List.cons_ne_nil i u)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_mul]
      exact (congrArg (· * _) (corner_new odd i p r)).trans (zero_mul _)
  | cons j w ih =>
    obtain ⟨p, hp⟩ := hq 0 (Nat.zero_le _)
    rw [along_cons, List.length_cons]
    cases u with
    | nil =>
      have h : pd (entryOdd odd (n ⊕ Fin K)) (j, q 0, q 1)
          (product (letters odd (n ⊕ Fin K)) [] (q 0) (q (w.length + 1))) = 0 := by
        rw [product_nil]
        by_cases he : q 0 = q (w.length + 1) <;> simp [Matrix.one_apply, he, Point.pd_one]
      rw [h, map_zero, map_zero, ite_eq_right (List.cons_ne_nil j w).symm]
    | cons i u =>
      have h (r : n ⊕ Fin K) : corner odd n K (along odd (fun s => q (s + 1)) w
          (pd (entryOdd odd (n ⊕ Fin K)) (j, q 0, q 1) (letters odd (n ⊕ Fin K) i (q 0) r *
            product (letters odd (n ⊕ Fin K)) u r (q (w.length + 1))))) =
          if i = j ∧ r = q 1 then corner odd n K (along odd (fun s => q (s + 1)) w
            (product (letters odd (n ⊕ Fin K)) u (q 1) (q (w.length + 1)))) else 0 := by
        have h₁ := Point.pd_cons (entryOdd odd (n ⊕ Fin K)) (j, q 0, q 1) (i, q 0, r)
          (product (letters odd (n ⊕ Fin K)) u r (q (w.length + 1)))
        have h₂ := corner_along_var odd w (fun s => q (s + 1)) (e := (i, q 0, r))
          (by rw [hp]; exact corner_new odd i p r)
          (fun s hs => (hd 0 (s + 1) s.succ_pos (by simpa using hs)).symm)
          (pd (entryOdd odd (n ⊕ Fin K)) (j, q 0, q 1)
            (product (letters odd (n ⊕ Fin K)) u r (q (w.length + 1))))
        refine (congrArg (fun x => corner odd n K (along odd (fun s => q (s + 1)) w x)) h₁).trans ?_
        rw [map_add, map_add, map_smul, map_smul, h₂, smul_zero, add_zero]
        by_cases hij : i = j ∧ r = q 1
        · rw [ite_eq_left hij, ite_eq_left (by rw [hij.1, hij.2]), hij.2]
        · rw [ite_eq_right hij, ite_eq_right fun h => hij ?_, map_zero, map_zero]
          simp only [Prod.mk.injEq, true_and] at h
          exact h
      rw [product_cons, Matrix.mul_apply, map_sum, map_sum, map_sum]
      simp only [h]
      have h' := ih (fun s => q (s + 1)) (fun s hs => hq (s + 1) (by simpa using hs))
        (fun s t hst ht => hd (s + 1) (t + 1) (by omega) (by simpa using ht)) u
      by_cases hij : i = j
      · simp only [hij, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [h']
        simp
      · simp [hij]

section Probe

variable [Fintype I]

theorem along_old_mul (w : List I) (q : ℕ → n ⊕ Fin K) (hq : ∀ s < w.length, ∃ p, q s = .inr p)
    {k : ℕ} {g : Entries odd n} (hg : Homogeneous (entryOdd odd n) k g)
    (x : Entries odd (n ⊕ Fin K)) : along odd q w (old odd n K g * x) =
      (-1 : ℂ) ^ (deg odd w * k) • (old odd n K g * along odd q w x) := by
  induction w generalizing q x with
  | nil => simp [along]
  | cons j w ih =>
    obtain ⟨p, hp⟩ := hq 0 (by simp)
    rw [along_cons, along_cons, Point.pd_mul_homogeneous _ (old_homogeneous odd hg), hp, pd_old,
      zero_mul, zero_add, map_smul, ih _ fun s hs => hq (s + 1) (by simpa using hs), smul_smul,
      ← pow_add, deg_cons, add_mul]

theorem along_mul_old (w : List I) (q : ℕ → n ⊕ Fin K) (hq : ∀ s < w.length, ∃ p, q s = .inr p)
    (g : Entries odd n) (x : Entries odd (n ⊕ Fin K)) :
    along odd q w (x * old odd n K g) = along odd q w x * old odd n K g := by
  induction w generalizing q x with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨p, hp⟩ := hq 0 (by simp)
    rw [along_cons, along_cons, Point.pd_mul, hp, pd_old, mul_zero, add_zero,
      ih _ fun s hs => hq (s + 1) (by simpa using hs)]

theorem along_triangular (w : List I) (q : ℕ → n ⊕ Fin K)
    (hq : ∀ s < w.length, Kept n K (q s) (q (s + 1))) (x : Entries odd (n ⊕ Fin K)) :
    along odd q w (triangular odd n K x) = triangular odd n K (along odd q w x) := by
  induction w generalizing q x with
  | nil => rfl
  | cons j w ih =>
    rw [along_cons, along_cons, pd_triangular odd (hq 0 (by simp)),
      ih _ fun s hs => hq (s + 1) (by simpa using hs)]

/-- The vertices of the new block, in their order. -/
def vertex (n : Type) (k s : ℕ) : n ⊕ Fin (k + 1) := .inr (Fin.ofNat (k + 1) s)

omit [Fintype n] in
theorem vertex_ne {k s t : ℕ} (hst : s < t) (ht : t ≤ k) : vertex n k s ≠ vertex n k t := by
  intro h
  have h' := congrArg Fin.val (Sum.inr.inj h)
  simp only [Fin.val_ofNat] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega

omit [Fintype n] in
theorem vertex_kept {k s : ℕ} (hs : s < k) :
    Kept n (k + 1) (vertex n k s) (vertex n k (s + 1)) := by
  change (Fin.ofNat (k + 1) s) < Fin.ofNat (k + 1) (s + 1)
  rw [Fin.lt_def, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact s.lt_succ_self

/-- For a word with the first letter `i` and the other letters `w`: differentiate with respect to
the entry of `a^i` which closes the path in the new block, make this block triangular, differentiate
along the path with the letters of `w`, and restrict to the old block. -/
def probe (i : I) (w : List I) : Entries odd (n ⊕ Fin (w.length + 1)) →ₗ[ℂ] Entries odd n :=
  (corner odd n (w.length + 1)).toLinearMap ∘ₗ along odd (vertex n w.length) w ∘ₗ
    (triangular odd n (w.length + 1)).toLinearMap ∘ₗ
      pd (entryOdd odd (n ⊕ Fin (w.length + 1)))
        (i, vertex n w.length w.length, vertex n w.length 0)

/-- The probe of a trace is the number of rotations which are equal to the given word. -/
theorem probe_trace (i : I) (w u : List I) :
    probe (n := n) odd i w (trace odd (n ⊕ Fin (w.length + 1)) u) =
      algebraMap ℂ _ (count odd (i :: w) u) := by
  let T : Entries odd (n ⊕ Fin (w.length + 1)) →ₗ[ℂ] Entries odd n :=
    (corner odd n (w.length + 1)).toLinearMap ∘ₗ along odd (vertex n w.length) w ∘ₗ
      (triangular odd n (w.length + 1)).toLinearMap
  have h₁ : probe (n := n) odd i w (trace odd (n ⊕ Fin (w.length + 1)) u) =
      T (around odd (openAt odd (i, vertex n w.length w.length, vertex n w.length 0)) u) := by
    rw [← pd_trace]
    rfl
  have h₂ := around_map odd (Algebra.linearMap ℂ (Entries odd n))
    (fun a => if a = i :: w then (1 : ℂ) else 0) u
  rw [h₁, ← around_map, count, ← Algebra.linearMap_apply, ← h₂]
  refine congrArg (around odd · u) (funext fun a => ?_)
  rw [Function.comp_apply, Function.comp_apply]
  cases a with
  | nil => simp [openAt]
  | cons j a =>
    have h : T (product (letters odd (n ⊕ Fin (w.length + 1))) a (vertex n w.length 0)
        (vertex n w.length w.length)) = if a = w then 1 else 0 := by
      change corner odd n (w.length + 1) (along odd (vertex n w.length) w
        (triangular odd n (w.length + 1) _)) = _
      refine (congrArg (corner odd n (w.length + 1)) (along_triangular odd w (vertex n w.length)
        (fun s hs => vertex_kept hs) _)).trans ((corner_triangular odd _).trans ?_)
      exact corner_along_product odd w _ (fun s _ => ⟨_, rfl⟩)
        (fun s t hst ht => vertex_ne hst ht.le) a
    rw [openAt]
    by_cases hj : j = i
    · rw [ite_eq_left hj, h, hj]
      by_cases ha : a = w <;> simp [ha]
    · rw [ite_eq_right hj, map_zero]
      simp [hj]

/-- **The probe of the value of `x` is the value of `remove w x`**, with a shift of the empty word
by the size of the new block. -/
theorem probe_value (ħ : ℂ) (i : I) (w : List I) (x : Str odd) :
    probe odd i w (value odd (n ⊕ Fin (w.length + 1)) ħ x) =
      ħ • value odd n ħ (shift odd (ħ * (w.length + 1 : ℕ)) (remove odd (i :: w) x)) := by
  induction x using str_induction with
  | scalar z =>
    rw [AlgHom.commutes, remove_scalar, map_zero, map_zero, smul_zero, probe]
    simp only [LinearMap.comp_apply, Point.pd_scalar, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | cons u x ih =>
    -- the notation: the new index set, the entry which closes the path, and the values
    let m := n ⊕ Fin (w.length + 1)
    let e : I × m × m := (i, vertex n w.length w.length, vertex n w.length 0)
    let c : ℂ := ħ * (w.length + 1 : ℕ)
    let D : Entries odd m →ₗ[ℂ] Entries odd m := along odd (vertex n w.length) w
    have hq : ∀ s < w.length, ∃ p, vertex n w.length s = .inr p := fun s _ => ⟨_, rfl⟩
    have hg : Homogeneous (entryOdd odd n) (deg odd u)
        (value odd n ħ (shift odd c (word odd u))) := by
      by_cases hu : u = []
      · rw [hu, shift_empty, map_add, value_empty, AlgHom.commutes, ← map_add]
        exact Pairing.Operator.homogeneous_scalar _ _
      · rw [shift_word _ hu, value_word]
        exact (trace_hom odd n u).smul ħ
    have h₁ : corner odd n (w.length + 1) (D (triangular odd n (w.length + 1)
        (pd (entryOdd odd m) e (ħ • trace odd m u)))) =
          algebraMap ℂ _ (ħ * count odd (i :: w) u) := by
      rw [map_smul, map_smul, map_smul, map_smul, map_mul, ← Algebra.smul_def]
      exact congrArg (ħ • ·) (probe_trace (n := n) odd i w u)
    have h₂ := triangular_value (n := n) (K := w.length + 1) odd ħ x
    have h₃ := triangular_value (n := n) (K := w.length + 1) odd ħ (word odd u)
    rw [value_word] at h₃
    have h₄ : pd (entryOdd odd m) e (value odd m ħ (word odd u * x)) =
        pd (entryOdd odd m) e (ħ • trace odd m u) * value odd m ħ x +
          (-1 : ℂ) ^ (par odd i * deg odd u) •
            (ħ • trace odd m u * pd (entryOdd odd m) e (value odd m ħ x)) := by
      rw [map_mul, value_word]
      exact Point.pd_mul_homogeneous e ((trace_hom odd m u).smul ħ) _
    have h₅ (A B : Entries odd m) (s : ℂ) : corner odd n (w.length + 1) (D (triangular odd n
        (w.length + 1) (A * value odd m ħ x + s • (ħ • trace odd m u * B)))) =
          corner odd n (w.length + 1) (D (triangular odd n (w.length + 1) A)) *
              value odd n ħ (shift odd c x) +
            (s * (-1 : ℂ) ^ (deg odd w * deg odd u)) • (value odd n ħ (shift odd c (word odd u)) *
              corner odd n (w.length + 1) (D (triangular odd n (w.length + 1) B))) := by
      rw [map_add, map_mul, map_smul, map_mul, h₂, h₃, map_add, map_smul, along_mul_old odd w _ hq,
        along_old_mul odd w _ hq hg, map_add, map_mul, map_smul, map_smul, map_mul, corner_old,
        corner_old, smul_smul]
    have h₆ : corner odd n (w.length + 1) (D (triangular odd n (w.length + 1)
        (pd (entryOdd odd m) e (value odd m ħ x)))) =
          ħ • value odd n ħ (shift odd c (remove odd (i :: w) x)) := ih
    change corner odd n (w.length + 1) (D (triangular odd n (w.length + 1)
      (pd (entryOdd odd m) e (value odd m ħ (word odd u * x))))) =
        ħ • value odd n ħ (shift odd c (remove odd (i :: w) (word odd u * x)))
    rw [h₄, h₅, h₁, h₆, remove_cons, ← Algebra.smul_def]
    simp only [map_add, map_smul, map_mul, smul_add, smul_smul, mul_smul_comm, deg_cons, add_mul,
      pow_add]
    refine congrArg₂ (· + ·) rfl (congrArg (· • _) ?_)
    ring

end Probe

/-! ## The values determine the element -/

variable [Fintype I] {odd} {ħ : ℂ}

omit [Fintype n] in
/-- **An element is determined by its values for the matrices of all sizes.**
Here `ħ` is any number other than zero. -/
theorem eq_of_value (hħ : ħ ≠ 0) {x y : Str odd}
    (h : ∀ n : ℕ, value odd (Fin n) ħ x = value odd (Fin n) ħ y) : x = y := by
  suffices key : ∀ b, ∀ x ∈ low odd b, (∀ n : ℕ, value odd (Fin n) ħ x = 0) → x = 0 by
    obtain ⟨b, hb⟩ := exists_low (x - y)
    exact sub_eq_zero.mp (key b _ hb fun n => by rw [map_sub, h, sub_self])
  clear h
  intro b
  induction b with
  | zero =>
    rintro _ ⟨p, rfl⟩ h
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p ?_
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ħ * n)
        (fun n m hnm => Nat.cast_injective (mul_left_cancel₀ hħ hnm)) fun n => ?_
      have hn := h n
      rw [AlgHom.toLinearMap_apply, ← Polynomial.aeval_algHom_apply, value_empty, Fintype.card_fin,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hn
      have hc := congrArg (Pairing.Operator.constant (entryOdd odd (Fin n)) 0) hn
      rw [AlgHom.commutes, map_zero] at hc
      simpa using hc
    rw [hp, map_zero]
  | succ b ih =>
    intro x hx h
    have h₀ (m : Type) [Fintype m] : value odd m ħ x = 0 := by
      rw [← reindex_value odd (Fintype.equivFin m).symm, h, map_zero]
    refine ih x (mem_low_of_remove hx fun i w => ?_) h
    refine shift_injective (ħ * (w.length + 1 : ℕ)) ?_
    rw [map_zero]
    refine ih _ (shift_low _ (remove_low _ hx)) fun n => ?_
    have hp := probe_value (n := Fin n) odd ħ i w x
    rw [h₀, map_zero] at hp
    exact (smul_eq_zero.mp hp.symm).resolve_left hħ

end HTProof.Strings
end
