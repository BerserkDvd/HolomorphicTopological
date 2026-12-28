module

public import HTProof.Analysis.Leibniz
public import HTProof.Analysis.Berezin
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The sign of a permuted product

Layer A of `SPEC.md`: no graph and no field appears here.

`prod_ofFn_comp_perm`: if the factors of an ordered product commute pairwise up to the sign
`(-1)^d`, a permutation `σ` of the order multiplies the product by `sign(σ)^d`.
`Grassmann.prod_mul_prod_comm`: two ordered products of vectors of a Grassmann algebra commute
up to `(-1)` to the product of their lengths.
-/

@[expose] public section

namespace HTProof

section Perm

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Swapping two adjacent factors which commute up to `ε` multiplies an ordered product
by `ε`. -/
theorem prod_ofFn_comp_swap_adjacent (ε : ℂ) :
    ∀ {k : ℕ} (b : Fin (k + 1) → A) (i : Fin k),
      b i.succ * b i.castSucc = ε • (b i.castSucc * b i.succ) →
      (List.ofFn (b ∘ Equiv.swap i.castSucc i.succ)).prod = ε • (List.ofFn b).prod := by
  intro k
  induction k with
  | zero => intro b i; exact i.elim0
  | succ k ih =>
    intro b i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro h
      have h0 : (Fin.castSucc (0 : Fin (k + 1)) : Fin (k + 2)) = 0 := rfl
      have h1 : ∀ j : Fin k, Equiv.swap (0 : Fin (k + 2)) (Fin.succ 0) j.succ.succ
          = j.succ.succ := fun j =>
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun hj => Fin.succ_ne_zero j (Fin.succ_injective _ hj))
      rw [h0] at h ⊢
      simp only [List.ofFn_succ, Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right,
        h1, List.prod_cons]
      rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]
    · intro h
      have hsw : ∀ j : Fin (k + 1),
          Equiv.swap (Fin.castSucc i'.succ) i'.succ.succ j.succ
            = (Equiv.swap i'.castSucc i'.succ j).succ := fun j =>
        show Equiv.swap (i'.castSucc).succ (i'.succ).succ j.succ = _ from
          (Fin.succ_injective _).swap_apply _ _ _
      have h0 : Equiv.swap (Fin.castSucc i'.succ) i'.succ.succ (0 : Fin (k + 2)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne
          (show (0 : Fin (k + 2)) ≠ (i'.castSucc).succ from (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      have htail : (fun j : Fin (k + 1) =>
          (b ∘ Equiv.swap (Fin.castSucc i'.succ) i'.succ.succ) j.succ)
          = (fun j => b j.succ) ∘ Equiv.swap i'.castSucc i'.succ := by
        funext j
        simp only [Function.comp, hsw]
      rw [List.ofFn_succ, htail, List.prod_cons, List.ofFn_succ (f := b), List.prod_cons,
        ih (fun j => b j.succ) i' h, Function.comp, h0, mul_smul_comm]

/-- If the factors of an ordered product commute pairwise up to the sign `(-1)^d`, a
permutation of the order multiplies the product by the `d`-th power of its sign. -/
theorem prod_ofFn_comp_perm (d : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ b : Fin m → A, (∀ e f, b e * b f = (-1 : ℂ) ^ d • (b f * b e)) →
      (List.ofFn (b ∘ σ)).prod
        = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ d • (List.ofFn b).prod := by
  cases m with
  | zero =>
    intro b _
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp
  | succ k =>
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hmem using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      intro b hb
      have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
      rw [prod_ofFn_comp_swap_adjacent ((-1 : ℂ) ^ d) b i (hb _ _), Equiv.Perm.sign_swap hne]
      simp
    | one =>
      intro b _
      simp
    | mul τ₁ τ₂ _ _ h₁ h₂ =>
      intro b hb
      have hcomp : b ∘ ⇑(τ₁ * τ₂) = (b ∘ τ₁) ∘ τ₂ := rfl
      rw [hcomp, h₂ (b ∘ τ₁) (fun e f => hb _ _), h₁ b hb, smul_smul, Equiv.Perm.sign_mul]
      push_cast
      rw [mul_pow, mul_comm]

end Perm

namespace Grassmann

variable {J : Type*}

/-- The grade involution multiplies an ordered product of `k` vectors by `(-1)^k`. -/
theorem involute_prod (l : List (J → ℂ)) :
    involute ((l.map (ExteriorAlgebra.ι ℂ)).prod)
      = (-1 : ℂ) ^ l.length • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h : involute (ExteriorAlgebra.ι ℂ v) = -ExteriorAlgebra.ι ℂ v :=
      CliffordAlgebra.involute_ι v
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [map_mul, ih, h, neg_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

/-- Two ordered products of vectors commute up to the sign `(-1)` to the product of their
lengths. -/
theorem prod_mul_prod_comm (l₁ l₂ : List (J → ℂ)) :
    (l₁.map (ExteriorAlgebra.ι ℂ)).prod * (l₂.map (ExteriorAlgebra.ι ℂ)).prod
      = (-1 : ℂ) ^ (l₁.length * l₂.length)
        • ((l₂.map (ExteriorAlgebra.ι ℂ)).prod * (l₁.map (ExteriorAlgebra.ι ℂ)).prod) := by
  induction l₁ with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, ι_mul, involute_prod, smul_mul_assoc,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_add]
    congr 2
    ring

/-- Berezin integration over a concatenation: the first list is integrated first. -/
theorem berezin_append (l₁ l₂ : List J) (a : Grassmann J) :
    berezin (l₁ ++ l₂) a = berezin l₂ (berezin l₁ a) := by
  induction l₁ generalizing a with
  | nil => simp [berezin]
  | cons i l ih =>
    simp only [List.cons_append, berezin, LinearMap.comp_apply]
    exact ih _

/-- Two Berezin integrations commute up to the sign `(-1)` to the product of the numbers of
generators. -/
theorem berezin_berezin_comm (l₁ l₂ : List J) (a : Grassmann J) :
    berezin l₁ (berezin l₂ a)
      = (-1 : ℂ) ^ (l₁.length * l₂.length) • berezin l₂ (berezin l₁ a) := by
  induction l₂ generalizing a with
  | nil => simp [berezin]
  | cons j l ih =>
    simp only [berezin, LinearMap.comp_apply, List.length_cons]
    rw [ih, berezin_contract, map_smul, smul_smul, ← pow_add]
    congr 2

/-- Berezin integration over blocks of `d` generators each: a permutation of the order of the
blocks multiplies it by the `d`-th power of the sign. -/
theorem berezin_flatMap_perm {n : ℕ} (d : ℕ) (blk : Fin n → List J)
    (hlen : ∀ v, (blk v).length = d) (π : Equiv.Perm (Fin n)) (a : Grassmann J) :
    berezin ((List.finRange n).flatMap fun v => blk (π v)) a
      = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ d
        • berezin ((List.finRange n).flatMap blk) a := by
  -- Berezin integration over a list of blocks as a product of endomorphisms, in reverse order
  have hprod : ∀ (c : Fin n → List J) (l : List (Fin n)),
      berezin (l.flatMap c) = ((l.map fun v => berezin (c v)).reverse).prod := by
    intro c l
    induction l with
    | nil => rfl
    | cons i l ih =>
      refine LinearMap.ext fun x => ?_
      rw [List.flatMap_cons, berezin_append, ih, List.map_cons, List.reverse_cons,
        List.prod_append, List.prod_singleton]
      rfl
  have hrev : ∀ c : Fin n → Module.End ℂ (Grassmann J),
      (((List.finRange n).map c).reverse).prod
        = (List.ofFn (c ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n)))).prod := by
    intro c
    rw [← List.map_reverse, List.finRange_reverse, List.map_map, List.ofFn_eq_map]
    rfl
  let B : Fin n → Module.End ℂ (Grassmann J) := fun v => berezin (blk v)
  have hcomm : ∀ e f, B e * B f = (-1 : ℂ) ^ d • (B f * B e) := by
    intro e f
    refine LinearMap.ext fun x => ?_
    have h := berezin_berezin_comm (blk e) (blk f) x
    rw [hlen, hlen] at h
    have hsign : (-1 : ℂ) ^ (d * d) = (-1) ^ d := by
      rcases Nat.even_or_odd d with hd | hd
      · rw [pow_mul, hd.neg_one_pow, one_pow]
      · rw [pow_mul, hd.neg_one_pow, hd.neg_one_pow]
    rw [hsign] at h
    exact h
  have h1 : berezin ((List.finRange n).flatMap fun v => blk (π v))
      = (List.ofFn (B ∘ ⇑(π * (Fin.revPerm : Equiv.Perm (Fin n))))).prod := by
    rw [hprod (fun v => blk (π v)), hrev]
    rfl
  have h2 : berezin ((List.finRange n).flatMap blk)
      = (List.ofFn (B ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n)))).prod := by
    rw [hprod blk, hrev]
  rw [h1, h2, prod_ofFn_comp_perm d (π * (Fin.revPerm : Equiv.Perm (Fin n))) B hcomm,
    prod_ofFn_comp_perm d (Fin.revPerm : Equiv.Perm (Fin n)) B hcomm, Equiv.Perm.sign_mul]
  simp only [LinearMap.smul_apply, Units.val_mul, Int.cast_mul, mul_pow, smul_smul]

end Grassmann

end HTProof
