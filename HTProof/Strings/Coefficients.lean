module

public import HTProof.Strings.Matrices

/-!
# Polynomials with given coefficients

A function `μ` of `r` indices defines the polynomial `∑ μ(J) a^{J 1} ⋯ a^{J r}` in variables which
are even or odd (`poly`). The product of two such polynomials has the product of the two functions as
coefficients (`poly_mul`). If two neighbouring indices are exchanged in `μ`, with the sign of the two
variables, the polynomial does not change (`poly_swap`).

If `μ` itself has this symmetry (`Graded`), the derivative of the polynomial is given by a function of
one index less (`pd_poly`). A contraction with a kernel which pairs even with odd variables is then
given by a sum over the last two indices (`contract_poly`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (Poly var par pd contract)
open Pairing.Operator (homogeneous_commute)
open scoped Classical

variable {ι : Type} (o : ι → Bool)

/-- The product of variables. -/
def mono {r : ℕ} (J : Fin r → ι) : Poly o := (List.ofFn fun s => var o (J s)).prod

theorem mono_zero (J : Fin 0 → ι) : mono o J = 1 := by simp [mono]

theorem mono_cons {r : ℕ} (e : ι) (J : Fin r → ι) :
    mono o (Fin.cons e J : Fin (r + 1) → ι) = var o e * mono o J := by
  simp [mono, List.ofFn_succ]

theorem mono_append {r₁ r₂ : ℕ} (J₁ : Fin r₁ → ι) (J₂ : Fin r₂ → ι) :
    mono o (Fin.append J₁ J₂) = mono o J₁ * mono o J₂ := by
  rw [mono, mono, mono, ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext s
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> simp

/-- Exchange two neighbours. -/
theorem mono_swap {r : ℕ} (s : Fin r) (J : Fin (r + 1) → ι) :
    mono o (J ∘ Equiv.swap s.castSucc s.succ) =
      (-1 : ℂ) ^ (par o (J s.castSucc) * par o (J s.succ)) • mono o J := by
  induction r with
  | zero => exact s.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun s => ?_) s
    · obtain ⟨a, J, rfl⟩ : ∃ a J', J = Fin.cons a J' := ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
      obtain ⟨b, J, rfl⟩ : ∃ b J', J = Fin.cons b J' := ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
      have h : (Fin.cons a (Fin.cons b J) : Fin (r + 1 + 1) → ι) ∘
          Equiv.swap (0 : Fin (r + 1)).castSucc (0 : Fin (r + 1)).succ =
            Fin.cons b (Fin.cons a J) := by
        funext x
        refine Fin.cases ?_ (fun x => ?_) x
        · rw [Function.comp_apply, Fin.castSucc_zero, Equiv.swap_apply_left]
          rfl
        · refine Fin.cases ?_ (fun x => ?_) x
          · rw [Function.comp_apply, Equiv.swap_apply_right]
            rfl
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
            · rfl
            · exact Fin.succ_ne_zero _
            · exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      rw [h, mono_cons, mono_cons, mono_cons, mono_cons, ← mul_assoc, ← mul_assoc,
        homogeneous_commute (Point.homogeneous_var o b) (Point.homogeneous_var o a), smul_mul_assoc,
        mul_comm (par o b)]
      rfl
    · have h : J ∘ Equiv.swap s.succ.castSucc s.succ.succ =
          Fin.cons (J 0) (Fin.tail J ∘ Equiv.swap s.castSucc s.succ) := by
        funext x
        refine Fin.cases ?_ (fun x => ?_) x
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
          · rfl
          · exact (Fin.succ_ne_zero s.castSucc).symm
          · exact (Fin.succ_ne_zero _).symm
        · exact congrArg J ((Fin.succ_injective (r + 1)).map_swap s.castSucc s.succ x).symm
      rw [h, mono_cons, ih, mul_smul_comm, ← mono_cons, Fin.cons_self_tail]
      rfl

variable [Fintype ι]

/-- The polynomial with the coefficients `μ`. -/
def poly {r : ℕ} (μ : (Fin r → ι) → ℂ) : Poly o := ∑ J, μ J • mono o J

theorem poly_zero (μ : (Fin 0 → ι) → ℂ) : poly o μ = μ Fin.elim0 • 1 := by
  rw [poly, Fintype.sum_unique, mono_zero]
  exact congrArg (μ · • 1) (Subsingleton.elim _ _)

theorem poly_const_mul {r : ℕ} (c : ℂ) (μ : (Fin r → ι) → ℂ) :
    (poly o fun J => c * μ J) = c • poly o μ := by
  simp only [poly, Finset.smul_sum, smul_smul]

theorem poly_cons {r : ℕ} (μ : (Fin (r + 1) → ι) → ℂ) :
    poly o μ = ∑ e, var o e * poly o fun J => μ (Fin.cons e J) := by
  rw [poly, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, ← mono_cons]
  rfl

/-- **The product** of two such polynomials. -/
theorem poly_mul {r₁ r₂ : ℕ} (μ₁ : (Fin r₁ → ι) → ℂ) (μ₂ : (Fin r₂ → ι) → ℂ) :
    poly o μ₁ * poly o μ₂ =
      poly o fun J : Fin (r₁ + r₂) → ι => μ₁ (J ∘ Fin.castAdd r₂) * μ₂ (J ∘ Fin.natAdd r₁) := by
  rw [poly, poly, poly, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv r₁ r₂).sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_mul_smul_comm, ← mono_append]
  refine congrArg₂ (· • ·) (congrArg₂ (· * ·) (congrArg μ₁ ?_) (congrArg μ₂ ?_)) rfl
  · exact funext fun s => (Fin.append_left J.1 J.2 s).symm
  · exact funext fun s => (Fin.append_right J.1 J.2 s).symm

/-- If two neighbouring indices are exchanged, with the sign of the two variables, the polynomial does
not change. -/
theorem poly_swap {r : ℕ} (s : Fin r) (μ : (Fin (r + 1) → ι) → ℂ) :
    (poly o fun J => (-1) ^ (par o (J s.castSucc) * par o (J s.succ)) *
      μ (J ∘ Equiv.swap s.castSucc s.succ)) = poly o μ := by
  rw [poly, poly, ← (Equiv.arrowCongr (Equiv.swap s.castSucc s.succ) (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h : (Equiv.arrowCongr (Equiv.swap s.castSucc s.succ) (Equiv.refl ι)) J =
      J ∘ Equiv.swap s.castSucc s.succ := rfl
  have h' : (J ∘ Equiv.swap s.castSucc s.succ) ∘ Equiv.swap s.castSucc s.succ = J :=
    funext fun x => congrArg J (DFunLike.congr_fun (Equiv.swap_swap _ _) x)
  rw [h, h', mono_swap, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, smul_smul, mul_right_comm, mul_comm (par o (J s.succ)), ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ## Symmetric coefficients -/

variable {o}

omit [Fintype ι] in
/-- The function changes by the sign of the two variables if two neighbouring indices are exchanged. -/
def Graded (o : ι → Bool) {r : ℕ} (μ : (Fin r → ι) → ℂ) : Prop :=
  match r, μ with
  | 0, _ => True
  | r + 1, μ => ∀ (s : Fin r) J, μ (J ∘ Equiv.swap s.castSucc s.succ) =
      (-1) ^ (par o (J s.castSucc) * par o (J s.succ)) * μ J

omit [Fintype ι] in
theorem Graded.cons {r : ℕ} {μ : (Fin (r + 1) → ι) → ℂ} (h : Graded o μ) (e : ι) :
    Graded o fun J : Fin r → ι => μ (Fin.cons e J) := by
  cases r with
  | zero => trivial
  | succ r =>
    intro s J
    refine Eq.trans (congrArg μ (funext fun x => ?_)) (h s.succ (Fin.cons e J))
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · rfl
      · exact (Fin.succ_ne_zero s.castSucc).symm
      · exact (Fin.succ_ne_zero _).symm
    · exact congrArg (Fin.cons e J : Fin (r + 1 + 1) → ι)
        ((Fin.succ_injective (r + 1)).map_swap s.castSucc s.succ x)

omit [Fintype ι] in
/-- Exchange the first two indices. -/
theorem Graded.first {r : ℕ} {μ : (Fin (r + 1 + 1) → ι) → ℂ} (h : Graded o μ) (a b : ι)
    (J : Fin r → ι) : μ (Fin.cons b (Fin.cons a J)) =
      (-1) ^ (par o a * par o b) * μ (Fin.cons a (Fin.cons b J)) := by
  refine Eq.trans (congrArg μ (funext fun x => ?_)) (h 0 (Fin.cons a (Fin.cons b J)))
  refine Fin.cases ?_ (fun x => ?_) x
  · rw [Function.comp_apply, Fin.castSucc_zero, Equiv.swap_apply_left]
    rfl
  · refine Fin.cases ?_ (fun x => ?_) x
    · rw [Function.comp_apply, Equiv.swap_apply_right]
      rfl
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · rfl
      · exact Fin.succ_ne_zero _
      · exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)

/-- **The derivative.** All indices contribute equally. -/
theorem pd_poly {r : ℕ} {μ : (Fin (r + 1) → ι) → ℂ} (h : Graded o μ) (e : ι) :
    pd o e (poly o μ) = ((r + 1 : ℕ) : ℂ) • poly o fun J => μ (Fin.cons e J) := by
  induction r with
  | zero =>
    have h₁ (i : ι) : pd o e (var o i * poly o fun J => μ (Fin.cons i J)) =
        if i = e then poly o fun J => μ (Fin.cons i J) else 0 := by
      rw [Point.pd_cons, poly_zero, map_smul, Point.pd_one, smul_zero, mul_zero, smul_zero, add_zero]
    rw [poly_cons, map_sum, Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ e), Nat.cast_one, one_smul]
  | succ r ih =>
    have h₁ (i : ι) : pd o e (var o i * poly o fun J => μ (Fin.cons i J)) =
        (if i = e then poly o fun J => μ (Fin.cons i J) else 0) +
          ((r + 1 : ℕ) : ℂ) • (var o i * poly o fun J => μ (Fin.cons e (Fin.cons i J))) := by
      rw [Point.pd_cons, ih (h.cons i), mul_smul_comm, smul_comm]
      refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
      rw [← mul_smul_comm, poly, poly, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
      rw [smul_smul, h.first i e J, mul_comm (par o e)]
    rw [poly_cons, map_sum, Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ e), ← Finset.smul_sum,
      ← poly_cons o fun J => μ (Fin.cons e J)]
    push_cast
    module

omit [Fintype ι] in
/-- Move the first index to the end. -/
theorem Graded.move {r : ℕ} {μ : (Fin (r + 1) → ι) → ℂ} (h : Graded o μ) (e : ι) (J : Fin r → ι) :
    μ (Fin.cons e J) = (-1) ^ (par o e * ∑ s, par o (J s)) * μ (Fin.snoc J e) := by
  induction r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_mul]
    refine congrArg μ (funext fun x => ?_)
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    rfl
  | succ r ih =>
    obtain ⟨a, J, rfl⟩ : ∃ a J', J = Fin.cons a J' := ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
    have h₁ : (Fin.snoc (Fin.cons a J : Fin (r + 1) → ι) e : Fin (r + 1 + 1) → ι) =
        Fin.cons a (Fin.snoc J e) := (Fin.cons_snoc_eq_snoc_cons a J e).symm
    rw [h.first a e J, ih (h.cons a), h₁, ← mul_assoc, ← pow_add, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    congr 2
    ring

/-- **The contraction.** For a kernel which pairs even with odd variables it is given by the sum over
the last two indices. -/
theorem contract_poly {r : ℕ} {μ : (Fin (r + 1 + 1) → ι) → ℂ} (h : Graded o μ) {K : ι → ι → ℂ}
    (hK : ∀ i j, K i j ≠ 0 → par o i + par o j = 1) :
    contract o K (poly o μ) = ((2 : ℂ)⁻¹ * ((r + 1 + 1 : ℕ) * (r + 1 : ℕ))) •
      poly o fun J => (-1) ^ (∑ s, par o (J s)) *
        ∑ e, ∑ f, K e f * μ (Fin.snoc (Fin.snoc J e : Fin (r + 1) → ι) f) := by
  have h₁ (e f : ι) (J : Fin r → ι) : K e f * μ (Fin.cons e (Fin.cons f J)) =
      (-1) ^ (∑ s, par o (J s)) * (K e f * μ (Fin.snoc (Fin.snoc J e : Fin (r + 1) → ι) f)) := by
    by_cases hef : K e f = 0
    · rw [hef]
      ring
    have hp := hK e f hef
    have h₂ : (Fin.snoc (Fin.cons f J : Fin (r + 1) → ι) e : Fin (r + 1 + 1) → ι) =
        Fin.cons f (Fin.snoc J e) := (Fin.cons_snoc_eq_snoc_cons f J e).symm
    have h₃ : ∑ s, par o ((Fin.snoc J e : Fin (r + 1) → ι) s) = (∑ s, par o (J s)) + par o e := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
    rw [h.move e, h₂, h.move f, h₃, ← mul_assoc ((-1 : ℂ) ^ _) ((-1 : ℂ) ^ _), ← pow_add,
      Fin.sum_univ_succ, Fin.cons_zero, mul_left_comm]
    simp only [Fin.cons_succ]
    congr 1
    -- the parity of the sign
    set p := ∑ s, par o (J s)
    rcases Nat.eq_zero_or_pos (par o e) with h0 | h0
    · rw [h0, show par o f = 1 by omega]
      ring
    · rw [show par o e = 1 by omega, show par o f = 0 by omega]
      ring
  have h₄ (e f : ι) : pd o f (pd o e (poly o μ)) = (((r + 1 + 1 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ)) •
      poly o fun J => μ (Fin.cons e (Fin.cons f J)) := by
    rw [pd_poly h e, map_smul, pd_poly (h.cons e) f, smul_smul]
  rw [Point.contract_apply, mul_smul]
  refine congrArg _ ?_
  simp only [h₄, smul_comm (K _ _), ← Finset.smul_sum]
  refine congrArg _ ?_
  simp only [poly, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [h₁, ← Finset.sum_smul, ← Finset.mul_sum]

end HTProof.Strings
