module

public import HTProof.Fields.BracketOutput
public import HTProof.Fields.GradedProduct
public import HTProof.Strings.ClosedWords

/-!
# Cyclic words in the letters of a field theory

Layer F, for section 8 of `SPEC.md`. The letters are the fields `φ_i` and their holomorphic derivatives `∂^n φ_i`, that
is, the pairs `(i, n) : Jet ι H`. The algebra `Words odd H` of cyclic words in these letters is `Strings.Str`. The
derivation `derivative a` replaces each letter of a word in turn by its derivative `∂_a`.

* `traces i π` maps a polynomial in the derivatives of the letters `φ_(i 1), …, φ_(i k)` to the product of the words
  along the cycles of the permutation `π` of these letters. The sum of the derivatives of all letters becomes the total
  derivative (`traces_total`).
* If the letters are written in another order, `traces` changes by the sign of Koszul (`traces_renumber`).
* `Classes odd H` is the quotient of the algebra by the total derivatives, and `traceClass i π` is the map to it.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator MvPolynomial
open scoped Classical

/-! ## Words along a permutation -/

section Cuts

variable {I M : Type} [AddCommGroup M]

theorem cuts_append (F : List I → I → List I → M) (u v : List I) : cuts F (u ++ v) =
    cuts (fun x j y => F x j (y ++ v)) u + cuts (fun x j y => F (u ++ x) j y) v := by
  induction u generalizing F with
  | nil => simp
  | cons i u ih =>
    rw [List.cons_append, cuts_cons, cuts_cons, ih, add_assoc]
    rfl

end Cuts

variable {ι : Type} (odd : ι → Bool) (H : ℕ)

/-- A letter `∂^n φ_i` has the parity of the field `φ_i`. -/
abbrev letterOdd : Jet ι H → Bool := fun j => odd j.1

/-- **The algebra of the cyclic words** in the letters `∂^n φ_i`: polynomials in one variable for every cyclic word,
up to the signs of Koszul. -/
abbrev Words := Str (letterOdd odd H)

variable {H}

/-- The derivative of a letter in the direction `a`. -/
def stepLetter (a : Fin H) (j : Jet ι H) : Jet ι H := (j.1, j.2 + Pi.single a 1)

/-- The sum over the letters of a word, in which one letter after the other is replaced by its derivative. -/
def derivedWord (a : Fin H) (w : List (Jet ι H)) : Words odd H :=
  cuts (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) w

variable {odd}

theorem deg_step (a : Fin H) (x : List (Jet ι H)) (j : Jet ι H) (y : List (Jet ι H)) :
    deg (letterOdd odd H) (x ++ stepLetter a j :: y) = deg (letterOdd odd H) (x ++ j :: y) := by
  simp only [deg_append, deg_cons]
  rfl

theorem derivedWord_hom (a : Fin H) (w : List (Jet ι H)) :
    Hom (letterOdd odd H) (deg (letterOdd odd H) w + 0) (derivedWord odd a w) :=
  cuts_hom _ fun x j y hw => by
    rw [hw, ← deg_step a, add_zero]
    exact Hom.word _

theorem derivedWord_cyclic (a : Fin H) : IsCyclic (letterOdd odd H) (derivedWord odd a) := by
  refine isCyclic_iff.mpr fun i u => ?_
  have h (w : List (Jet ι H)) := isCyclic_iff.mp (word_cyclic (letterOdd odd H)) i w
  rw [derivedWord, derivedWord, cuts_cons, cuts_append, smul_add, add_comm]
  congr 1
  · rw [← cuts_smul]
    refine cuts_congr fun x j y hw => ?_
    have h₁ := h (x ++ stepLetter a j :: y)
    rw [deg_step a, ← hw, List.append_assoc, List.cons_append] at h₁
    exact h₁
  · rw [cuts_cons, cuts_nil, add_zero, List.append_nil]
    exact isCyclic_iff.mp (word_cyclic (letterOdd odd H)) (stepLetter a i) u

variable (odd) in
/-- **The total derivative** `∂_a` on the algebra of cyclic words. It is a derivation (`derivative_mul`). -/
def derivative (a : Fin H) : Words odd H →ₗ[ℂ] Words odd H :=
  deriv 0 (derivedWord odd a) (derivedWord_hom a) (derivedWord_cyclic a)

theorem derivative_word (a : Fin H) (w : List (Jet ι H)) :
    derivative odd a (word _ w) = derivedWord odd a w := deriv_word _ _ _ _ _

theorem derivative_scalar (a : Fin H) (z : ℂ) : derivative odd a (algebraMap ℂ _ z) = 0 := deriv_scalar _ _ _ _ _

theorem twist_zero (x : Words odd H) : twist (letterOdd odd H) 0 x = x := by
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes]
  | add x y hx hy => rw [map_add, hx, hy]
  | cons w x ih => rw [map_mul, ih, twist_word, zero_mul, pow_zero, one_smul]

theorem derivative_mul (a : Fin H) (x y : Words odd H) :
    derivative odd a (x * y) = derivative odd a x * y + x * derivative odd a y := by
  rw [derivative, deriv_mul, twist_zero]

/-- The derivative of a product of words along the cycles of a permutation is the sum over all letters. -/
theorem derivative_cycleProduct (a : Fin H) {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List (Jet ι H)) :
    derivative odd a (cycleProduct _ π w) = ∑ s, cuts (fun x j y =>
      cycleProduct (letterOdd odd H) π (Function.update w s (x ++ stepLetter a j :: y))) (w s) := by
  induction r with
  | zero =>
    rw [cycleProduct, Finset.univ_eq_empty, Finset.sum_empty, ← map_one (algebraMap ℂ (Words odd H)),
      derivative_scalar]
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, derivative_mul, derivative_word, ih, Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · have h := cuts_map (LinearMap.mulRight ℂ (cycleProduct (letterOdd odd H) e (Fin.tail w)))
          (fun x j y => word (letterOdd odd H) (x ++ stepLetter a j :: y)) (w 0)
        refine h.trans (cuts_congr fun x j y _ => ?_)
        rw [cycleProduct_fixed, Function.update_self, Fin.tail_update_zero]
        rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        have h := cuts_map (LinearMap.mulLeft ℂ (word (letterOdd odd H) (w 0))) (fun x j y =>
          cycleProduct (letterOdd odd H) e (Function.update (Fin.tail w) t (x ++ stepLetter a j :: y))) (Fin.tail w t)
        refine h.trans (cuts_congr fun x j y _ => ?_)
        rw [cycleProduct_fixed, Function.update_of_ne (Fin.succ_ne_zero t).symm, Fin.tail_update_succ]
        rfl
    · let s := e.symm u
      let W := Function.update (Fin.tail w) s (Fin.tail w s ++ w 0)
      have hs : W s = Fin.tail w s ++ w 0 := Function.update_self s (Fin.tail w s ++ w 0) (Fin.tail w)
      have hW {t : Fin r} (ht : t ≠ s) : W t = Fin.tail w t := Function.update_of_ne ht _ _
      let z : ℂ := (-1) ^ (deg (letterOdd odd H) (w 0) * ∑ x with x ≤ s, deg (letterOdd odd H) (Fin.tail w x))
      -- the terms in which a letter of the word `t` is differentiated
      have h1 (t : Fin r) (x : List (Jet ι H)) (j : Jet ι H) (y : List (Jet ι H)) (hw : w t.succ = x ++ j :: y) :
          cycleProduct (letterOdd odd H) (Perm.decomposeFin.symm (u.succ, e))
            (Function.update w t.succ (x ++ stepLetter a j :: y)) = z • cycleProduct (letterOdd odd H) e
              (Function.update W t (x ++ stepLetter a j :: y ++ if t = s then w 0 else [])) := by
        rw [cycleProduct_succ, Function.update_of_ne (Fin.succ_ne_zero t).symm, Fin.tail_update_succ]
        have h2 (v : Fin r) : deg (letterOdd odd H) (Function.update (Fin.tail w) t (x ++ stepLetter a j :: y) v) =
            deg (letterOdd odd H) (Fin.tail w v) := by
          by_cases hv : v = t
          · subst hv
            rw [Function.update_self, deg_step, ← hw]
            rfl
          · rw [Function.update_of_ne hv]
        rw [Finset.sum_congr rfl fun v _ => h2 v]
        congr 2
        funext v
        by_cases hv : v = s
        · by_cases ht : t = s
          · subst hv
            subst ht
            rw [Function.update_self, Function.update_self, Function.update_self, ite_eq_left rfl]
          · subst hv
            rw [Function.update_self, Function.update_of_ne (Ne.symm ht), Function.update_of_ne (Ne.symm ht)]
            exact hs.symm
        · rw [Function.update_of_ne hv]
          by_cases ht : v = t
          · subst ht
            rw [Function.update_self, Function.update_self, ite_eq_right hv, List.append_nil]
          · rw [Function.update_of_ne ht, Function.update_of_ne ht]
            exact (hW hv).symm
      have h3 (x : List (Jet ι H)) (j : Jet ι H) (y : List (Jet ι H)) (hw : w 0 = x ++ j :: y) :
          cycleProduct (letterOdd odd H) (Perm.decomposeFin.symm (u.succ, e))
            (Function.update w 0 (x ++ stepLetter a j :: y)) = z • cycleProduct (letterOdd odd H) e
              (Function.update W s (Fin.tail w s ++ x ++ stepLetter a j :: y)) := by
        rw [cycleProduct_succ, Function.update_self, Fin.tail_update_zero, deg_step, ← hw, Function.update_idem,
          List.append_assoc]
      let A (t : Fin r) : Words odd H := cuts (fun x j y =>
        cycleProduct (letterOdd odd H) e (Function.update W t (x ++ stepLetter a j :: y))) (W t)
      let B (t : Fin (r + 1)) : Words odd H := cuts (fun x j y =>
        cycleProduct (letterOdd odd H) (Perm.decomposeFin.symm (u.succ, e))
          (Function.update w t (x ++ stepLetter a j :: y))) (w t)
      rw [cycleProduct_succ, map_smul, ih, Fin.sum_univ_succ]
      change z • ∑ t, A t = B 0 + ∑ t : Fin r, B t.succ
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ (fun t => z • A t) (Finset.mem_univ s),
        ← Finset.add_sum_erase _ (fun t : Fin r => B t.succ) (Finset.mem_univ s), ← add_assoc]
      congr 1
      · dsimp only [A, B]
        rw [hs, cuts_append, smul_add, ← cuts_smul, ← cuts_smul, add_comm]
        congr 1
        · exact cuts_congr fun x j y hw => (h3 x j y hw).symm
        · refine cuts_congr fun x j y hw => ((h1 s x j y hw).trans ?_).symm
          rw [ite_eq_left rfl, List.append_assoc, List.cons_append]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have ht := (Finset.mem_erase.mp ht).1
        dsimp only [A, B]
        rw [hW ht, ← cuts_smul]
        refine cuts_congr fun x j y hw => ((h1 t x j y hw).trans ?_).symm
        rw [ite_eq_right ht, List.append_nil]

/-! ## Polynomials in the derivatives -/

section Traces

variable {k k' : ℕ} (i : Fin k → ι) (π : Perm (Fin k))

/-- The product of the words along the cycles of `π`, for given derivatives of the letters. -/
def traceMonomial (p : Fin k × Fin H →₀ ℕ) : Words odd H :=
  cycleProduct (letterOdd odd H) π fun s => [(i s, fun a => p (s, a))]

variable (odd H) in
/-- **The words along the cycles of a permutation** `π` of the letters `φ_(i 1), …, φ_(i k)`. The derivatives of the
letters are given by a polynomial. -/
def traces : Jets (Fin k) H →ₗ[ℂ] Words odd H := (basisMonomials _ ℂ).constr ℂ (traceMonomial i π)

theorem traces_monomial (p : Fin k × Fin H →₀ ℕ) (c : ℂ) :
    traces odd H i π (monomial p c) = c • traceMonomial i π p := by
  have h := (basisMonomials (Fin k × Fin H) ℂ).constr_basis ℂ (traceMonomial (odd := odd) i π) p
  rw [coe_basisMonomials] at h
  rw [show monomial p c = c • (monomial p (1 : ℂ)) by rw [← map_smul, smul_eq_mul, mul_one], map_smul, traces, h]

/-- The sum of the derivatives of all letters is the total derivative. -/
theorem traces_total (P : Jets (Fin k) H) (a : Fin H) :
    traces odd H i π (total a * P) = derivative odd a (traces odd H i π P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [mul_add, map_add, h, h', map_add, map_add]
  | monomial p c =>
    rw [total, Finset.sum_mul, map_sum, traces_monomial, map_smul, traceMonomial, derivative_cycleProduct,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [X, monomial_mul_monomial, one_mul, traces_monomial, cuts_cons, cuts_nil, add_zero]
    refine congrArg (c • ·) (congrArg (cycleProduct (letterOdd odd H) π) (funext fun t => ?_))
    by_cases h : t = s
    · subst h
      rw [Function.update_self, List.nil_append]
      refine congrArg (fun j => [j]) (Prod.ext rfl (funext fun b => ?_))
      simp [stepLetter, Finsupp.single_apply, Pi.single_apply, eq_comm, add_comm]
    · rw [Function.update_of_ne h]
      refine congrArg (fun j => [j]) (Prod.ext rfl (funext fun b => ?_))
      simp [Ne.symm h]

/-- **The letters in another order.** -/
theorem traces_renumber (ρ : Fin k ≃ Fin k') (P : Jets (Fin k) H) :
    traces odd H (i ∘ ρ.symm) (ρ.permCongr π) (rename (Prod.map ρ id) P) =
      letterSign (oddPlaces odd i) ρ • traces odd H i π P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add, map_add, h, h', map_add, smul_add]
  | monomial p c =>
    rw [rename_monomial, traces_monomial, traces_monomial, smul_comm]
    congr 1
    refine Eq.trans ?_ (cycleProduct_renumber (letterOdd odd H) (fun s => (i s, fun a => p (s, a))) ρ π)
    refine congrArg (cycleProduct _ _) (funext fun t => congrArg (fun j => [j]) (Prod.ext rfl (funext fun a => ?_)))
    have hi : Function.Injective (Prod.map ρ (id : Fin H → Fin H)) := ρ.injective.prodMap Function.injective_id
    have h := Finsupp.mapDomain_apply_of_injective hi p (ρ.symm t, a)
    rw [Prod.map_apply, Equiv.apply_symm_apply, id] at h
    exact h

end Traces

/-! ## Interactions -/

variable (odd H) in
/-- The total derivatives. -/
def totalWords : Submodule ℂ (Words odd H) := ⨆ a, LinearMap.range (derivative odd a)

variable (odd H) in
/-- **The algebra of words modulo the total derivatives.** The interactions are the classes of the combinations of
products of words which are not empty. -/
abbrev Classes := Words odd H ⧸ totalWords odd H

variable (odd H) in
/-- The class modulo total derivatives. -/
def wordClass : Words odd H →ₗ[ℂ] Classes odd H := (totalWords odd H).mkQ

theorem wordClass_derivative (a : Fin H) (x : Words odd H) : wordClass odd H (derivative odd a x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_iSup_of_mem a ⟨x, rfl⟩)

/-- A linear map on words which vanishes on the total derivatives is defined on their classes. -/
def liftClasses {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Words odd H →ₗ[ℂ] M)
    (hf : ∀ a x, f (derivative odd a x) = 0) : Classes odd H →ₗ[ℂ] M :=
  (totalWords odd H).liftQ f (iSup_le fun a => by rintro _ ⟨x, rfl⟩; exact hf a x)

theorem liftClasses_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Words odd H →ₗ[ℂ] M)
    (hf : ∀ a x, f (derivative odd a x) = 0) (x : Words odd H) :
    liftClasses f hf (wordClass odd H x) = f x := rfl

section TraceClass

variable {k k' : ℕ} (i : Fin k → ι) (π : Perm (Fin k))

variable (odd H) in
/-- **The interaction with the words along the cycles of `π`.** The polynomial in the derivatives of the letters matters
only modulo the total derivatives. -/
def traceClass : JetClass k H →ₗ[ℂ] Classes odd H :=
  ((totals (Fin k) H).restrictScalars ℂ).liftQ ((wordClass odd H).comp (traces odd H i π)) (by
    intro P hP
    rw [LinearMap.mem_ker]
    suffices h : ∀ Q, (wordClass odd H).comp (traces odd H i π) (P * Q) = 0 by simpa using h 1
    change P ∈ Submodule.span (Jets (Fin k) H) (Set.range total) at hP
    induction hP using Submodule.span_induction with
    | mem P h =>
      obtain ⟨a, rfl⟩ := h
      intro Q
      rw [LinearMap.comp_apply, traces_total, wordClass_derivative]
    | zero => intro Q; rw [zero_mul, map_zero]
    | add x y _ _ hx hy => intro Q; rw [add_mul, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro Q; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact hx _)

theorem traceClass_apply (P : Jets (Fin k) H) :
    traceClass odd H i π (jetClass k H P) = wordClass odd H (traces odd H i π P) := rfl

theorem traceClass_renumber (ρ : Fin k ≃ Fin k') (P : Jets (Fin k) H) :
    traceClass odd H (i ∘ ρ.symm) (ρ.permCongr π) (jetClass k' H (rename (Prod.map ρ id) P)) =
      letterSign (oddPlaces odd i) ρ • traceClass odd H i π (jetClass k H P) := by
  rw [traceClass_apply, traces_renumber, map_smul, traceClass_apply]

end TraceClass

end HTProof.Uniform
end
