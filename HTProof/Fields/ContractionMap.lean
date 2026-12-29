module

public import HTProof.Analysis.MonomialMaps
public import HTProof.Fields.FieldIntegrals

/-!
# The contraction of the derivatives with the weight of a graph

Layer F, for the vector fields in section 7 of `SPEC.md`. In the contribution of a graph the
derivatives of the letters are a polynomial `Q` in the shifts of the edges and in the derivatives of
the remaining letters. A monomial of `Q` contains a word `l` of shifts. In the contraction this word
is replaced by a polynomial `f l` in the derivatives of the remaining letters, which comes from the
derivatives of the weight of the graph in these shifts. This is a linear map (`contractionMap`).

* The derivatives of the remaining letters can be taken out of the contraction
  (`contractionMap_free` for one derivative, `contractionMap_letter` for all derivatives of a
  letter).
* Let `f l` not depend on the order of the shifts in `l`. Then one more shift in `Q` gives a word
  with one more letter (`contractionMap_shift`).
* `contractionMap_one`: the contraction for `Q = 1`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {m k H : ℕ}

/-! ### The words of a monomial -/

section Words

variable (p : Powers m k H)

theorem shiftWord_zero : shiftWord (0 : Powers m k H) = [] := by
  rw [shiftWord, Multiset.toList_eq_nil, Multiset.eq_zero_iff_forall_notMem]
  simp

theorem freeWord_zero : freeWord (0 : Powers m k H) = [] := by
  rw [freeWord, Multiset.toList_eq_nil, Multiset.eq_zero_iff_forall_notMem]
  simp

/-- One more derivative of a remaining letter does not change the shifts. -/
theorem shiftWord_free (i : Fin k) (c : Fin H) :
    shiftWord (Finsupp.single (.inr i, c) 1 + p) = shiftWord p := by
  unfold shiftWord
  congr 2
  ext e
  simp

/-- One more shift does not change the derivatives of the remaining letters. -/
theorem freeWord_shift (e : Fin m) (c : Fin H) :
    freeWord (Finsupp.single (.inl e, c) 1 + p) = freeWord p := by
  unfold freeWord
  congr 2
  ext i
  simp

/-- One more shift, up to the order of the shifts. -/
theorem shiftWord_shift (e : Fin m) (c : Fin H) :
    (shiftWord (Finsupp.single (.inl e, c) 1 + p)).Perm ((e, c) :: shiftWord p) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, shiftWord, shiftWord, Multiset.coe_toList,
    Multiset.coe_toList, ← Multiset.singleton_add,
    ← one_nsmul ({(e, c)} : Multiset (Fin m × Fin H)), ← Finsupp.toMultiset_single, ← map_add]
  congr 1
  ext i
  simp [Finsupp.single_apply, Prod.ext_iff]

/-- One more derivative of a remaining letter. -/
theorem variablesOf_free (i : Fin k) (c : Fin H) :
    variablesOf (freeWord (Finsupp.single (.inr i, c) 1 + p)) =
      X (i, c) * variablesOf (freeWord p) := by
  rw [freeWord, freeWord, variablesOf_list, variablesOf_list, X, monomial_mul_monomial, one_mul]
  refine congrArg (fun d => monomial d (1 : ℂ)) (Finsupp.ext fun e => ?_)
  simp [Finsupp.single_apply, Prod.ext_iff]

end Words

/-! ### The contraction as a linear map -/

/-- **The contraction** of a polynomial in the shifts of the edges and in the derivatives of the
remaining letters: the word `l` of the shifts of a monomial is replaced by `f l`. -/
def contractionMap (f : List (Fin m × Fin H) → Jets (Fin k) H) :
    EdgeJets m (Fin k) H →ₗ[ℂ] Jets (Fin k) H :=
  onMonomials fun p => variablesOf (freeWord p) * f (shiftWord p)

variable (f : List (Fin m × Fin H) → Jets (Fin k) H)

theorem contractionMap_monomial (p : Powers m k H) (z : ℂ) :
    contractionMap f (monomial p z) = z • (variablesOf (freeWord p) * f (shiftWord p)) :=
  onMonomials_monomial _ p z

theorem contractionMap_one : contractionMap f 1 = f [] := by
  rw [show (1 : EdgeJets m (Fin k) H) = monomial 0 1 from rfl, contractionMap_monomial,
    shiftWord_zero, freeWord_zero, one_smul]
  exact one_mul _

/-- **One derivative of a remaining letter** can be taken out of the contraction. -/
theorem contractionMap_free (i : Fin k) (c : Fin H) (Q : EdgeJets m (Fin k) H) :
    contractionMap f (X (.inr i, c) * Q) = X (i, c) * contractionMap f Q := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, map_add, mul_add]
  | monomial p z =>
    rw [X, monomial_mul_monomial, one_mul, contractionMap_monomial, contractionMap_monomial,
      shiftWord_free, variablesOf_free, mul_assoc, mul_smul_comm]

/-- **All derivatives of a remaining letter** can be taken out of the contraction. -/
theorem contractionMap_letter (i : Fin k) (q : MvPolynomial (Fin H) ℂ) (Q : EdgeJets m (Fin k) H) :
    contractionMap f (rename (fun c => (.inr i, c)) q * Q) =
      rename (fun c => (i, c)) q * contractionMap f Q := by
  induction q using MvPolynomial.induction_on generalizing Q with
  | C z => rw [rename_C, rename_C, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, add_mul]
  | mul_X q c hq =>
    rw [map_mul (rename _), rename_X, mul_assoc, hq, contractionMap_free, map_mul (rename _),
      rename_X, mul_assoc]

/-- **One more shift** gives a word with one more letter, if the order of the shifts does not
matter. -/
theorem contractionMap_shift {f : List (Fin m × Fin H) → Jets (Fin k) H}
    (hf : ∀ l l', l.Perm l' → f l = f l') (e : Fin m) (c : Fin H) (Q : EdgeJets m (Fin k) H) :
    contractionMap f (X (.inl e, c) * Q) = contractionMap (fun l => f ((e, c) :: l)) Q := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, map_add]
  | monomial p z =>
    rw [X, monomial_mul_monomial, one_mul, contractionMap_monomial, contractionMap_monomial,
      freeWord_shift, hf _ _ (shiftWord_shift p e c)]

end HTProof.Pairing
end
