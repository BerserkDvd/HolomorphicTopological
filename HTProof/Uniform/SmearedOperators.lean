module

public import HTProof.Uniform.LocalDifferential

/-!
# The interaction of a local operator with a spectator

Layer F, for statement M4 (c) of `SPEC.md`, section 8. Let `s` be an even field, and let `x` be a combination of
products of closed words which do not contain the letter `s`. The class of `x [s]` modulo total derivatives is the
interaction `∫ s x`. It determines `x`, with nothing divided out (`exists_read`). For this the derivatives of `s` are
moved to the other letters, with the sign `-1` for each. This vanishes on total derivatives.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open scoped Classical

variable {ι A : Type} {q : Types ι A} {odd : ι → Bool} {H : ℕ}

/-! ## Local operators in some of the letters -/

/-- **The local operators in the letters `φ_i` with `S i`** and their derivatives: the combinations of products of
closed words in these letters. -/
def operatorsIn (q : Types ι A) (H : ℕ) (odd : ι → Bool) (S : ι → Prop) : Submodule ℂ (Words odd H) :=
  Submodule.span ℂ {x | ∃ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) (u : Fin k → MvPolynomial (Fin H) ℂ),
    q.Closed i π ∧ (∀ t, S (i t)) ∧ x = traces odd H i π (tensorJets u)}

/-! ## The derivatives of one letter -/

section Move

variable {k : ℕ}

/-- **The derivatives of the letter `t` are moved to the others**, with the sign `-1` for each. -/
def moveJets (t : Fin k) : Jets (Fin k) H →ₐ[ℂ] Jets (Fin k) H :=
  MvPolynomial.aeval fun x : Fin k × Fin H =>
    if x.1 = t then -∑ r ∈ Finset.univ.erase t, MvPolynomial.X (r, x.2) else MvPolynomial.X x

/-- Total derivatives become zero. -/
theorem moveJets_total (t : Fin k) (a : Fin H) : moveJets t (total a : Jets (Fin k) H) = 0 := by
  have h1 (r : Fin k) : moveJets t (MvPolynomial.X (r, a) : Jets (Fin k) H) =
      if r = t then -∑ r ∈ Finset.univ.erase t, MvPolynomial.X (r, a) else MvPolynomial.X (r, a) :=
    MvPolynomial.aeval_X _ _
  rw [total, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), h1, ite_eq_left rfl, neg_add_eq_zero]
  exact Finset.sum_congr rfl fun r hr => ((h1 r).trans (ite_eq_right (Finset.ne_of_mem_erase hr))).symm

/-- Another numbering of the letters. -/
theorem moveJets_rename {k' : ℕ} (ρ : Fin k ≃ Fin k') (t : Fin k) (Q : Jets (Fin k) H) :
    moveJets (ρ t) (MvPolynomial.rename (Prod.map ρ id) Q) = MvPolynomial.rename (Prod.map ρ id) (moveJets t Q) := by
  refine DFunLike.congr_fun (f := (moveJets (ρ t)).comp (MvPolynomial.rename (Prod.map ρ id)))
    (g := (MvPolynomial.rename (Prod.map ρ id)).comp (moveJets t)) (MvPolynomial.algHom_ext fun x => ?_) Q
  obtain ⟨r, a⟩ := x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, moveJets, moveJets, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X]
  change (if ρ r = ρ t then -∑ r ∈ Finset.univ.erase (ρ t), MvPolynomial.X (r, a) else MvPolynomial.X (ρ r, a)) = _
  dsimp only
  by_cases hr : r = t
  · rw [ite_eq_left (congrArg ρ hr), ite_eq_left hr, map_neg, map_sum]
    refine congrArg Neg.neg (Finset.sum_equiv ρ.symm (fun r => ?_) fun r _ => ?_)
    · simp [Equiv.symm_apply_eq]
    · rw [MvPolynomial.rename_X, Prod.map_apply, Equiv.apply_symm_apply]
      rfl
  · rw [ite_eq_right fun h => hr (ρ.injective h), ite_eq_right hr, MvPolynomial.rename_X]
    rfl

/-- Polynomials which do not contain the derivatives of the letter `t` do not change. -/
theorem moveJets_of_ne {m : ℕ} {f : Fin m → Fin k} {t : Fin k} (hf : ∀ r, f r ≠ t) (Q : Jets (Fin m) H) :
    moveJets t (MvPolynomial.rename (Prod.map f id) Q) = MvPolynomial.rename (Prod.map f id) Q := by
  refine DFunLike.congr_fun (f := (moveJets t).comp (MvPolynomial.rename (Prod.map f id)))
    (g := MvPolynomial.rename (Prod.map f id)) (MvPolynomial.algHom_ext fun x => ?_) Q
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, moveJets, MvPolynomial.aeval_X]
  exact ite_eq_right (hf x.1)

end Move

/-! ## The interaction determines the local operator -/

section Read

variable (s : ι)

/-- The sum over the words which consist of the letter `s`, in which the derivatives of this letter are moved to the
others. -/
def readWords (odd : ι → Bool) {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) : Jets (Fin k) H →ₗ[ℂ] Words odd H :=
  ∑ t, if i t = s ∧ π t = t then traces odd H i π ∘ₗ (moveJets t).toLinearMap else 0

variable (q) in
/-- It is a linear map on the interactions. -/
theorem exists_readWords : ∃ L : Classes odd H →ₗ[ℂ] Words odd H, ∀ X : TraceWord q H,
    L (X.class' odd) = readWords s odd X.label X.next (tensorJets X.jet) := by
  refine exists_classMap (fun k i π => readWords s odd i π) (fun {k k'} i π ρ Q _ => ?_) fun {k} i π a Q _ => ?_
  · rw [readWords, readWords, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum, ← ρ.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : (i ∘ ρ.symm) (ρ t) = s ∧ ρ.permCongr π (ρ t) = ρ t ↔ i t = s ∧ π t = t := by
      rw [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, ρ.apply_eq_iff_eq]
    by_cases h2 : i t = s ∧ π t = t
    · rw [ite_eq_left h2, ite_eq_left (h1.mpr h2), LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, moveJets_rename, traces_renumber]
    · rw [ite_eq_right h2, ite_eq_right (mt h1.mp h2), LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
  · rw [readWords, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs
    · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, moveJets_total, zero_mul, map_zero]
    · rfl

variable {s}

/-- For words in other letters, together with the word `[s]`, no derivatives are moved. -/
theorem readWords_letter {k : ℕ} {i : Fin k → ι} (hi : ∀ t, i t ≠ s) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    readWords s odd (Fin.append i fun _ : Fin 1 => s) (sideBySide π 1) (besideJets H Q 1) =
      traces odd H (Fin.append i fun _ : Fin 1 => s) (sideBySide π 1) (besideJets H Q 1) := by
  let t : Fin (k + 1) := Fin.natAdd k 0
  have h1 : (Fin.append i fun _ : Fin 1 => s) t = s ∧ sideBySide π (1 : Perm (Fin 1)) t = t :=
    ⟨Fin.append_right i _ 0, (sideBySide_right π 1 0).trans (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))⟩
  have h2 : moveJets t (besideJets H Q 1) = besideJets H Q 1 := by
    rw [besideJets, map_one, mul_one]
    exact moveJets_of_ne (fun r => (castAdd_lt_natAdd r 0).ne) Q
  rw [readWords, LinearMap.sum_apply, Finset.sum_eq_single_of_mem t (Finset.mem_univ t) fun r _ hr => ?_,
    ite_eq_left h1, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2]
  refine congrFun (congrArg DFunLike.coe (ite_eq_right fun h3 => ?_)) _
  induction r using Fin.addCases with
  | left r => exact hi r ((Fin.append_left i _ r).symm.trans h3.1)
  | right r => exact hr (congrArg (Fin.natAdd k) (Subsingleton.elim (α := Fin 1) r 0))

variable (he : odd s = false)

include he in
/-- The word `[s]` can be left out. -/
theorem exists_removeWord : ∃ φ : Words odd H →ₐ[ℂ] Words odd H, φ (word _ [((s, 0) : Jet ι H)]) = 1 ∧
    ∀ w, w ≠ [((s, 0) : Jet ι H)] → φ (word _ w) = word _ w := by
  let v (w : List (Jet ι H)) : Words odd H := if w = [(s, 0)] then 1 else word _ w
  have h0 : deg (letterOdd odd H) [((s, 0) : Jet ι H)] = 0 := by simp [deg, Point.par, he]
  refine ⟨Strings.lift (letterOdd odd H) v (fun u w => ?_) (isCyclic_iff.mpr fun j u => ?_), ?_, fun w hw => ?_⟩
  · dsimp only [v]
    by_cases hu : u = [(s, 0)]
    · subst hu
      rw [ite_eq_left rfl, h0, zero_mul, pow_zero, one_smul, one_mul, mul_one]
    · by_cases hw : w = [(s, 0)]
      · subst hw
        rw [ite_eq_left rfl, h0, mul_zero, pow_zero, one_smul, one_mul, mul_one]
      · rw [ite_eq_right hu, ite_eq_right hw, word_comm]
  · dsimp only [v]
    cases u with
    | nil => rw [deg, List.map_nil, List.sum_nil, mul_zero, pow_zero, one_smul, List.nil_append]
    | cons j' u =>
      rw [ite_eq_right (by simp), ite_eq_right (by simp)]
      exact isCyclic_iff.mp (word_cyclic _) j (j' :: u)
  · rw [lift_word]
    exact ite_eq_left rfl
  · rw [lift_word]
    exact ite_eq_right hw

/-- Words which do not contain the letter `s` do not change. -/
theorem removeWord_traces {φ : Words odd H →ₐ[ℂ] Words odd H}
    (hφ : ∀ w, w ≠ [((s, 0) : Jet ι H)] → φ (word _ w) = word _ w) {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)}
    (h : q.Closed i π) (hi : ∀ t, i t ≠ s) (Q : Jets (Fin k) H) : φ (traces odd H i π Q) = traces odd H i π Q := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ']
  | monomial p c =>
    rw [traces_monomial, map_smul]
    refine congrArg (c • ·) ?_
    obtain ⟨L, n, -, -, -, h1, h2⟩ := closed_words (letterOdd odd H) (letterTypes q H)
      (fun t => (i t, fun a => p (t, a))) π h
    have h3 : φ (wordProduct _ L) = wordProduct (letterOdd odd H) L := by
      rw [wordProduct, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun w hw => hφ w fun h4 => ?_)
      obtain ⟨t, ht⟩ := h1 w hw (s, 0) (by rw [h4]; exact List.mem_singleton_self _)
      exact hi t (congrArg Prod.fst ht).symm
    rw [traceMonomial, h2, map_smul, h3]

include he in
/-- **The interaction `∫ x [s]` determines the local operator `x`**, if `x` does not contain the letter `s`. Nothing is
divided out. -/
theorem exists_read (hs' : q.tgt s = q.src s) : ∃ L : Classes odd H →ₗ[ℂ] Words odd H,
    ∀ x ∈ operatorsIn q H odd (· ≠ s), L (wordClass odd H (x * word _ [((s, 0) : Jet ι H)])) = x := by
  obtain ⟨L, hL⟩ := exists_readWords (odd := odd) (H := H) q s
  obtain ⟨φ, h1, h2⟩ := exists_removeWord (H := H) he
  refine ⟨φ.toLinearMap ∘ₗ L, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy]
  | smul z x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx]
  | mem x hx =>
    obtain ⟨k, i, π, u, h, hi, rfl⟩ := hx
    let X := withLetter s hs' h u
    have h3 : X.class' odd = wordClass odd H (traces odd H i π (tensorJets u) * word _ [((s, 0) : Jet ι H)]) :=
      congrArg (wordClass odd H) (withLetter_operator s hs' odd h u)
    have h4 : readWords s odd X.label X.next (tensorJets X.jet) = X.operator odd := by
      refine (congrArg (readWords s odd X.label X.next) (tensorJets_letter u)).trans ?_
      refine (readWords_letter hi π (tensorJets u)).trans ?_
      exact congrArg (traces odd H X.label X.next) (tensorJets_letter u).symm
    rw [LinearMap.comp_apply, ← h3, hL, h4, withLetter_operator, AlgHom.toLinearMap_apply, map_mul, h1, mul_one,
      removeWord_traces h2 h hi]

end Read

end HTProof.Uniform
end
