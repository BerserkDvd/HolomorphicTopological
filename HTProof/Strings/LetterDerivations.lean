module

public import HTProof.Strings.ClosedWords
public import HTProof.Strings.Juxtaposition
public import HTProof.Strings.ModuleDerivations

/-!
# Derivations which are given on letters with a permutation

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. Products of closed words are given by letters
`i 1, …, i k` and a permutation `π`, which maps every letter to the next one of its word. Let `F i π` be a function of
these data with values in the words with coefficients `Str odd ⊗ B`. By `exists_derivation` it comes from a derivation
of the algebra of cyclic words, if it has the following properties for closed words.

* If the letters are written in another order, `F` changes by the sign of Koszul.
* The parity of `F i π`, together with the coefficient, is that of the letters plus the parity of the derivation.
* For two lists of letters side by side `F` satisfies the rule of Leibniz.

If the coefficients of all `F i π` are in a subspace of `B`, this holds for all values of the derivation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Pairing (letterSign letterSign_sq)
open Point (par)
open TensorProduct
open scoped Classical

variable {I A : Type} {q : Types I A}

/-- The words are closed also if the letters are written in another order. -/
theorem Types.Closed.renumber {k k' : ℕ} {i : Fin k → I} {π : Perm (Fin k)} (h : q.Closed i π) (ρ : Fin k ≃ Fin k') :
    q.Closed (i ∘ ρ.symm) (ρ.permCongr π) := fun s => by
  rw [Equiv.permCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  exact h _

theorem Types.Closed.left {m k : ℕ} {i : Fin m → I} {j : Fin k → I} {σ : Perm (Fin m)} {π : Perm (Fin k)}
    (h : q.Closed (Fin.append i j) (sideBySide σ π)) : q.Closed i σ := fun s => by
  have h1 := h (Fin.castAdd k s)
  rwa [sideBySide_left, Fin.append_left, Fin.append_left] at h1

theorem Types.Closed.right {m k : ℕ} {i : Fin m → I} {j : Fin k → I} {σ : Perm (Fin m)} {π : Perm (Fin k)}
    (h : q.Closed (Fin.append i j) (sideBySide σ π)) : q.Closed j π := fun s => by
  have h1 := h (Fin.natAdd m s)
  rwa [sideBySide_right, Fin.append_right, Fin.append_right] at h1

variable (odd : I → Bool)

theorem card_oddLetters {k : ℕ} (i : Fin k → I) : (oddLetters odd i).card = ∑ s, par odd (i s) := by
  rw [oddLetters, Finset.card_filter]
  exact Finset.sum_congr rfl fun s _ => by unfold par; cases odd (i s) <;> rfl

theorem deg_ofFn {k : ℕ} (i : Fin k → I) : deg odd (List.ofFn i) = ∑ s, par odd (i s) := by
  rw [deg, List.map_ofFn, List.sum_ofFn]
  rfl

variable {odd} {B : Type} [AddCommGroup B] [Module ℂ B] {θ : B →ₗ[ℂ] B} (hθ : ∀ c, θ (θ c) = c) (d : ℕ)
  (F : ∀ k : ℕ, (Fin k → I) → Perm (Fin k) → Str odd ⊗[ℂ] B)

variable (q) in
/-- The value on a list of letters, which is one word. -/
def wordValue (w : List I) : Str odd ⊗[ℂ] B :=
  let t := List.equivSigmaTuple w
  if 0 < t.1 ∧ q.Closed t.2 (finRotate t.1) then F t.1 t.2 (finRotate t.1) else 0

theorem wordValue_ofFn {n : ℕ} (i : Fin n → I) : wordValue q F (List.ofFn i) =
    if 0 < n ∧ q.Closed i (finRotate n) then F n i (finRotate n) else 0 :=
  congrArg (fun t : Σ n, Fin n → I => if 0 < t.1 ∧ q.Closed t.2 (finRotate t.1) then F t.1 t.2 (finRotate t.1) else 0)
    (List.equivSigmaTuple.apply_symm_apply ⟨n, i⟩)

variable {F}
  (h1 : ∀ {k k' : ℕ} (i : Fin k → I) (π : Perm (Fin k)) (ρ : Fin k ≃ Fin k'), q.Closed i π →
    F k' (i ∘ ρ.symm) (ρ.permCongr π) = letterSign (oddLetters odd i) ρ • F k i π)

include h1 in
/-- The value changes by the sign of Koszul for a rotation of the word. -/
theorem wordValue_cyclic : IsCyclic odd (wordValue q F) := by
  refine isCyclic_iff.mpr fun i u => ?_
  obtain ⟨⟨n, u⟩, rfl⟩ := List.equivSigmaTuple.symm.surjective u
  change wordValue q F (i :: List.ofFn u) = (-1 : ℂ) ^ (par odd i * deg odd (List.ofFn u)) •
    wordValue q F (List.ofFn u ++ [i])
  let a : Fin (n + 1) → I := Fin.cons i u
  let ρ := (finRotate (n + 1)).symm
  have h2 : i :: List.ofFn u = List.ofFn a := by simp [a]
  have h3 : List.ofFn u ++ [i] = List.ofFn (a ∘ ρ.symm) := by
    have h : a ∘ ρ.symm = Fin.snoc (α := fun _ => I) u i := (Fin.snoc_eq_cons_rotate u i).symm
    rw [h, List.ofFn_succ', List.concat_eq_append, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
  have h4 : ρ.permCongr (finRotate (n + 1)) = finRotate (n + 1) := Equiv.ext fun s => by
    rw [Equiv.permCongr_apply]
    exact (finRotate (n + 1)).symm_apply_apply _
  have h5 : letterSign (oddLetters odd a) ρ = (-1) ^ (par odd i * deg odd (List.ofFn u)) := by
    rw [letterSign_rotate, deg_ofFn, ← card_oddLetters]
    refine congrArg ((-1 : ℂ) ^ ·) (congrArg₂ (· * ·) ?_ (congrArg Finset.card ?_))
    · unfold par
      cases h : odd i <;> simp [oddLetters, a, h]
    · ext s
      simp [oddLetters, a]
  rw [h2, h3, wordValue_ofFn, wordValue_ofFn, ← h5]
  by_cases h : q.Closed a (finRotate (n + 1))
  · have h6 := h.renumber ρ
    have h7 := h1 a _ ρ h
    rw [h4] at h6 h7
    rw [ite_eq_left ⟨Nat.succ_pos n, h⟩, ite_eq_left ⟨Nat.succ_pos n, h6⟩, h7, smul_smul, letterSign_sq, one_smul]
  · rw [ite_eq_right fun h6 => h h6.2, ite_eq_right fun h6 => h ?_, smul_zero]
    have h7 := h6.2.renumber ρ.symm
    have h8 : ρ.symm.permCongr (finRotate (n + 1)) = finRotate (n + 1) := by
      conv_lhs => rw [← h4]
      exact Equiv.ext fun s => by simp
    rw [h8, Function.comp_assoc] at h7
    simpa using h7

variable
  (h2 : ∀ {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)), q.Closed i π →
    totalTwist θ (F k i π) = (-1 : ℂ) ^ (∑ s, par odd (i s) + d) • F k i π)

include h2 in
/-- The parity of the value on a word. -/
theorem wordValue_parity (w : List I) :
    totalTwist θ (wordValue q F w) = (-1 : ℂ) ^ (deg odd w + d) • wordValue q F w := by
  obtain ⟨⟨n, i⟩, rfl⟩ := List.equivSigmaTuple.symm.surjective w
  change totalTwist θ (wordValue q F (List.ofFn i)) = (-1 : ℂ) ^ (deg odd (List.ofFn i) + d) •
    wordValue q F (List.ofFn i)
  rw [wordValue_ofFn, deg_ofFn]
  split_ifs with h
  · exact h2 _ _ h.2
  · rw [map_zero, smul_zero]

variable (h3 : ∀ {m k : ℕ} (i : Fin m → I) (j : Fin k → I) (σ : Perm (Fin m)) (π : Perm (Fin k)),
  q.Closed i σ → q.Closed j π → F (m + k) (Fin.append i j) (sideBySide σ π) =
    rightMul θ (cycleProduct odd π fun s => [j s]) (F m i σ) +
      twist odd d (cycleProduct odd σ fun s => [i s]) • F k j π)

include hθ h1 h2 h3 in
/-- **A derivation from its values on letters with a permutation.** Let `F` be defined for letters with a permutation.
Let it change by the sign of Koszul if the letters are written in another order, let it have the parity of a derivation
of the parity `d`, and let it satisfy the rule of Leibniz for letters side by side. All this is needed for closed words
only. Then there is a derivation of the algebra of cyclic words of the parity `d` with these values on the products of
closed words. Its coefficients are in every subspace which is respected by the parity and contains the coefficients of
these values. -/
theorem exists_derivation : ∃ D : Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B, IsDerivation θ d D ∧
    (∀ {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)), q.Closed i π →
      D (cycleProduct odd π fun s => [i s]) = F k i π) ∧
    ∀ S : Submodule ℂ B, (∀ c ∈ S, θ c ∈ S) →
      (∀ {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)), q.Closed i π → F k i π ∈ S.baseChange (Str odd)) →
        ∀ x, D x ∈ S.baseChange (Str odd) := by
  let D := tensorDeriv hθ d (wordValue q F) (wordValue_parity d h2) (wordValue_cyclic h1)
  have hD (x y) : D (x * y) = rightMul θ y (D x) + twist odd d x • D y := tensorDeriv_mul hθ d _ _ _ x y
  refine ⟨D, isDerivation_tensorDeriv hθ d _ _ _, fun {k} => ?_, fun S hS hF =>
    tensorDeriv_mem hθ d _ _ _ hS fun w => ?_⟩
  swap
  · rw [wordValue]
    split_ifs with h
    · exact hF _ _ h.2
    · exact zero_mem _
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i π h
    cases k with
    | zero =>
      -- without letters both sides are zero
      have h4 := h3 i i π π h h
      rw [show F (0 + 0) (Fin.append i i) (sideBySide π π) = F 0 i π from
        congrArg₂ (F 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)] at h4
      change F 0 i π = rightMul θ 1 (F 0 i π) + twist odd d 1 • F 0 i π at h4
      rw [rightMul_one, map_one, one_smul, left_eq_add] at h4
      change D 1 = _
      rw [h4, ← map_one (algebraMap ℂ (Str odd))]
      exact tensorDeriv_scalar hθ d _ _ _ 1
    | succ k =>
      -- the first word
      obtain ⟨m, k', ρ, π', hρ⟩ := exists_cycle π
      let j := i ∘ ρ.symm
      let j₁ : Fin (m + 1) → I := fun s => j (Fin.castAdd k' s)
      let j₂ : Fin k' → I := fun s => j (Fin.natAdd (m + 1) s)
      have hj : Fin.append j₁ j₂ = j := Fin.append_castAdd_natAdd
      have hk : k' < k + 1 := by
        have h4 := Fintype.card_congr ρ
        rw [Fintype.card_fin, Fintype.card_fin] at h4
        omega
      have h5 := h.renumber ρ
      rw [hρ, show i ∘ ρ.symm = Fin.append j₁ j₂ from hj.symm] at h5
      have h6 := h1 i π ρ h
      have h7 := congrArg D (cycleProduct_renumber odd i ρ π)
      rw [hρ, show i ∘ ρ.symm = Fin.append j₁ j₂ from hj.symm, h3 _ _ _ _ h5.left h5.right] at h6
      rw [hρ, show (fun t => [i (ρ.symm t)]) = fun t => [Fin.append j₁ j₂ t] from by rw [hj]; rfl,
        cycleProduct_sideBySide, hD, ih k' hk j₂ π' h5.right, cycleProduct_rotate, map_smul] at h7
      rw [cycleProduct_rotate] at h6
      have h8 : D (word odd (List.ofFn j₁)) = F (m + 1) j₁ (finRotate (m + 1)) := by
        refine (tensorDeriv_word hθ d _ _ _ _).trans ((wordValue_ofFn F j₁).trans ?_)
        exact ite_eq_left ⟨Nat.succ_pos m, h5.left⟩
      rw [h8, h6] at h7
      have h9 := congrArg (letterSign (oddLetters odd i) ρ • ·) h7
      simp only [smul_smul, letterSign_sq, one_smul] at h9
      exact h9.symm

end HTProof.Strings
end
