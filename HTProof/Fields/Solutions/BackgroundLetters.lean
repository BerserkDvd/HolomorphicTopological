module

public import HTProof.Analysis.EigenvectorSums
public import HTProof.Fields.LetterAlgebra
public import HTProof.Fields.LetterSubstitution
public import Mathlib.Tactic.Positivity

/-!
# Local operators with a background field

Layer F, for statement D21 of `SPEC.md`. A **local operator** is a polynomial in the letters at a
point, and nothing is divided out: the identity and total derivatives are not zero. An interaction
is the integral of a local operator, that is, a class modulo total derivatives and constants. To
recover a local operator `y` from an interaction one multiplies it with a background field `s`, a
letter which is not paired: `y` is determined by the interaction `∫ s y`, as the variational
derivative with respect to `s`.

Let `F'` be a theory with the letters of `F`, an even letter `s` and an odd letter `ξ` (`Backgrounds
F F'`).

* `Backgrounds.smear b`: the interactions `∫ s y` (for `b = false`) and `∫ ξ y` (for `b = true`),
  for the local operators `y` of `F`. `Backgrounds.read` is the variational derivative, and
  `Backgrounds.read_smear` says that it recovers `y`.
* `Backgrounds.exists_smear`: let the interaction `W` be of first order in `s` and of order zero in
  `ξ`, in the sense that the scaling `s ↦ 2 s`, `ξ ↦ 3 ξ` multiplies `W` by `2`. Then `W = ∫ s y`
  for a local operator `y`. The same holds with `s` and `ξ` interchanged.
* `Backgrounds.smearEquiv`: the linear equivalence between local operators with coefficients
  and the eigenspace of interactions of first order in the chosen background.
* `Backgrounds.smear_derivative`: `∫ s ∂y = -∫ (∂s) y`.
* `Backgrounds.replace p`: the odd linear map of the interactions which replaces `ξ` by a polynomial
  `p` in `s` and its derivatives, as a derivation. It maps `∫ ξ y` to `∫ p y`, and interactions
  without `ξ` to zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData
open scoped Classical

/-- The variational derivative of `φ^e x` in the field `φ^e`, if `x` does not contain this field. -/
theorem euler_front {ν : Type} {H : ℕ} (o : ν → Bool) (e : ν) {x : Alg o H}
    (hx : x ∈ letterAlgebra o H {i | i ≠ e}) : Operator.euler o e (jet o e 0 * x) = x := by
  have h1 (p : Fin H → ℕ) : Operator.partialJet o e p (jet o e 0 * x) =
      if (0 : Fin H → ℕ) = p then x else 0 := by
    rw [Operator.partialJet_mul, Operator.partialJet_jet, partialJet_absent _ _ _ hx, mul_zero,
      add_zero]
    by_cases h2 : (0 : Fin H → ℕ) = p
    · rw [ite_eq_left ⟨rfl, h2⟩, ite_eq_left h2, one_mul]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, zero_mul]
  rw [euler_partial _ _ _ fun p hp => (h1 p).trans (ite_eq_right fun h => hp h.symm), h1,
    ite_eq_left rfl]

/-- **A theory with two background fields**: the letters of `F'` are the letters of `F`, an even
letter `s`, with the label `letters (.inr false)`, and an odd letter `ξ`, with the label
`letters (.inr true)`. -/
structure Backgrounds {ν μ : Type} {H T : ℕ} (F : PairingData ν H T) (F' : PairingData μ H T) where
  letters : ν ⊕ Bool ≃ μ
  odd_eq : ∀ i, F'.odd (letters i) = Sum.elim F.odd id i

namespace Backgrounds

variable {ν μ R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {F : PairingData ν H T}
  {F' : PairingData μ H T} (B : Backgrounds F F')

/-- The label of the background field `s` (for `b = false`) or `ξ` (for `b = true`). -/
def field (b : Bool) : μ := B.letters (.inr b)

/-- The letters of `F` as letters of `F'`. -/
def inclusion : LetterMap F.odd F'.odd := ⟨B.letters ∘ .inl, fun _ => 1, fun i => B.odd_eq (.inl i)⟩

theorem odd_field (b : Bool) : F'.odd (B.field b) = b := B.odd_eq (.inr b)

theorem inclusion_ne (i : ν) (b : Bool) : B.inclusion.label i ≠ B.field b := fun h =>
  Sum.inl_ne_inr (B.letters.injective h)

theorem field_ne {b c : Bool} (h : b ≠ c) : B.field b ≠ B.field c := fun h' =>
  h (Sum.inr_injective (B.letters.injective h'))

theorem inclusion_injective : Function.Injective B.inclusion.label :=
  B.letters.injective.comp Sum.inl_injective

/-- Every letter is a letter of `F` or a background field. -/
theorem cases_letter (j : μ) : (∃ i, B.inclusion.label i = j) ∨ ∃ b, B.field b = j := by
  obtain ⟨i | b, rfl⟩ := B.letters.surjective j
  exacts [.inl ⟨i, rfl⟩, .inr ⟨b, rfl⟩]

/-- The images of the local operators of `F` do not contain background fields. -/
theorem inclusion_mem (b : Bool) (y : Alg F.odd H) :
    B.inclusion.alg y ∈ letterAlgebra F'.odd H {i | i ≠ B.field b} := by
  induction y using Operator.induction with
  | c z => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ z
  | j i p =>
    rw [LetterMap.alg_jet]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨B.inclusion.label i, B.inclusion_ne i b, p, rfl⟩
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-! ### Reading off a local operator -/

/-- **The interaction `∫ s y` or `∫ ξ y`** of a local operator `y` and a background field. -/
def smear (b : Bool) : Alg F.odd H →ₗ[ℂ] In F'.odd H :=
  F'.localClass ∘ₗ LinearMap.mulLeft ℂ (jet F'.odd (B.field b) 0) ∘ₗ B.inclusion.alg.toLinearMap

theorem smear_apply (b : Bool) (y : Alg F.odd H) :
    B.smear b y = F'.localClass (jet F'.odd (B.field b) 0 * B.inclusion.alg y) := rfl

/-- The local operators of `F'` without the background fields: `s = ξ = 0`. -/
def drop : Alg F'.odd H →ₐ[ℂ] Alg F.odd H :=
  dropLetters (f := B.inclusion.label) B.inclusion.odd_eq B.inclusion_injective

theorem drop_inclusion (y : Alg F.odd H) : B.drop (B.inclusion.alg y) = y := by
  induction y using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [LetterMap.alg_jet, map_smul]
    exact (one_smul ℂ _).trans (dropLetters_jet _ B.inclusion_injective i p)
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The variational derivative with respect to a background field**, at `s = ξ = 0`. -/
def read (b : Bool) : In F'.odd H →ₗ[ℂ] Alg F.odd H :=
  B.drop.toLinearMap ∘ₗ F'.eulerClass (B.field b)

/-- **A local operator is determined by its interaction with a background field.** -/
theorem read_smear (b : Bool) (y : Alg F.odd H) : B.read b (B.smear b y) = y := by
  refine (congrArg B.drop (F'.eulerClass_class _ _)).trans ?_
  exact (congrArg B.drop (euler_front _ _ (B.inclusion_mem b y))).trans (B.drop_inclusion y)

theorem smear_injective (b : Bool) : Function.Injective (B.smear b) :=
  Function.LeftInverse.injective (B.read_smear b)

/-- **Integration by parts**: `∫ s ∂y = -∫ (∂s) y`. -/
theorem smear_derivative (b : Bool) (a : Fin H) (y : Alg F.odd H) :
    B.smear b ((derivatives F.odd H).D a y) =
      -F'.localClass (jet F'.odd (B.field b) (Pi.single a 1) * B.inclusion.alg y) := by
  have h1 := F'.localClass_derivative a (jet F'.odd (B.field b) 0 * B.inclusion.alg y)
  rw [Derivatives.leibniz, step, zero_add, map_add] at h1
  rw [smear_apply, LetterMap.alg_derivative]
  exact eq_neg_of_add_eq_zero_right h1

/-- The interaction of the identity and a background field consists of the background field. -/
theorem smear_one (b : Bool) : B.smear b 1 = F'.localClass (jet F'.odd (B.field b) 0) := by
  rw [smear_apply, map_one, mul_one]

/-! ### The interactions of first order in a background field -/

/-- **The scaling** of the background field with the index `b` by `2` and of the other one by
`3`. -/
def rescale (b : Bool) : LetterMap F'.odd F'.odd :=
  ⟨id, fun j => Sum.elim (fun _ => 1) (fun c => if c = b then 2 else 3) (B.letters.symm j),
    fun _ => rfl⟩

theorem rescale_inclusion (b : Bool) (i : ν) :
    (B.rescale b).scale (B.inclusion.label i) = 1 := by
  change Sum.elim _ _ (B.letters.symm (B.letters (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem rescale_field (b c : Bool) :
    (B.rescale b).scale (B.field c) = if c = b then 2 else 3 := by
  change Sum.elim _ _ (B.letters.symm (B.letters (.inr c))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem rescale_alg (b : Bool) (y : Alg F.odd H) :
    (B.rescale b).alg (B.inclusion.alg y) = B.inclusion.alg y := by
  induction y using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [LetterMap.alg_jet, map_smul, LetterMap.alg_jet, rescale_inclusion, one_smul]
    rfl
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The scaling multiplies `∫ s y` by `2`. -/
theorem rescale_smear (b : Bool) (y : Alg F.odd H) :
    (B.rescale b).onIn (F := F') (F' := F') (B.smear b y) = (2 : ℂ) • B.smear b y := by
  rw [smear_apply, LetterMap.onIn_class, map_mul, rescale_alg, LetterMap.alg_jet, rescale_field,
    ite_eq_left rfl, smul_mul_assoc, map_smul]
  rfl

/-- The derivatives of the background field can be moved to the local operator. -/
theorem exists_smear_jet (b : Bool) (p : Fin H → ℕ) (y : Alg F.odd H) :
    ∃ y', B.smear b y' = F'.localClass (jet F'.odd (B.field b) p * B.inclusion.alg y) := by
  induction p using orders_induction generalizing y with
  | zero => exact ⟨y, rfl⟩
  | step p a ih =>
    obtain ⟨y', hy⟩ := ih ((derivatives F.odd H).D a y)
    have h1 := F'.localClass_derivative a (jet F'.odd (B.field b) p * B.inclusion.alg y)
    rw [Derivatives.leibniz, step, map_add, ← LetterMap.alg_derivative, ← hy] at h1
    exact ⟨-y', by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h1).symm⟩

/-- The numbers of the background fields in a list of letters. -/
def count (b : Bool) (L : List (Jet μ H)) : ℕ := L.countP fun a => a.1 = B.field b

/-- A word is an eigenvector of the scaling. -/
theorem rescale_jetProduct (b : Bool) (L : List (Jet μ H)) :
    (B.rescale b).alg (jetProduct F'.odd L) =
      ((2 : ℂ) ^ B.count b L * 3 ^ B.count (!b) L) • jetProduct F'.odd L := by
  induction L with
  | nil => simp [jetProduct_nil, count]
  | cons a L ih =>
    obtain ⟨j, p⟩ := a
    rw [jetProduct_cons, map_mul, ih, LetterMap.alg_jet, smul_mul_smul_comm]
    refine congrArg (· • _) ?_
    rcases B.cases_letter j with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · have h1 (c : Bool) : B.count c ((B.inclusion.label i, p) :: L) = B.count c L :=
        List.countP_cons_of_neg (by simpa using B.inclusion_ne i c)
      rw [rescale_inclusion, one_mul, h1, h1]
    · have h1 : B.count c ((B.field c, p) :: L) = B.count c L + 1 :=
        List.countP_cons_of_pos (by simp)
      have h2 : B.count (!c) ((B.field c, p) :: L) = B.count (!c) L :=
        List.countP_cons_of_neg (by simpa using B.field_ne (by simp : c ≠ !c))
      rw [rescale_field]
      by_cases hb : c = b
      · subst hb
        rw [h1, h2, ite_eq_left rfl, pow_succ]
        ring
      · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        rw [Bool.not_not] at h2
        rw [h1, h2, ite_eq_right hb, pow_succ]
        ring

/-- A word without background fields is a local operator of `F`. -/
theorem jetProduct_inclusion (L : List (Jet μ H)) (h : ∀ b, B.count b L = 0) :
    ∃ y : Alg F.odd H, B.inclusion.alg y = jetProduct F'.odd L := by
  induction L with
  | nil => exact ⟨1, map_one _⟩
  | cons a L ih =>
    obtain ⟨j, p⟩ := a
    rcases B.cases_letter j with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨y, hy⟩ := ih fun b => by
        rw [← h b]
        exact (List.countP_cons_of_neg (by simpa using B.inclusion_ne i b)).symm
      refine ⟨jet F.odd i p * y, ?_⟩
      rw [map_mul, hy, LetterMap.alg_jet, jetProduct_cons]
      exact congrArg (· * _) (one_smul ℂ _)
    · refine absurd (h c) ?_
      rw [show B.count c ((B.field c, p) :: L) = B.count c L + 1 from
        List.countP_cons_of_pos (by simp)]
      exact Nat.succ_ne_zero _

/-- A word with one background field, up to its position. -/
theorem jetProduct_field (b : Bool) (L : List (Jet μ H)) (h1 : B.count b L = 1)
    (h0 : B.count (!b) L = 0) : ∃ (p : Fin H → ℕ) (y : Alg F.odd H),
      jet F'.odd (B.field b) p * B.inclusion.alg y = jetProduct F'.odd L := by
  induction L with
  | nil => exact absurd h1 (by simp [count])
  | cons a L ih =>
    obtain ⟨j, p⟩ := a
    rcases B.cases_letter j with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · have h2 (c : Bool) : B.count c ((B.inclusion.label i, p) :: L) = B.count c L :=
        List.countP_cons_of_neg (by simpa using B.inclusion_ne i c)
      rw [h2] at h1 h0
      obtain ⟨q, y, hy⟩ := ih h1 h0
      refine ⟨q, exchange F'.odd (B.inclusion.label i) (B.field b) • (jet F.odd i p * y), ?_⟩
      have h3 : B.inclusion.alg (jet F.odd i p) = jet F'.odd (B.inclusion.label i) p :=
        (LetterMap.alg_jet _ i p).trans (one_smul ℂ _)
      rw [jetProduct_cons, ← hy, map_smul, map_mul, h3, mul_smul_comm, ← mul_assoc, ← mul_assoc,
        Operator.commute F'.odd (B.inclusion.label i), smul_mul_assoc]
    · have h2 : B.count c ((B.field c, p) :: L) = B.count c L + 1 :=
        List.countP_cons_of_pos (by simp)
      have h3 : B.count (!c) ((B.field c, p) :: L) = B.count (!c) L :=
        List.countP_cons_of_neg (by simpa using B.field_ne (by simp : c ≠ !c))
      obtain rfl : c = b := by
        by_contra hc
        obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        rw [h2] at h0
        exact Nat.succ_ne_zero _ h0
      rw [h2, Nat.add_eq_right] at h1
      rw [h3] at h0
      obtain ⟨y, hy⟩ := B.jetProduct_inclusion L fun d => by
        by_cases hd : d = c
        · rw [hd, h1]
        · obtain rfl : d = !c := by cases d <;> cases c <;> simp_all
          exact h0
      exact ⟨p, y, by rw [hy, jetProduct_cons]⟩

/-- The eigenvalue `2` determines the numbers of the background fields. -/
theorem eigenvalue_two {j k : ℕ} (h : (2 : ℂ) ^ j * 3 ^ k = 2) : j = 1 ∧ k = 0 := by
  have h1 : 2 ^ j * 3 ^ k = 2 := by exact_mod_cast h
  rcases j with _ | _ | j
  · rcases k with _ | k
    · simp at h1
    · rw [pow_zero, one_mul, pow_succ] at h1
      omega
  · refine ⟨rfl, ?_⟩
    rcases k with _ | k
    · rfl
    · have h2 : 0 < 3 ^ k := by positivity
      rw [zero_add, pow_one, pow_succ] at h1
      omega
  · rw [pow_succ, pow_succ, show 2 ^ j * 2 * 2 * 3 ^ k = 4 * (2 ^ j * 3 ^ k) by ring] at h1
    omega

/-- Reading after smearing recovers the operator, including its coefficients. -/
theorem read_smear_tensor (b : Bool) (y : Alg F.odd H ⊗[ℂ] R) :
    (B.read b).rTensor R ((B.smear b).rTensor R y) = y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul y r => exact congrArg (· ⊗ₜ[ℂ] r) (B.read_smear b y)

/-- Every smeared operator has weight two under the chosen rescaling. -/
theorem rescale_smear_tensor (b : Bool) (y : Alg F.odd H ⊗[ℂ] R) :
    ((B.rescale b).onIn (F := F') (F' := F')).rTensor R ((B.smear b).rTensor R y) =
      (2 : ℂ) • (B.smear b).rTensor R y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul y r => exact (congrArg (· ⊗ₜ[ℂ] r) (B.rescale_smear b y)).trans (smul_tmul' _ _ _).symm

/-- **An interaction of first order in a background field is of the form `∫ s y`** with a local
operator `y`. The condition says that the scaling `s ↦ 2 s`, `ξ ↦ 3 ξ` multiplies the interaction by
`2`. -/
theorem exists_smear (b : Bool) {W : In F'.odd H ⊗[ℂ] R}
    (hW : ((B.rescale b).onIn (F := F') (F' := F')).rTensor R W = (2 : ℂ) • W) :
    ∃ y : Alg F.odd H ⊗[ℂ] R, (B.smear b).rTensor R y = W := by
  let f : Module.End ℂ (In F'.odd H ⊗[ℂ] R) := ((B.rescale b).onIn (F := F') (F' := F')).rTensor R
  let N (z : ℂ) : Submodule ℂ (In F'.odd H ⊗[ℂ] R) :=
    if z = 2 then LinearMap.range ((B.smear b).rTensor R) else f.eigenspace z
  have h1 (z : ℂ) : N z ≤ f.eigenspace z := by
    by_cases hz : z = 2
    · rw [show N z = LinearMap.range ((B.smear b).rTensor R) from ite_eq_left hz, hz]
      rintro _ ⟨y, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      exact B.rescale_smear_tensor b y
    · exact (ite_eq_right hz).le
  have h2 (X : In F'.odd H ⊗[ℂ] R) : X ∈ ⨆ z, N z := by
    induction X using TensorProduct.inductionOn with
    | add X Y hX hY => exact add_mem hX hY
    | tmul x r =>
      obtain ⟨x, rfl⟩ := F'.localClass_surjective x
      induction x using jetProduct_induction with
      | ha x y hx hy => rw [map_add, add_tmul]; exact add_mem hx hy
      | hs c x hx => rw [map_smul, ← smul_tmul']; exact Submodule.smul_mem _ c hx
      | hL L =>
        let z : ℂ := 2 ^ B.count b L * 3 ^ B.count (!b) L
        refine Submodule.mem_iSup_of_mem z ?_
        by_cases hz : z = 2
        · rw [show N z = LinearMap.range ((B.smear b).rTensor R) from ite_eq_left hz]
          obtain ⟨h3, h4⟩ := eigenvalue_two hz
          obtain ⟨p, y, hy⟩ := B.jetProduct_field b L h3 h4
          obtain ⟨y', hy'⟩ := B.exists_smear_jet b p y
          exact ⟨y' ⊗ₜ r, by rw [LinearMap.rTensor_tmul, hy', hy]⟩
        · rw [show N z = f.eigenspace z from ite_eq_right hz, Module.End.mem_eigenspace_iff]
          change (B.rescale b).onIn (F'.localClass _) ⊗ₜ[ℂ] r = _
          rw [LetterMap.onIn_class, rescale_jetProduct, map_smul, smul_tmul']
  have h3 := mem_of_mem_iSup_eigenspace f h1 (h2 W) hW
  rwa [show N 2 = LinearMap.range ((B.smear b).rTensor R) from ite_eq_left rfl] at h3

/-- Local operators with coefficients identify with the interactions of first order
in the chosen background. The inverse is the variational derivative at zero. -/
def smearEquiv (b : Bool) (R : Type) [Ring R] [Algebra ℂ R] :
    (Alg F.odd H ⊗[ℂ] R) ≃ₗ[ℂ]
      ↥(Module.End.eigenspace (((B.rescale b).onIn (F := F') (F' := F')).rTensor R) 2) where
  toFun y := ⟨(B.smear b).rTensor R y, Module.End.mem_eigenspace_iff.mpr
    (B.rescale_smear_tensor b y)⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' c x := Subtype.ext (map_smul _ c x)
  invFun W := (B.read b).rTensor R W.val
  left_inv := B.read_smear_tensor b
  right_inv W := by
    apply Subtype.ext
    change (B.smear b).rTensor R ((B.read b).rTensor R W.val) = W.val
    obtain ⟨y, hy⟩ := B.exists_smear b (Module.End.mem_eigenspace_iff.mp W.prop)
    rw [← hy, B.read_smear_tensor]

end Backgrounds

end HTProof.Pairing
end
