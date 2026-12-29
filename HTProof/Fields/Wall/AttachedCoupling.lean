module

public import HTProof.Fields.AttachedCharge
public import HTProof.Fields.FiniteCouplingOrdered
public import HTProof.Fields.Wall.Difference

/-!
# Bulk couplings of a wall which can be joined only once

Layer F, for statements D13 and D21 of `SPEC.md`. Let `V` be a density of the bulk whose words have
at most one letter of a type `b` and such that every pairing of one of their letters contains a
letter of type `b` (`AttachedLetters`). Let the bulk couplings `g₀` and `g₁` on the two sides of a
wall and the coupling `δ` of the wall have no letters of type `b`. If `V ⊗ x` is added to the bulk
coupling on both sides, the vector field on the coupling of the wall changes by

`(-1)^d x {V, δ}`   (`eta_add_charge`),

where `d` is the dimension of the bulk and `{V, ·}` is the charge of `V` on the interactions on the
wall, that is, on operators modulo total derivatives and constants.

**The proof.** In terms of words the change is a sum over graphs which contains only the words of
`V` and `δ` (`eta_attached_sum`). So it does not depend on `g₀` and `g₁` (`eta_add_attached`), and
for `g₀ = g₁ = 0` it is given by statement D12 (`FiniteCoupling.eta_charge`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

namespace StepFamily

/-- The words with letters `e` of two families together. -/
theorem lift_add {ν μ R : Type} {H : ℕ} (b b' : StepFamily ν H R) (i : ν → μ) (e : μ) :
    (b.add b').lift i e = (b.lift i e).add (b'.lift i e) :=
  congrArg (fun w => (⟨b.Index ⊕ b'.Index, inferInstance, w, Sum.elim b.parity b'.parity,
    Sum.elim b.coeff b'.coeff⟩ : Family μ H R)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

/-- The values for `e = z` of two families together. -/
theorem coreAt_add {ν R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (F : PairingData ν H T)
    (b b' : StepFamily ν H R) (z : ℂ) :
    ((b.add b').coreAt z).value F = (b.coreAt z).value F + (b'.coreAt z).value F :=
  Fintype.sum_sum_type _

end StepFamily

namespace Defect.Intrinsic.Wall

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

section Sums

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}

include hG hA

/-- **The vector field for a wall as a sum over sorted tuples of words**, for any words with letters
`e` which have the two bulk couplings as their values for `e = 0` and `e = 1`. -/
theorem eta_step_ordered {β : StepFamily ι (h+0) R}
    (h1 : (bulkLift β).Homogeneous G.withStep P (h+0+(t+1))) (h2 : (bulkLift β).Small P)
    (v0 : (β.coreAt 0).value G = g₀.val) (v1 : (β.coreAt 1).value G = g₁.val)
    {y : Family (Label ι κ 0) h R} (hy : Presents G A P y δ.val) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift β) ≤ N) :
    (eta hd g₀ g₁ δ).val = ((wallLabels G A).evaluate (1/2)).rTensor R
      ((theory G.withStep.odd A 0).finiteEta hd (loopSign (h+t) • P.hbar) (withSource t y).word
        (withSource t y).parity (withSource t y).coeff N +
          (-1 : ℂ)^(h+t) •
            Finite.orderedEta G.withStep A P.hbar (bulkLift β) (withSource t y) N) := by
  let X : StepCoupling G A P := {
    bulkWords := β
    bulkPure := noWords
    wallWords := .plain y
    wallPure := noWords
    bulk_homogeneous := h1
    bulk_small := h2
    bulkPure_homogeneous := fun k => k.elim
    bulkPure_small := fun k => k.elim
    bulkPure_letter := fun k => k.elim
    wall_homogeneous := StepFamily.plain_homogeneous (wallLabels G A) hy.homogeneous
    wall_small := smallOnDefect_lift.mpr hy.small
    wallPure_homogeneous := fun k => k.elim
    wallPure_small := fun k => k.elim
    wallPure_letter := fun k => k.elim }
  have e0 : X.bulkAt 0 = g₀ := Subtype.ext v0
  have e1 : X.bulkAt 1 = g₁ := Subtype.ext v1
  have e2 : X.wallAt (1/2) = δ := by
    refine Subtype.ext ?_
    change ((StepFamily.plain y).coreAt (1/2)).value (theory G.odd A 0) = _
    rw [StepFamily.plain_coreAt]
    exact hy.value_eq
  have e3 := eta_of_step hG hA hd X
  rw [e0, e1, e2] at e3
  rw [← e3]
  refine congrArg _ ((X.wallEta_eq hA hd (noWords_value _) (noWords_value _) 1 hN).trans ?_)
  exact Finite.eta_eq_ordered h2 (X.wallCore_presents 1).small h1
    (X.wallCore_presents 1).homogeneous P.hbar (PairingData.withStep_compatible hG) hA hd one_pos hN

end Sums

section Attached

variable {b : ι → Prop}

/-- The words of the bulk without a letter of type `b`. -/
def wordsWithout (b : ι → Prop) (H : ℕ) : Set (JetWord ι H) := {x | ∀ a, ¬b (x.label a)}

/-- The words of the bulk which can be joined only once (`AttachedLetters`). -/
def attachedWords (G : PairingData ι (h+0) (t+1)) (b : ι → Prop) : Set (JetWord ι (h+0)) :=
  {x | AttachedLetters G b x.len x.label}

variable {b₀ b₁ u : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}

/-- The words of the couplings in the theory with the additional letters `e` and `f`. -/
theorem attached_lift (h0 : ∀ k, b₀.word k ∈ wordsWithout b (h+0))
    (h1 : ∀ k, b₁.word k ∈ wordsWithout b (h+0)) (hu : ∀ k, u.word k ∈ attachedWords G b)
    (hy : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) :
    Attached G.withStep (Sum.elim b fun _ => False) (bulkLift (steps b₀ b₁))
      (bulkLift (.plain u)) (withSource t y) := by
  have key {H : ℕ} (x : StepWord ι H) (hx : ∀ a, ¬b (x.word.label a)) (a) :
      ¬Sum.elim b (fun _ => False) ((x.toWord (.inl : ι → ι ⊕ Bool) (.inr false)).label a) := by
    rcases toWord_label x (.inl : ι → ι ⊕ Bool) (.inr false) a with h2 | ⟨c, -, h2⟩
    · rw [h2.2]
      exact id
    · rw [h2]
      exact hx c
  -- the letters of the words `u`
  have hl (k : u.Index) (a) : ∃ c : Fin (u.word k).len, a.val = c.val ∧
      ((bulkLift (.plain u)).word k).label a = .inl ((u.word k).label c) := by
    rcases toWord_label ((StepFamily.plain u).word k) (.inl : ι → ι ⊕ Bool) (.inr false) a with
      h2 | ⟨c, h2, h3⟩
    · exact absurd h2.1 (Nat.not_lt_zero _)
    · exact ⟨c, h2.trans (Nat.zero_add _), h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (k | k | k) a
    · exact key ⟨0, Fin.elim0, b₀.word k⟩ (h0 k) a
    · exact key (oneLetter (MvPolynomial.C (-1)) (b₀.word k)) (h0 k) a
    · exact key (oneLetter (MvPolynomial.C 1) (b₁.word k)) (h1 k) a
  · rintro (k | k) a i hi
    · rcases toWord_label ((StepFamily.plain y).word k) stepWallLabel (.inl (.inr false, 0)) a with
        h2 | ⟨c, -, h2⟩
      · exact absurd h2.1 (Nat.not_lt_zero _)
      · have h3 := h2.symm.trans hi
        rcases h4 : (y.word k).label c with q | q <;>
          rw [show ((StepFamily.plain y).word k).word.label c = _ from h4] at h3
        · rw [← Sum.inl.inj h3]
          exact hy k c q h4
        · exact absurd h3 (by simp [stepWallLabel])
    · rw [← Sum.inl.inj hi]
      exact id
  · intro k a a' ha ha'
    obtain ⟨c, h2, h3⟩ := hl k a
    obtain ⟨c', h2', h3'⟩ := hl k a'
    rw [h3] at ha
    rw [h3'] at ha'
    exact Fin.ext (h2.trans ((congrArg Fin.val ((hu k).1 c c' ha ha')).trans h2'.symm))
  · intro k a j hj
    obtain ⟨c, -, h3⟩ := hl k a
    rw [h3] at hj ⊢
    rcases j with j | j
    · exact (hu k).2 c j hj
    · exact (hj.elim (fun h => h (by cases j <;> rfl)) fun h => h (by cases j <;> rfl)).elim

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  {g₀ g₁ v : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}

include hG hA

/-- The change of the vector field as a sum over graphs, for words which present the couplings. -/
theorem eta_attached_sum (h0 : ∀ k, b₀.word k ∈ wordsWithout b (h+0))
    (h1 : ∀ k, b₁.word k ∈ wordsWithout b (h+0)) (hu : ∀ k, u.word k ∈ attachedWords G b)
    (hy : ∀ k a c, (y.word k).label a = .inl c → ¬b c.1) (hf : WallFamilies G A P b₀ b₁ y)
    (m2 : u.Homogeneous G P (h+0+(t+1))) (s2 : u.Small P) (v0 : b₀.value G = g₀.val)
    (v1 : b₁.value G = g₁.val) (v2 : u.value G = v.val) (vy : y.value (theory G.odd A 0) = δ.val)
    {N : ℕ} (hN : Finite.vertexBound P (bulkLift ((steps b₀ b₁).add (.plain u))) ≤ N)
    (hN' : Finite.vertexBound P (bulkLift (steps b₀ b₁)) ≤ N) :
    (eta hd (g₀ + v) (g₁ + v) δ).val - (eta hd g₀ g₁ δ).val =
      ((wallLabels G A).evaluate (1/2)).rTensor R ((-1 : ℂ)^(h+t) •
        Finite.orderedEta G.withStep A P.hbar (bulkLift (.plain u)) (withSource t y) N) := by
  have p : Presents G A P y δ.val := ⟨hf.homogeneous, hf.small, vy⟩
  have m0 := steps_homogeneous hf.homogeneous₀ hf.homogeneous₁
  have s0 := steps_small hf.small₀ hf.small₁
  have e1 := eta_step_ordered hG hA hd (g₀ := g₀) (g₁ := g₁) (δ := δ) m0 s0
    ((steps_coreAt_value b₀ b₁ 0).trans (by rw [v0]; module))
    ((steps_coreAt_value b₀ b₁ 1).trans (by rw [v0, v1]; module)) p hN'
  have e2 := eta_step_ordered hG hA hd (g₀ := g₀ + v) (g₁ := g₁ + v) (δ := δ)
    (β := (steps b₀ b₁).add (.plain u)) (StepFamily.homogeneous_add m0
      (StepFamily.plain_homogeneous (bulkLabels G) m2)) (Sum.forall.mpr ⟨s0, s2⟩)
    ((StepFamily.coreAt_add G _ _ 0).trans (by
      rw [steps_coreAt_value, StepFamily.plain_coreAt, v0, v2, Submodule.coe_add]
      module))
    ((StepFamily.coreAt_add G _ _ 1).trans (by
      rw [steps_coreAt_value, StepFamily.plain_coreAt, v0, v1, v2, Submodule.coe_add]
      module)) p hN
  rw [e1, e2, bulkLift, StepFamily.lift_add, Finite.orderedEta_attached
    (attached_lift h0 h1 hu hy) (by omega), ← map_sub]
  refine congrArg _ ?_
  rw [smul_add]
  abel

/-- **A bulk coupling which is attached to the wall.** Let no word of `g₀`, `g₁` and `δ` contain a
letter of type `b`, and let the words of `v` be attached (`attachedWords`). If `v` is added to the
bulk coupling on both sides, the change of the vector field on the coupling of the wall does not
depend on `g₀` and `g₁`. So it is the change for `g₀ = g₁ = 0`, which is given by statement D12. -/
theorem eta_add_attached (h₀ : g₀.val ∈ smallSpan G P (wordsWithout b (h+0)))
    (h₁ : g₁.val ∈ smallSpan G P (wordsWithout b (h+0)))
    (hv : v.val ∈ smallSpan G P (attachedWords G b)) (hδ : LettersFrom {i | ¬b i} δ) :
    (eta hd (g₀ + v) (g₁ + v) δ).val - (eta hd g₀ g₁ δ).val =
      (FiniteCoupling.eta hd one_pos v δ).val - (FiniteCoupling.eta hd one_pos 0 δ).val := by
  obtain ⟨y, hy, hy'⟩ := hδ
  obtain ⟨u, k2, m2, s2, v2⟩ := exists_family G P v.prop hv
  obtain ⟨b₀, k0, m0, s0, v0⟩ := exists_family G P g₀.prop h₀
  obtain ⟨b₁, k1, m1, s1, v1⟩ := exists_family G P g₁.prop h₁
  let z : Family ι (h+0) R := noWords
  let N := max (max (Finite.vertexBound P (bulkLift ((steps b₀ b₁).add (.plain u))))
    (Finite.vertexBound P (bulkLift (steps b₀ b₁))))
      (max (Finite.vertexBound P (bulkLift ((steps z z).add (.plain u))))
        (Finite.vertexBound P (bulkLift (steps z z))))
  have e1 := eta_attached_sum hG hA hd k0 k1 k2 hy'
    ⟨m0, m1, s0, s1, hy.homogeneous, hy.small⟩ m2 s2 v0 v1 v2 hy.value_eq (N := N)
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have e2 := eta_attached_sum hG hA hd (b₀ := z) (b₁ := z) (g₀ := 0) (g₁ := 0) (v := v) (δ := δ)
    (fun k => k.elim) (fun k => k.elim) k2 hy' ⟨fun k => k.elim, fun k => k.elim, fun k => k.elim,
      fun k => k.elim, hy.homogeneous, hy.small⟩ m2 s2 (noWords_value G) (noWords_value G) v2
        hy.value_eq (N := N)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  rw [e1, ← e2, zero_add, eta_same hG hA hd, eta_same hG hA hd]

/-- **The change of the vector field for a wall by a bulk coupling which can be joined only once.**
Let `V` be a density of the bulk whose words have the property `AttachedLetters`, for a type `b` of
fields which do not occur in the bulk couplings `g₀` and `g₁` and in the coupling `δ` of the wall.
If `V ⊗ x` is added to the bulk coupling on both sides, the vector field on the coupling of the wall
changes by `(-1)^d x {V, δ}`, where `d` is the dimension of the bulk. -/
theorem eta_add_charge [Fintype ι] {V : Alg G.odd (h+0)} (hV : Homogeneous G.odd (h+0+(t+1)) V)
    (hs : V ∈ wordSpan G.odd (AttachedLetters G b)) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) (h₀ : g₀.val ∈ smallSpan G P (wordsWithout b (h+0)))
    (h₁ : g₁.val ∈ smallSpan G P (wordsWithout b (h+0))) (hδ : LettersFrom {i | ¬b i} δ) :
    (eta hd (g₀ + G.coupling P hV hx hx') (g₁ + G.coupling P hV hx hx') δ).val =
      (eta hd g₀ g₁ δ).val + (-1 : ℂ)^(h+0+(t+1)) •
        TensorProduct.map (chargeClass G A one_pos hV) (LinearMap.mulLeft ℂ x) δ.val := by
  obtain ⟨y, hy, hy'⟩ := id hδ
  rw [← FiniteCoupling.eta_charge hG hA hd one_pos hV hs hx hx' hy hy',
    ← eta_add_attached hG hA hd (v := G.coupling P hV hx hx') h₀ h₁ (density_mem G hV hs hx) hδ]
  abel

end Attached

end Defect.Intrinsic.Wall

end HTProof.Pairing
end
