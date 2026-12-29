module

public import HTProof.Fields.IntrinsicWeightOrdered
public import HTProof.Fields.Wall.DifferenceTuples
public import HTProof.Fields.Wall.VectorField

/-!
# The sum over graphs for a bulk coupling and a difference of couplings

Layer D, for statement D13 of `SPEC.md`. The words `y` present the coupling on the wall, and the
words `w` present the difference `g₁ - g₀` of the couplings of the bulk above and below it.

**Unpaired fields.** Let `b`, `w` and `y` be as in `DifferenceTuples.lean`, so that all letters of
`w` are from a set of fields no two of which are paired. In the theory with the additional letters
`e` and `f` the sum over the graphs with vertices in the bulk and on the wall consists of the single
edges between a word of `b` and a word of `y`, and of the edges from a letter `e` to the source
(`mixed_sum`). At `e = 1/2` the second part is the restriction to the wall of the difference of the
two couplings of the bulk, with the sign `(-1)^(h+t)` (`mixed_value`). So the vector field for a
wall is this restriction plus a sum over graphs which does not depend on the words `w` (`eta_sum`,
`tupleValue_congr`).

**The mean value.** Let `b` present the mean value `½ (g₀ + g₁)` of any two couplings of the bulk.
In the coupling `½ (g₀ + g₁) + e (g₁ - g₀)` the letter `e` is the function which is `-1/2` below the
wall and `1/2` above it. By `eta_mean` the vector field for the wall is the value for `e = 0` of the
sum over graphs of statement D12 for the words of this coupling and for the words `y` together with
the source of `e`. So only the graphs in which all letters `e` are contracted contribute.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData JetWord
open MvPolynomial (C)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

section Sums

variable {S : Set ι} {b w : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}

/-- A sum over the pairs of terms of two kinds. -/
theorem sum_two {α β M : Type} [Fintype α] [Fintype β] [AddCommGroup M] [Module ℂ M]
    (T : (Fin 2 → α ⊕ β) → M) (h1 : ∀ i i', T ![.inl i, .inl i'] = 0)
    (h2 : ∀ j j', T ![.inr j, .inr j'] = 0)
    (h3 : ∀ i j, T ![.inr j, .inl i] = T ![.inl i, .inr j]) :
    (2 : ℂ)⁻¹ • ∑ e, T e = ∑ i, ∑ j, T ![.inl i, .inr j] := by
  rw [← (finTwoArrowEquiv (α ⊕ β)).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, finTwoArrowEquiv_symm_apply, h1, h2, h3, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_comm (f := fun j i => T ![.inl i, .inr j]), ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (hS : SeparatedLetters G S b w y) (h0 : b.Homogeneous G P (h+0+(t+1)))
  (h1 : w.Homogeneous G P (h+0+(t+1))) (h2 : y.Homogeneous (theory G.odd A 0) P (h+t))

include h0 h1 in
theorem withDifference_homogeneous :
    (bulkLift (withDifference b w)).Homogeneous G.withStep P (h+0+(t+1)) :=
  StepFamily.homogeneous_add (StepFamily.plain_homogeneous (bulkLabels G) h0)
    (letter_homogeneous h1 _)

include h2 in
theorem withSource_homogeneous :
    (withSource t y).Homogeneous (theory G.withStep.odd A 0) P (h+t) :=
  (StepFamily.plain_homogeneous (wallLabels G A) h2).add (source_homogeneous 1)

include hG hA hd hS h0 h1 h2

/-- **The sum over the graphs with vertices of both kinds**: the single edges between a word of `b`
and a word of `y`, and the edges from a letter `e` to the source. -/
theorem mixed_sum {N : ℕ} (hN : 3 ≤ N) : ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ e : Fin (k+2) → (withDifference b w).Index ⊕ (withSource t y).Index,
        tupleValue G A b w y P.hbar e =
    ∑ k : b.Index, ∑ j : y.Index, tupleValue G A b w y P.hbar ![.inl (.inl k), .inr (.inl j)] +
      ∑ k : w.Index, ∑ j : (source ι κ R h t 1).Index,
        tupleValue G A b w y P.hbar ![.inl (.inr k), .inr (.inr j)] := by
  let T (e : Fin 2 → (withDifference b w).Index ⊕ (withSource t y).Index) :=
    tupleValue G A b w y P.hbar e
  have t0 (e : Fin 2 → (withDifference b w).Index ⊕ (withSource t y).Index)
      (he : ¬((marked e).Nonempty ∧ (marked e)ᶜ.Nonempty)) : T e = 0 := dite_eq_right he
  have t1 (i i') : T ![.inl i, .inl i'] = 0 := t0 _ fun ⟨⟨v, hv⟩, _⟩ => by
    have := (Finset.mem_filter.mp hv).2
    fin_cases v <;> exact Bool.false_ne_true this
  have t2 (j j') : T ![.inr j, .inr j'] = 0 := t0 _ fun ⟨_, ⟨v, hv⟩⟩ => by
    refine Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    fin_cases v <;> rfl
  have t3 (i j) : T ![.inr j, .inl i] = T ![.inl i, .inr j] := by
    have h4 := Finite.etaTuple_perm (master_counted h t 0 1) (PairingData.withStep_compatible hG) hA
      hd one_pos (withDifference_homogeneous h0 h1) (withSource_homogeneous h2) P.hbar
        ![.inl i, .inr j] (Equiv.swap 0 1)
    refine Eq.trans (congrArg T ?_) h4
    funext v
    fin_cases v <;> rfl
  have t4 (k : b.Index) : ∑ j, T ![.inl (.inl k), .inr j] =
      ∑ j : y.Index, T ![.inl (.inl k), .inr (.inl j)] :=
    (Fintype.sum_sum_type _).trans ((congrArg (_ + ·)
      (Finset.sum_eq_zero fun j _ => tupleValue_common hS P.hbar k j)).trans (add_zero _))
  have t5 (k : w.Index) : ∑ j, T ![.inl (.inr k), .inr j] =
      ∑ j : (source ι κ R h t 1).Index, T ![.inl (.inr k), .inr (.inr j)] :=
    (Fintype.sum_sum_type _).trans ((congrArg (· + _)
      (Finset.sum_eq_zero fun j _ => tupleValue_difference hS P.hbar k j)).trans (zero_add _))
  have t6 : (2 : ℂ)⁻¹ • ∑ e, T e = ∑ k : b.Index, ∑ j : y.Index, T ![.inl (.inl k), .inr (.inl j)] +
      ∑ k : w.Index, ∑ j : (source ι κ R h t 1).Index, T ![.inl (.inr k), .inr (.inr j)] :=
    (sum_two T t1 t2 t3).trans ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => t4 k) (Finset.sum_congr rfl fun k _ => t5 k)))
  rw [Finset.sum_eq_single 0, show Nat.factorial (0+2) = 2 from rfl, Nat.cast_ofNat]
  · exact t6
  · intro k _ hk
    rw [Finset.sum_eq_zero fun e _ => tupleValue_higher hS _ (by omega) e, smul_zero]
  · exact fun h4 => (h4 (Finset.mem_range.mpr (by omega))).elim

omit hG hA hd h0 h2 in
/-- The term of a word `e w` and the source. -/
theorem difference_term (x : ℂ) (k : w.Index) (j : (source ι κ R h t 1).Index) :
    (-1 : ℂ)^(h+t) • ((wallLabels G A).evaluate x).rTensor R
      (tupleValue G A b w y P.hbar ![.inl (.inr k), .inr (.inr j)]) =
        (-1 : ℂ)^(h+t) • (restrictClass G A (G.wordClass (w.word k)) ⊗ₜ[ℂ] w.coeff k) := by
  have h3 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty ∧
      (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [tupleValue_two hS P.hbar (.inr k) (.inr j) h3.1 h3.2.1]
  exact (source_term h3.1 h3.2.1 h3.2.2 x 1 (w.word k) (w.parity k) (w.coeff k) (h1 k).1).trans
    (congrArg _ (one_smul ℂ _))

/-- The value for `e = x` of the sum over the graphs with vertices of both kinds. -/
theorem mixed_value (x : ℂ) {N : ℕ} (hN : 3 ≤ N) :
    (-1 : ℂ)^(h+t) • ((wallLabels G A).evaluate x).rTensor R (∑ k ∈ Finset.range (N-2),
      (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → (withDifference b w).Index ⊕
        (withSource t y).Index, tupleValue G A b w y P.hbar e) =
    (-1 : ℂ)^(h+t) • ((wallLabels G A).evaluate x).rTensor R (∑ k : b.Index, ∑ j : y.Index,
        tupleValue G A b w y P.hbar ![.inl (.inl k), .inr (.inl j)]) +
      (-1 : ℂ)^(h+t) • (restrictClass G A).rTensor R (w.value G) := by
  have h3 : (restrictClass G A).rTensor R (w.value G) =
      ∑ i, restrictClass G A (G.wordClass (w.word i)) ⊗ₜ[ℂ] w.coeff i :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => LinearMap.rTensor_tmul _ _ _ _)
  rw [mixed_sum hG hA hd hS h0 h1 h2 hN, map_add, smul_add, h3]
  refine congrArg₂ (· + ·) rfl ?_
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.smul_sum, Finset.sum_congr rfl fun j _ => difference_term hS h1 x k j]
  exact Fintype.sum_unique (ι := Unit) _

omit hG hA hd h0 h1 h2 in
/-- The edges between words of `b` and of `y` do not depend on the words `w`. -/
theorem tupleValue_congr {w' : Family ι (h+0) R} (hS' : SeparatedLetters G S b w' y) (k : b.Index)
    (j : y.Index) : tupleValue (t := t) G A b w y P.hbar ![.inl (.inl k), .inr (.inl j)] =
      tupleValue G A b w' y P.hbar ![.inl (.inl k), .inr (.inl j)] := by
  have h3 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty := by decide
  exact (tupleValue_two hS P.hbar (.inl k) (.inl j) h3.1 h3.2).trans
    (tupleValue_two hS' P.hbar (.inl k) (.inl j) h3.1 h3.2).symm

omit hG hA hd h0 h1 h2 in
/-- The edges between words of `b` and of `y` do not depend on further words `u` of the bulk. -/
theorem tupleValue_add {u : Family ι (h+0) R} (hS' : SeparatedLetters G S (b.add u) w y)
    (k : b.Index) (j : y.Index) :
    tupleValue (t := t) G A (b.add u) w y P.hbar ![.inl (.inl (.inl k)), .inr (.inl j)] =
      tupleValue G A b w y P.hbar ![.inl (.inl k), .inr (.inl j)] := by
  have h3 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty := by decide
  exact (tupleValue_two hS' P.hbar (.inl (.inl k)) (.inl j) h3.1 h3.2).trans
    (tupleValue_two hS P.hbar (.inl k) (.inl j) h3.1 h3.2).symm

end Sums

section Coupling

variable {S : Set ι} {b w : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}
  (h0 : b.Homogeneous G P (h+0+(t+1))) (h1 : w.Homogeneous G P (h+0+(t+1))) (s0 : b.Small P)
  (s1 : w.Small P) {δ : FiniteCoupling G A P} (hy : Presents G A P y δ.val)

/-- The couplings of the theory with the additional letters which are given by the words of `b` and
`e w` in the bulk and by those of `y` and the source on the wall. -/
def differenceCoupling : StepCoupling G A P :=
  plainWall (b := withDifference b w) (withDifference_homogeneous h0 h1)
    (Sum.forall.mpr ⟨s0, s1⟩) hy.homogeneous hy.small

/-- The value of the bulk coupling for `e = z`. -/
theorem differenceCoupling_value (z : ℂ) :
    ((differenceCoupling h0 h1 s0 s1 hy).bulkAt z).val = b.value G + z • w.value G := by
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (Family.value G) (StepFamily.plain_coreAt b z)
  · refine Eq.trans ?_ (Finset.smul_sum).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ((StepFamily.letter 1 w).word k).value z = z :=
      (oneLetter_value _ _ z).trans (by rw [MvPolynomial.constantCoeff_C, one_mul])
    exact (congrArg (fun a : ℂ => G.wordClass (w.word k) ⊗ₜ[ℂ] (a • w.coeff k)) h2).trans
      (tmul_smul _ _ _)

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (hS : SeparatedLetters G S b w y) {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} (v0 : b.value G = g₀.val)
  (v1 : w.value G = g₁.val - g₀.val)

include h0 h1 s0 s1 hy hG hA hd hS v0 v1

/-- **The vector field as a sum over graphs.** Only the last term depends on the difference of the
two couplings of the bulk. -/
theorem eta_sum {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift (withDifference b w)) ≤ N) (hN' : 3 ≤ N) :
    (eta hd g₀ g₁ δ).val = ((wallLabels G A).evaluate (1/2)).rTensor R
      ((theory G.withStep.odd A 0).finiteEta hd (loopSign (h+t) • P.hbar) (withSource t y).word
        (withSource t y).parity (withSource t y).coeff N) +
      ((-1 : ℂ)^(h+t) • ((wallLabels G A).evaluate (1/2)).rTensor R (∑ k : b.Index,
        ∑ j : y.Index, tupleValue G A b w y P.hbar ![.inl (.inl k), .inr (.inl j)]) +
          (-1 : ℂ)^(h+t) • (restrictClass G A).rTensor R (g₁.val - g₀.val)) := by
  let X := differenceCoupling h0 h1 s0 s1 hy
  have e0 : X.bulkAt 0 = g₀ := Subtype.ext ((differenceCoupling_value h0 h1 s0 s1 hy 0).trans
    (by rw [v0]; module))
  have e1 : X.bulkAt 1 = g₁ := Subtype.ext ((differenceCoupling_value h0 h1 s0 s1 hy 1).trans
    (by rw [v0, v1]; module))
  have e2 : X.wallAt (1/2) = δ := plainWall_wallAt _ _ hy _
  have e3 := eta_of_step hG hA hd X
  rw [e0, e1, e2] at e3
  have e5 := X.wallEta_eq hA hd (noWords_value _) (noWords_value _) 1 hN
  rw [← v1, ← mixed_value hG hA hd hS h0 h1 hy.homogeneous (1/2) hN', ← map_smul, ← map_add, ← e3]
  exact congrArg _ e5

end Coupling

/-! ### The mean value of the two couplings -/

section Mean

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)

include hG hA

/-- **The vector field for a wall as a sum over graphs in which all letters `e` are contracted.**
The words of `b` present the mean value of the couplings `g₀` below the wall and `g₁` above it, the
words of `w` present the difference `g₁ - g₀`, and the words of `y` present the coupling on the
wall. -/
theorem eta_mean {b w : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}
    (h0 : b.Homogeneous G P (h+0+(t+1))) (h1 : w.Homogeneous G P (h+0+(t+1))) (s0 : b.Small P)
    (s1 : w.Small P) {δ : FiniteCoupling G A P} (hy : Presents G A P y δ.val)
    {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} (v0 : b.value G = (2 : ℂ)⁻¹ • (g₀.val + g₁.val))
    (v1 : w.value G = g₁.val - g₀.val) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift (withDifference b w)) ≤ N) :
    (eta hd g₀ g₁ δ).val = ((wallLabels G A).evaluate 0).rTensor R
      (Finite.eta (G := G.withStep) (A := A) P.hbar (bulkLift (withDifference b w))
        (withSource t y) hd one_pos N) := by
  let X := differenceCoupling h0 h1 s0 s1 hy
  have e0 : X.bulkAt (0 - 1/2) = g₀ := Subtype.ext ((differenceCoupling_value h0 h1 s0 s1 hy
    (0 - 1/2)).trans (by rw [v0, v1]; module))
  have e1 : X.bulkAt (0 + 1/2) = g₁ := Subtype.ext ((differenceCoupling_value h0 h1 s0 s1 hy
    (0 + 1/2)).trans (by rw [v0, v1]; module))
  have e2 : X.wallAt 0 = δ := plainWall_wallAt _ _ hy _
  have e3 := eta_of_step_at hG hA hd X 0
  rw [e0, e1, e2] at e3
  rw [← e3]
  exact congrArg _ (X.wallEta_eq hA hd (noWords_value _) (noWords_value _) 1 hN)

end Mean

end HTProof.Pairing.Defect.Intrinsic.Wall
end
