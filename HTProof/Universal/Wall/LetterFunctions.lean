module

public import HTProof.Universal.Wall.HeightFunctions

/-!
# The limit of the functions of the additional letters

Layer U, for statement D13 of `SPEC.md`. A letter `P(∂) e`, evaluated on the test function `E` or
joined to a source on the wall, gives the function `letterWeight L j E P` of the position of its
vertex (`LetterWeights.lean`). The polynomial `P` in the holomorphic derivatives preserves the
convergence `LocalLimit` of the test functions `E` (`LocalLimit.applyJet`). On a function of the
height it is the multiplication with the constant term `P(0)`, because the holomorphic derivatives
are along the wall (`applyJet_plateauLimit`). So for `E = m + ½ j erf(u/√L)`, the limit of the test
functions `plateau L j m k`, the letter gives `P(0) (m + ½ j sign u)`, and its slope vanishes: the
slope of the jump cancels the differential of `E` (`letterWeight_plateauLimit`,
`letterSlope_plateauLimit`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Filter Topology
open scoped Classical

variable {H T : ℕ}

section Limits
variable {f : ℕ → Space H T → ℂ} {g : Space H T → ℂ}

theorem LocalLimit.spaceDeriv (hf : LocalLimit f g) (a : Fin H) :
    LocalLimit (fun k => HTProof.spaceDeriv a (f k)) (HTProof.spaceDeriv a g) :=
  (((hf.deriv (Pi.single a 1, 0)).add
    ((hf.deriv (Pi.single a (-Complex.I), 0)).const_mul Complex.I)).const_mul (1/2)).congr
      (fun _ _ => by unfold HTProof.spaceDeriv; ring) fun _ => by unfold HTProof.spaceDeriv; ring

theorem LocalLimit.spaceDerivs (l : List (Fin H)) (hf : LocalLimit f g) :
    LocalLimit (fun k => l.foldl (fun f a => HTProof.spaceDeriv a f) (f k))
      (l.foldl (fun f a => HTProof.spaceDeriv a f) g) := by
  induction l generalizing f g with
  | nil => exact hf
  | cons a l ih => exact ih (hf.spaceDeriv a)

/-- A polynomial in the holomorphic derivatives preserves the convergence. -/
theorem LocalLimit.applyJet (hf : LocalLimit f g) (P : MvPolynomial (Fin H) ℂ) :
    LocalLimit (fun k => HTProof.applyJet P (f k)) (HTProof.applyJet P g) :=
  .sum _ fun p _ => (hf.spaceDerivs (Finsupp.toMultiset p).toList).const_mul (P.coeff p)

end Limits

variable {h t : ℕ}

/-! ### Functions of the height -/

/-- The derivative of a function of the height. -/
theorem hasFDerivAt_height {φ : ℝ → ℂ} {φ' : ℂ} {x : Space (h+0) (t+1)}
    (hd : HasDerivAt φ φ' (height x)) :
    HasFDerivAt (fun y => φ (height y)) ((ContinuousLinearMap.toSpanSingleton ℝ φ').comp heightMap)
      x := hd.hasFDerivAt.comp x heightMap.hasFDerivAt

/-- A function of the height has a slope only in the direction of the height. -/
theorem spaceSlope_height {φ : ℝ → ℂ} {φ' : ℂ} {x : Space (h+0) (t+1)}
    (hd : HasDerivAt φ φ' (height x)) (i : Fin (h+0) ⊕ₗ Fin (t+1)) :
    spaceSlope (fun y => φ (height y)) x i =
      if i = toLex (.inr (Fin.last t)) then φ' else 0 := by
  rw [spaceSlope, (hasFDerivAt_height hd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  revert i
  refine Lex.rec ?_
  rintro (a | b)
  · have h1 : heightMap ((frame (h+0) (t+1)).re (Sum.inlₗ (toLex (.inl a)))).1 = 0 := rfl
    have h2 : heightMap ((frame (h+0) (t+1)).im (Sum.inlₗ (toLex (.inl a)))).1 = 0 := rfl
    rw [h1, h2, ite_eq_right (by simp)]
    simp
  · have h1 : heightMap ((frame (h+0) (t+1)).re (Sum.inlₗ (toLex (.inr b)))).1 =
        (Pi.single b (1 : ℝ) : Fin (t+1) → ℝ) (Fin.last t) := rfl
    have h2 : heightMap ((frame (h+0) (t+1)).im (Sum.inlₗ (toLex (.inr b)))).1 = 0 := rfl
    rw [h1, h2]
    by_cases hb : b = Fin.last t
    · subst hb; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hb), ite_eq_right (by simpa using hb)]
      simp

variable {L : ℝ} (hL : 0 < L) (j m : ℂ)

theorem hasDerivAt_plateauLimit (hL : 0 < L) (u : ℝ) :
    HasDerivAt (fun u => m + j * (halfErf L u : ℂ)) (-(j * (jumpSlope L u : ℂ))) u := by
  have h1 := ((hasDerivAt_halfErf hL u).ofReal_comp.const_mul j).const_add m
  simpa using h1

include hL in
theorem spaceDeriv_plateauLimit (a : Fin (h+0)) :
    spaceDeriv a (plateauLimit (h := h) (t := t) L j m) = fun _ => 0 := by
  funext x
  have h1 := (hasFDerivAt_height (x := x) (hasDerivAt_plateauLimit j m hL (height x))).fderiv
  unfold plateauLimit
  rw [spaceDeriv, h1]
  have h2 (c : ℂ) : heightMap ((Pi.single a c, 0) : Space (h+0) (t+1)) = 0 := rfl
  simp [h2]

theorem spaceDerivs_zero (l : List (Fin H)) :
    l.foldl (fun f a => spaceDeriv a f) (fun _ : Space H T => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, show spaceDeriv a (fun _ : Space H T => (0 : ℂ)) = fun _ => 0 from
      funext fun x => by simp [spaceDeriv], ih]

include hL in
/-- On a function of the height a polynomial in the holomorphic derivatives is the multiplication
with its constant term. -/
theorem applyJet_plateauLimit (P : MvPolynomial (Fin (h+0)) ℂ) (x : Space (h+0) (t+1)) :
    applyJet P (plateauLimit L j m) x = MvPolynomial.constantCoeff P * plateauLimit L j m x := by
  have h1 (p : Fin (h+0) →₀ ℕ) (hp : p ≠ 0) : (Finsupp.toMultiset p).toList.foldl
      (fun f a => spaceDeriv a f) (plateauLimit (h := h) (t := t) L j m) = fun _ => 0 := by
    match hl : (Finsupp.toMultiset p).toList with
    | [] => exact (hp ((Finsupp.toMultiset_eq_iff.mp (Multiset.toList_eq_nil.mp hl)).trans
        (map_zero _))).elim
    | a :: l => rw [List.foldl_cons, spaceDeriv_plateauLimit hL, spaceDerivs_zero]
  rw [applyJet, Finset.sum_eq_single 0 (fun p _ hp => by rw [h1 p hp, mul_zero]) fun h0 => by
    rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]]
  simp [MvPolynomial.constantCoeff_eq]

/-- **The value of a letter** for `E = m + ½ j erf(u/√L)`. -/
theorem letterWeight_plateauLimit (hL : 0 < L) (P : MvPolynomial (Fin (h+0)) ℂ)
    (x : Space (h+0) (t+1)) : letterWeight L j (plateauLimit L j m) P x =
      MvPolynomial.constantCoeff P * stepValue j m x := by
  rw [letterWeight, applyJet_plateauLimit hL, plateauLimit, stepValue, jump]
  push_cast
  ring

/-- **The slope of a letter** for `E = m + ½ j erf(u/√L)` vanishes. -/
theorem letterSlope_plateauLimit (hL : 0 < L) (P : MvPolynomial (Fin (h+0)) ℂ)
    (x : Space (h+0) (t+1)) (i) : letterSlope L j (plateauLimit L j m) P x i = 0 := by
  have h1 := (hasDerivAt_plateauLimit j m hL (height x)).const_mul (MvPolynomial.constantCoeff P)
  rw [letterSlope, show applyJet P (plateauLimit (h := h) (t := t) L j m) = _ from
    funext (applyJet_plateauLimit hL j m P)]
  unfold plateauLimit
  rw [spaceSlope_height h1]
  split_ifs <;> ring

/-- The product of the functions of several letters for `E = m + ½ j erf(u/√L)`. -/
theorem lettersWeight_plateauLimit (hL : 0 < L) (S : List (MvPolynomial (Fin (h+0)) ℂ))
    (x : Space (h+0) (t+1)) : lettersWeight L j (plateauLimit L j m) S x =
      (S.map fun P => MvPolynomial.constantCoeff P * stepValue j m x).prod := by
  simp only [lettersWeight, letterWeight_plateauLimit j m hL]

theorem lettersSlope_plateauLimit (hL : 0 < L) (S : List (MvPolynomial (Fin (h+0)) ℂ))
    (x : Space (h+0) (t+1)) (i) : lettersSlope L j (plateauLimit L j m) S x i = 0 := by
  induction S with
  | nil => rfl
  | cons P S ih =>
    rw [lettersSlope, ih, letterSlope_plateauLimit j m hL, zero_mul, mul_zero, add_zero]

variable (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ))

/-- The test form with the functions of the letters for `E = m + ½ j erf(u/√L)`. -/
theorem lettersMap_plateauLimit (hL : 0 < L) :
    lettersMap (t := t) L j (plateauLimit L j m) S = weightMap (limitWeight j m S) := by
  unfold lettersMap limitWeight
  congr
  funext v x
  exact lettersWeight_plateauLimit j m hL (S v) x

/-- Its differential without the jumps at the wall. -/
theorem lettersDifferential_plateauLimit (hL : 0 < L) :
    lettersDifferential (t := t) L j (plateauLimit L j m) S =
      weightDifferential (limitWeight j m S) 0 := by
  unfold lettersDifferential limitWeight
  congr
  · funext v x
    exact lettersWeight_plateauLimit j m hL (S v) x
  · funext v x i
    exact lettersSlope_plateauLimit j m hL (S v) x i

end HTProof
end
