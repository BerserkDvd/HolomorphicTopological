module

public import HTProof.Fields.IntrinsicVolumePhase
public import HTProof.Fields.WickAction
public import HTProof.Universal.IntrinsicWickOrder

/-!
# The signs of Wick's theorem as combinations of characters

Layer F, for statement D8 of `SPEC.md`, section 7. The signs used in the proof of existence,
`volumeOrientation` and `faceOrientation`, are not the signs `mixedOrder` and `mixedMaster` of
Wick's theorem. For a graph with `b` bulk vertices, `x` bulk edges, `y` defect edges and at least
one defect vertex, the sign of Wick's theorem is the sign of the proof times a linear combination of
two characters `u^b α^x β^y` (`mixedOrder_characters`, `mixedMaster_characters`). Each character
belongs to a theory with rescaled couplings and pairings (`IntrinsicScaled.lean`). The numbers `u`,
`α` and `β` are `couplingFactor`, `bulkFactor` and `defectFactor`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Graph.Defect.Intrinsic Operator.PairingData
open Complex (I)
open scoped Classical

variable {n m : ℕ} (D : Finset (Fin n)) (F : Finset (Fin m)) (h t r s : ℕ)

/-- The factor of the bulk coupling in the rescaled theory. -/
def couplingFactor (κ : ℂ) : ℂ :=
  if Even (h+r+(t+s)) then if Even (h+t) then 1 else (-1) ^ ((h+r+(t+s)) / 2)
  else if Even (h+t) then κ * (-1) ^ ((h+r+(t+s)) / 2 + 1) else 1

/-- The factor of the bulk pairing in the rescaled theory. -/
def bulkFactor (κ : ℂ) : ℂ :=
  if Even (h+r+(t+s)) then if Even (h+t) then κ else (-1) ^ ((h+r+(t+s)) / 2 + 1)
  else if Even (h+t) then (-1) ^ ((h+r+(t+s)) / 2) else 1

/-- The factor of the pairing of the defect fields in the rescaled theory. -/
def defectFactor (κ : ℂ) : ℂ := if Even (h+t) then κ else 1

/-- The sign `(-1)^(k(k-1)/2)` as a combination of the characters `i^k` and `(-i)^k`. -/
theorem choose_characters (k : ℕ) :
    (1 - I) / 2 * I ^ k + (1 + I) / 2 * (-I) ^ k = (-1) ^ k.choose 2 := by
  rw [wick_characters, Nat.choose_two_right]

/-- The sign `(-1)^(k(k+1)/2)` as a combination of the characters `i^k` and `(-i)^k`. -/
theorem choose_succ_characters (k : ℕ) :
    (1 + I) / 2 * I ^ k + (1 - I) / 2 * (-I) ^ k = (-1) ^ (k + 1).choose 2 := by
  rw [master_characters, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

variable {D} (B : Graph n m)

/-- For a graph with a defect vertex `reducedBulk` is the number of the bulk vertices. -/
theorem reducedBulk_mixed (hD : D.Nonempty) : reducedBulk D = Dᶜ.card := by
  rw [reducedBulk, ite_eq_left hD, add_zero]

/-- The signs of the proof of existence for a graph with a defect vertex, in the four cases of the
parities of the dimensions. -/
theorem sign_cases (hD : D.Nonempty) (face : ℕ) : sign D F face h t r s = wickPhase F h t r s *
    if Even (h+r+(t+s)) then
      if Even (h+t) then 1 else
        ((-1) ^ ((h+r+(t+s)) / 2)) ^ Dᶜ.card * ((-1) ^ ((h+r+(t+s)) / 2 + 1)) ^ Fᶜ.card *
          (-1) ^ (D.card * Fᶜ.card + (Fᶜ.card + face).choose 2)
    else if Even (h+t) then
        ((-1) ^ ((h+r+(t+s)) / 2 + 1)) ^ Dᶜ.card * ((-1) ^ ((h+r+(t+s)) / 2)) ^ Fᶜ.card *
          (-1) ^ (Dᶜ.card + face).choose 2
      else 1 := by
  have hs : Even (h+r+(t+s)) ↔ (Even (h+t) ↔ Even (r+s)) := by
    rw [show h+r+(t+s) = h+t+(r+s) by omega, Nat.even_add]
  rw [sign, mul_comm, bulkPhase, countPhase, reducedBulk_mixed hD, correctionPower]
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s))
  · have hc : Even (r+s) := (hs.mp hd).mp hp
    simp only [hp, hd, ite_true, (hc.mul_right _).neg_one_pow, (hd.mul_right _).neg_one_pow,
      one_mul]
  · have hc : Odd (r+s) := Nat.not_even_iff_odd.mp fun hc => hd (hs.mpr ⟨fun _ => hc, fun _ => hp⟩)
    have hd' := Nat.not_even_iff_odd.mp hd
    simp only [hp, hd, ite_true, ite_false, pow_mul (-1 : ℂ), hc.neg_one_pow, hd'.neg_one_pow,
      pow_add (-1 : ℂ) (_ * _)]
  · have hc : Odd (r+s) := Nat.not_even_iff_odd.mp fun hc => hp ((hs.mp hd).mpr hc)
    simp only [hp, hd, ite_true, ite_false, Nat.not_even_iff_odd.mpr hc,
      pow_mul (-1 : ℂ) (r+s), hc.neg_one_pow, pow_add (-1 : ℂ) (_ / 2 * _),
      pow_mul (-1 : ℂ) (_ / 2), pow_mul (-1 : ℂ) (_ / 2 + 1)]
  · have hc : Even (r+s) := by
      by_contra hc
      exact hd (hs.mpr ⟨fun h => absurd h hp, fun h => absurd h hc⟩)
    simp only [hp, hd, ite_false, hc, ite_true, (hc.mul_right _).neg_one_pow, one_mul]

/-- The square of a power of a sign. -/
theorem sign_pow_sq (i k : ℕ) : ((-1 : ℂ) ^ i) ^ k * ((-1) ^ i) ^ k = 1 := by
  rw [← pow_mul, Koszul.negOne_sq]

/-- **The sign of Wick's theorem is a combination of characters** times the sign in the proof of
existence. -/
theorem mixedOrder_characters (hD : D.Nonempty) : mixedOrder D F h t r s =
    volumeOrientation h t r s D B F *
      ((1 - I) / 2 * (couplingFactor h t r s I ^ Dᶜ.card *
          (bulkFactor h t r s I ^ Fᶜ.card * defectFactor h t I ^ F.card)) +
        (1 + I) / 2 * (couplingFactor h t r s (-I) ^ Dᶜ.card *
          (bulkFactor h t r s (-I) ^ Fᶜ.card * defectFactor h t (-I) ^ F.card))) := by
  rw [volumeOrientation, sign_cases F h t r s hD, mixedOrder, mul_assoc]
  congr 1
  unfold evenEdges oddVertices couplingFactor bulkFactor defectFactor
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s)) <;>
    simp only [hp, hd, ite_true, ite_false, add_zero, zero_add, mul_zero, one_pow, one_mul, mul_one]
  · rw [← choose_characters, pow_add, pow_add]
    ring
  · have h₁ := sign_pow_sq ((h+r+(t+s)) / 2 + 1) Dᶜ.card
    have h₂ := sign_pow_sq ((h+r+(t+s)) / 2) Fᶜ.card
    have h₃ := choose_characters (Dᶜ.card + F.card)
    rw [choose_pairs, pow_add (-1 : ℂ) (_ + _), pow_add (-1 : ℂ) (Dᶜ.card.choose 2), pow_add I,
      pow_add (-I)] at h₃
    have h₄ := Koszul.negOne_sq (Dᶜ.card.choose 2)
    rw [mul_pow, mul_pow, pow_add (-1 : ℂ) (F.card.choose 2), mul_comm F.card]
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2 + 1)) ^ Dᶜ.card = A at *
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2)) ^ Fᶜ.card = E at *
    generalize (-1 : ℂ) ^ Dᶜ.card.choose 2 = K at *
    linear_combination (-(A * A * (E * E) * K)) * h₃ -
      (A * A * (E * E) * ((-1 : ℂ) ^ F.card.choose 2 * (-1) ^ (Dᶜ.card * F.card))) * h₄ -
      (E * E * ((-1 : ℂ) ^ F.card.choose 2 * (-1) ^ (Dᶜ.card * F.card))) * h₁ -
      ((-1 : ℂ) ^ F.card.choose 2 * (-1) ^ (Dᶜ.card * F.card)) * h₂
  · have h₁ := sign_pow_sq ((h+r+(t+s)) / 2) Dᶜ.card
    have h₂ := sign_pow_sq ((h+r+(t+s)) / 2 + 1) Fᶜ.card
    rw [add_comm (Fᶜ.card.choose 2), mul_comm Fᶜ.card]
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2)) ^ Dᶜ.card = E at *
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2 + 1)) ^ Fᶜ.card = A at *
    generalize (-1 : ℂ) ^ (D.card * Fᶜ.card + Fᶜ.card.choose 2) = K
    linear_combination (-(A * A * K)) * h₁ - K * h₂
  · simp
    ring

/-- **The sign of the anomaly is a combination of characters** times the sign in the proof of
existence. -/
theorem mixedMaster_characters (hD : D.Nonempty) : mixedMaster D F h t r s =
    faceOrientation h t r s D B F *
      (-((1 + I) / 2) * (couplingFactor h t r s I ^ Dᶜ.card *
          (bulkFactor h t r s I ^ Fᶜ.card * defectFactor h t I ^ F.card)) +
        -((1 - I) / 2) * (couplingFactor h t r s (-I) ^ Dᶜ.card *
          (bulkFactor h t r s (-I) ^ Fᶜ.card * defectFactor h t (-I) ^ F.card))) := by
  rw [faceOrientation, sign_cases F h t r s hD, mixedMaster, mul_assoc, ← mul_neg]
  congr 1
  unfold evenEdges oddVertices couplingFactor bulkFactor defectFactor
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s)) <;>
    simp only [hp, hd, ite_true, ite_false, add_zero, zero_add, mul_zero, one_pow, one_mul, mul_one]
  · rw [← choose_succ_characters, pow_add, pow_add]
    ring
  · have h₁ := sign_pow_sq ((h+r+(t+s)) / 2 + 1) Dᶜ.card
    have h₂ := sign_pow_sq ((h+r+(t+s)) / 2) Fᶜ.card
    have h₃ := choose_succ_characters (Dᶜ.card + F.card)
    have h₅ : (Dᶜ.card + F.card + 1).choose 2 =
        (Dᶜ.card + 1).choose 2 + ((F.card + 1).choose 2 + Dᶜ.card * F.card) := by
      have a := choose_pairs (Dᶜ.card + 1) F.card
      have b := choose_pairs F.card 1
      rw [show Nat.choose 1 2 = 0 from rfl] at b
      rw [show Dᶜ.card + F.card + 1 = Dᶜ.card + 1 + F.card by omega, a, b]
      ring
    rw [h₅, pow_add (-1 : ℂ) ((Dᶜ.card + 1).choose 2), pow_add (-1 : ℂ) ((F.card + 1).choose 2),
      pow_add I, pow_add (-I)] at h₃
    have h₄ := Koszul.negOne_sq ((Dᶜ.card + 1).choose 2)
    rw [mul_pow, mul_pow, pow_add (-1 : ℂ) ((F.card + 1).choose 2), mul_comm F.card]
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2 + 1)) ^ Dᶜ.card = A at *
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2)) ^ Fᶜ.card = E at *
    generalize (-1 : ℂ) ^ (Dᶜ.card + 1).choose 2 = K at *
    linear_combination (A * A * (E * E) * K) * h₃ +
      (A * A * (E * E) * ((-1 : ℂ) ^ (F.card + 1).choose 2 * (-1) ^ (Dᶜ.card * F.card))) * h₄ +
      (E * E * ((-1 : ℂ) ^ (F.card + 1).choose 2 * (-1) ^ (Dᶜ.card * F.card))) * h₁ +
      ((-1 : ℂ) ^ (F.card + 1).choose 2 * (-1) ^ (Dᶜ.card * F.card)) * h₂
  · have h₁ := sign_pow_sq ((h+r+(t+s)) / 2) Dᶜ.card
    have h₂ := sign_pow_sq ((h+r+(t+s)) / 2 + 1) Fᶜ.card
    rw [add_comm ((Fᶜ.card + 1).choose 2), mul_comm Fᶜ.card]
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2)) ^ Dᶜ.card = E at *
    generalize ((-1 : ℂ) ^ ((h+r+(t+s)) / 2 + 1)) ^ Fᶜ.card = A at *
    generalize (-1 : ℂ) ^ (D.card * Fᶜ.card + (Fᶜ.card + 1).choose 2) = K
    linear_combination (A * A * K) * h₁ + K * h₂
  · simp
    ring

end HTProof.Pairing.Defect.Intrinsic
end
