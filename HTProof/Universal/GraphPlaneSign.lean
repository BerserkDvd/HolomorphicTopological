module

public import HTProof.Universal.GraphCollisionTimeSign
public import HTProof.Universal.GraphPlaneCorner
public import HTProof.Universal.GraphPlaneOrder

/-!
# Independence of the two marks

Layer U, statement U7. The outer time generator crosses the inner
time monomial, which has degree a. This contributes exactly the
additional sign needed to recover the full time shuffle.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Grassmann

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)

theorem inK_corner (i : Fin b) (e : Fin (a + 1)) :
    S.inK (cornerSet (S.eout i) (S.ein e)) = Finset.univ.erase e := by
  ext j
  simp [inK, cornerSet, S.ein_ne_eout, S.ein_injective.eq_iff]

theorem outK_corner (i : Fin b) (e : Fin (a + 1)) :
    S.outK (cornerSet (S.eout i) (S.ein e)) = Finset.univ.erase i := by
  ext j
  simp [outK, cornerSet, (S.ein_ne_eout e j).symm, S.eout_injective.eq_iff]

include hE in
theorem corner_reference (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (i : Fin b) (e : Fin (a + 1)) :
    cornerCoeff (S.eout i) (S.ein e)
      (Grassmann.ext S.ein (monomial (Finset.univ.erase e)) *
        Grassmann.ext S.eout (monomial (Finset.univ.erase i))) =
      (-1 : ℂ) ^ a * (-1) ^ crossings E Eᶜ *
        (coeff Finset.univ (θ e * monomial (Finset.univ.erase e)) *
         coeff Finset.univ (θ i * monomial (Finset.univ.erase i))) := by
  let x := monomial (Finset.univ.erase e)
  let y := monomial (Finset.univ.erase i)
  have hc : θ (S.eout i) * Grassmann.ext S.ein x =
      (-1 : ℂ) ^ a • (Grassmann.ext S.ein x * θ (S.eout i)) := by
    obtain ⟨l,hl,he⟩ := ext_monomial_list S.ein_injective (Finset.univ.erase e)
    have h := commute_θ_lists [S.eout i] l
    simpa [x, he, hl] using h
  change coeff Finset.univ (θ (S.ein e) * (θ (S.eout i) *
    (Grassmann.ext S.ein x * Grassmann.ext S.eout y))) = _
  rw [← mul_assoc (θ (S.eout i)), hc, smul_mul_assoc, mul_smul_comm, map_smul,
    smul_eq_mul, mul_assoc (Grassmann.ext S.ein x), ← ext_θ S.eout_injective,
    ← map_mul (Grassmann.ext S.eout), S.coeff_marked_product hE hi ho, mul_assoc]

include hE in
theorem corner_koszul (hi : StrictMono S.ein) (ho : StrictMono S.eout) (h : S.InBlockOrder)
    (H T : ℕ) (i : Fin b) (e : Fin (a + 1)) :
    let K := cornerSet (S.eout i) (S.ein e)
    cornerCoeff (S.eout i) (S.ein e) (monomial K) * S.koszul H T K =
      (-1 : ℂ) ^ (a * ((H + T) * r)) * ((-1 : ℂ) ^ a * (-1) ^ crossings E Eᶜ *
        (coeff Finset.univ (θ e * monomial (Finset.univ.erase e)) *
         coeff Finset.univ (θ i * monomial (Finset.univ.erase i)))) := by
  intro K
  rw [S.koszul_anchored h, mul_left_comm, ← cornerCoeff_eq (S.ein_ne_eout e i).symm]
  unfold K
  rw [S.inK_corner, S.outK_corner, S.corner_reference hE hi ho]
  simp

def pairExponent (H T a r : ℕ) (E : Finset (Fin (m + 1))) : ℕ :=
  (H + T + 1) * crossings E Eᶜ + a * ((H + T) * r + 1)

include hE in
theorem marked_coeff_product (hi : StrictMono S.ein) (ho : StrictMono S.eout) (h : S.InBlockOrder)
    (H T : ℕ) (i : Fin b) (e : Fin (a + 1))
    (x : Grassmann (Fin (a + 1))) (y : Grassmann (Fin b)) :
    let K := cornerSet (S.eout i) (S.ein e)
    cornerCoeff (S.eout i) (S.ein e) (monomial K) *
      ((-1 : ℂ) ^ S.slotInv H T * S.koszul H T K *
        (coeff (S.inK K) x * coeff (S.outK K) y)) =
      (-1 : ℂ) ^ pairExponent H T a r E *
        (coeff Finset.univ (θ e * x) * coeff Finset.univ (θ i * y)) := by
  intro K
  have hu : (-1 : ℂ) ^ ((H + T) ^ 2 * crossings E Eᶜ) =
      (-1 : ℂ) ^ ((H + T) * crossings E Eᶜ) := by
    rw [pow_mul, pow_mul, sq, pow_mul]
    rcases Nat.even_or_odd (H + T) with he | ho'
    · simp [he.neg_one_pow]
    · simp [ho'.neg_one_pow]
  rw [← mul_assoc, mul_left_comm _ ((-1 : ℂ) ^ S.slotInv H T),
    S.corner_koszul hE hi ho h H T i e, S.slotInv_eq hE, hu,
    coeff_univ_θ_mul e x, coeff_univ_θ_mul i y]
  unfold K pairExponent
  rw [S.inK_corner, S.outK_corner, Nat.add_mul (H + T) 1, one_mul, Nat.mul_add a, mul_one,
    pow_add, pow_add, pow_add]
  ac_rfl

end HTProof.Graph.Split
