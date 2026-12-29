module

public import HTProof.Analysis.Dilation
public import HTProof.Analysis.PermSign

/-!
# Homogeneous elements of a Grassmann algebra

Layer A of `SPEC.md`: no graph and no field appears here. An element of a Grassmann algebra has the
parity `p` if only products of generators with a number of factors `≡ p` modulo two occur in it
(`Grassmann.HasParity`). These are the rules for sums, products, algebra maps and contractions, and
the Koszul sign for two homogeneous elements.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

open scoped Classical

set_option linter.unusedSectionVars false

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- Parity, expressed using the involution on the exterior algebra. -/
def HasParity (d : ℕ) (u : Grassmann J) : Prop :=
  dilate (-1) u = (-1 : ℂ)^d • u

theorem HasParity.zero (d : ℕ) : HasParity d (0 : Grassmann J) := by
  simp [HasParity]

theorem HasParity.add {d : ℕ} {u v : Grassmann J}
    (hu : HasParity d u) (hv : HasParity d v) : HasParity d (u+v) := by
  unfold HasParity at *
  rw [map_add,hu,hv,smul_add]

theorem HasParity.smul {d : ℕ} {u : Grassmann J} (hu : HasParity d u)
    (c : ℂ) : HasParity d (c • u) := by
  unfold HasParity at *
  rw [map_smul,hu,smul_comm]

theorem HasParity.sum {κ : Type*} {d : ℕ} (s : Finset κ) (f : κ → Grassmann J)
    (h : ∀ i ∈ s, HasParity d (f i)) : HasParity d (∑ i ∈ s, f i) := by
  unfold HasParity at *
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl h

theorem HasParity.sub {d : ℕ} {u v : Grassmann J}
    (hu : HasParity d u) (hv : HasParity d v) : HasParity d (u-v) := by
  unfold HasParity at *
  rw [map_sub,hu,hv,smul_sub]

theorem HasParity.coeff_zero {d : ℕ} {u : Grassmann J} (hu : HasParity d u)
    (I : Finset J) (hI : (-1 : ℂ)^I.card ≠ (-1)^d) : coeff I u = 0 := by
  have he := congrArg (coeff I) hu
  rw [coeff_dilate,map_smul,smul_eq_mul] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hI

theorem hasParity_of_coeff_zero {d : ℕ} {u : Grassmann J}
    (hu : ∀ I : Finset J, (-1 : ℂ)^I.card ≠ (-1)^d → coeff I u = 0) : HasParity d u := by
  refine monomial.ext_elem fun I => ?_
  change coeff I (dilate (-1) u) = coeff I ((-1 : ℂ)^d • u)
  rw [coeff_dilate,map_smul,smul_eq_mul]
  by_cases he : (-1 : ℂ)^I.card = (-1)^d
  · rw [he]
  · rw [hu I he,mul_zero,mul_zero]

theorem HasParity.contract {d : ℕ} {u : Grassmann J} (hu : HasParity (d+1) u) (j : J) :
    HasParity d (Grassmann.contract j u) := by
  unfold HasParity at *
  have h := contract_dilate (-1) j u
  rw [hu,map_smul,pow_succ,mul_smul,neg_one_smul,neg_one_smul] at h
  rw [smul_neg] at h
  exact (neg_injective h).symm

theorem hasParity_θprod (l : List J) : HasParity l.length ((l.map θ).prod) := by
  unfold HasParity
  rw [show (l.map θ).prod = ((l.map fun j => Pi.single j (1 : ℂ)).map (ExteriorAlgebra.ι ℂ)).prod
    from by rw [List.map_map]; rfl,dilate_prod,List.length_map]

theorem dilate_map_comm {K : Type*} [LinearOrder K] [Fintype K]
    (f : (J → ℂ) →ₗ[ℂ] (K → ℂ)) (c : ℂ) (u : Grassmann J) :
    dilate c (ExteriorAlgebra.map f u) = ExteriorAlgebra.map f (dilate c u) := by
  have h : (dilate c).comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.map f).comp (dilate c) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp [dilate_ι,ExteriorAlgebra.map_apply_ι]
  exact DFunLike.congr_fun h u

theorem HasParity.map {K : Type*} [LinearOrder K] [Fintype K]
    {d : ℕ} {u : Grassmann J} (hu : HasParity d u) (f : (J → ℂ) →ₗ[ℂ] (K → ℂ)) :
    HasParity d (ExteriorAlgebra.map f u) := by
  unfold HasParity at *
  rw [dilate_map_comm,hu,map_smul]

theorem monomial_parity_comm (I K : Finset J) :
    monomial I * monomial K = (-1 : ℂ)^(I.card*K.card) • (monomial K * monomial I) := by
  obtain ⟨l,hl,he⟩ := monomial_eq_prod I
  obtain ⟨m,hm,he'⟩ := monomial_eq_prod K
  rw [he,he',← hl,← hm]
  exact prod_mul_prod_comm l m

theorem HasParity.comm {d e : ℕ} {u v : Grassmann J}
    (hu : HasParity d u) (hv : HasParity e v) :
    u*v = (-1 : ℂ)^(d*e) • (v*u) := by
  rw [← monomial.sum_repr u,← monomial.sum_repr v]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
  change (coeff I u * coeff K v) • (monomial I * monomial K) =
    (-1 : ℂ) ^ (d*e) • ((coeff K v * coeff I u) • (monomial K * monomial I))
  by_cases hI : (-1 : ℂ)^I.card = (-1)^d
  · by_cases hK : (-1 : ℂ)^K.card = (-1)^e
    · have hs : (-1 : ℂ)^(I.card*K.card) = (-1)^(d*e) := by
        rw [pow_mul,hI,← pow_mul,Nat.mul_comm d K.card,pow_mul,hK,← pow_mul,Nat.mul_comm e d]
      rw [monomial_parity_comm,hs,smul_comm,mul_comm (coeff I u)]
    · rw [hv.coeff_zero K hK,mul_zero,zero_mul,zero_smul,zero_smul,smul_zero]
  · rw [hu.coeff_zero I hI,zero_mul,mul_zero,zero_smul,zero_smul,smul_zero]

end HTProof.Grassmann

namespace HTProof

open Grassmann Filter Topology Set
open scoped Classical

namespace Grassmann

variable {J : Type} [LinearOrder J] [Fintype J]

omit [LinearOrder J] [Fintype J] in
theorem involute_eq_dilate : (involute : Grassmann J →ₐ[ℂ] Grassmann J) = dilate (-1) := by
  refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
  change involute (ExteriorAlgebra.ι ℂ v) = dilate (-1) (ExteriorAlgebra.ι ℂ v)
  rw [involute,CliffordAlgebra.involute_ι,dilate_ι,neg_one_smul]

end Grassmann

end HTProof

namespace HTProof

open Grassmann Filter Topology
open scoped Classical

namespace Grassmann

variable {J : Type*} [LinearOrder J] [Fintype J]

theorem HasParity.mul {d e : ℕ} {u v : Grassmann J}
    (hu : HasParity d u) (hv : HasParity e v) : HasParity (d+e) (u*v) := by
  unfold HasParity at *
  rw [map_mul,hu,hv,smul_mul_smul_comm,pow_add]

theorem hasParity_θ (i : J) : HasParity 1 (θ i) := by
  simpa using (hasParity_θprod [i])

end Grassmann

end HTProof

namespace HTProof

open Grassmann
open scoped Classical

namespace Grassmann

variable {J : Type} {p : ℕ} {u : Grassmann J} (hu : HasParity p u)
include hu

theorem HasParity.congr {q : ℕ} (h : Even p ↔ Even q) : HasParity q u := by
  rwa [HasParity, ← neg_one_pow_congr h]

theorem HasParity.involute_eq : involute u = (-1 : ℂ) ^ p • u := by
  rw [involute_eq_dilate]
  exact hu

variable {L : Grassmann J →ₗ[ℂ] ℂ} {N : ℕ} (hL : ∀ x, L (dilate (-1) x) = (-1 : ℂ) ^ N * L x)
include hL

/-- A linear functional of parity `N` on a product with a form of parity `p`, in the other order. -/
theorem HasParity.apply_comm [LinearOrder J] [Fintype J] (a : Grassmann J) :
    L (a * u) = (-1 : ℂ) ^ (p * (N + 1)) * L (u * a) := by
  have h0 {d : ℕ} {x : Grassmann J} (hx : HasParity d x) (hd : (-1 : ℂ) ^ N ≠ (-1) ^ d) :
      L x = 0 := by
    have h := hL x
    rw [hx, map_smul, smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left hd.symm
  have h : L ∘ₗ LinearMap.mulRight ℂ u =
      (-1 : ℂ) ^ (p * (N + 1)) • (L ∘ₗ LinearMap.mulLeft ℂ u) := by
    refine monomial.ext fun I => ?_
    have hI : HasParity I.card (monomial I) := dilate_monomial (-1) I
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, smul_eq_mul]
    by_cases hN : (-1 : ℂ) ^ N = (-1) ^ (p + I.card)
    · rw [hI.comm hu, map_smul, smul_eq_mul, pow_mul' _ p, pow_succ, hN, ← pow_succ, ← pow_mul]
      congr 1
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]
      tauto
    · rw [h0 (hu.mul hI) hN, mul_zero]
      exact h0 (hI.mul hu) (by rwa [add_comm])
  exact DFunLike.congr_fun h a

/-- A linear functional of parity `N` on a product with the grade involution of the last factor. -/
theorem HasParity.apply_involute (a : Grassmann J) :
    L (u * involute a) = (-1 : ℂ) ^ (p + N) * L (u * a) := by
  have h : u * involute a = (-1 : ℂ) ^ p • dilate (-1) (u * a) := by
    rw [← involute_eq_dilate, map_mul, hu.involute_eq, smul_mul_assoc, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  rw [h, map_smul, hL, smul_eq_mul, ← mul_assoc, ← pow_add]

omit hu hL

theorem HasParity.prod [LinearOrder J] [Fintype J] {m : ℕ} {q : Fin m → ℕ}
    {K : Fin m → Grassmann J} (hK : ∀ k, HasParity (q k) (K k)) :
    HasParity (∑ k, q k) (List.ofFn K).prod := by
  induction m with
  | zero => simp [HasParity]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (hK 0).mul (ih fun k => hK k.succ)

end Grassmann

end HTProof

end
