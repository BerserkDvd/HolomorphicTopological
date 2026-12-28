module

public import HTProof.Analysis.Grassmann

/-!
# Berezin integration over odd generators

Layer A of `SPEC.md`: no graph and no field appears here.

Berezin integration over the generators of a list contracts with the first generator, then with
the second, and so on. On the ordered product of these generators it gives one. This is the
convention of `SPEC.md`, section 6: the fibre differentials are moved to the left, in the order
of the fibre.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*} [LinearOrder J]

/-- The scalar part of an element: its component of degree zero. -/
noncomputable def scalar : Grassmann J →ₗ[ℂ] ℂ :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℂ (J → ℂ) →ₐ[ℂ] ℂ).toLinearMap

/-- Berezin integration over the generators of the list: contract with the first, then with the
second, and so on. -/
noncomputable def berezin : List J → (Grassmann J →ₗ[ℂ] Grassmann J)
  | [] => LinearMap.id
  | j :: l => (berezin l).comp (contract j)

omit [LinearOrder J] in
theorem scalar_one : scalar (1 : Grassmann J) = 1 := by
  simp [scalar]

/-- Contraction of a generator times an element. -/
theorem contract_θ_mul (i j : J) (ω : Grassmann J) :
    contract i (θ j * ω) = (if i = j then (1 : ℂ) else 0) • ω - θ j * contract i ω := by
  simp only [contract, θ]
  rw [CliffordAlgebra.contractLeft_ι_mul]
  congr 2
  simp [Pi.single_apply]

omit [LinearOrder J] in
theorem contract_one (i : J) : contract i (1 : Grassmann J) = 0 := by
  simp [contract]

/-- Contraction with a generator kills a product of other generators. -/
theorem contract_prod_θ_of_notMem (i : J) (l : List J) (h : i ∉ l) :
    contract i (l.map θ).prod = 0 := by
  induction l with
  | nil => simp [contract_one]
  | cons j l ih =>
    have hij : i ≠ j := fun hij => h (hij ▸ List.mem_cons_self)
    have hl : i ∉ l := fun hl => h (List.mem_cons_of_mem _ hl)
    rw [List.map_cons, List.prod_cons, contract_θ_mul, ih hl]
    simp only [hij, ↓reduceIte, zero_smul, mul_zero, sub_zero]

/-- Berezin integration of the ordered product of the generators of a list without repetition
gives one. -/
theorem berezin_prod_θ (l : List J) (h : l.Nodup) : berezin l (l.map θ).prod = 1 := by
  induction l with
  | nil => simp [berezin]
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp h).1
    simp only [berezin, LinearMap.comp_apply, List.map_cons, List.prod_cons]
    rw [contract_θ_mul, contract_prod_θ_of_notMem j l hj]
    simp only [↓reduceIte, one_smul, mul_zero, sub_zero]
    exact ih (List.nodup_cons.mp h).2

/-- Berezin integration over generators other than `k` moves `θ k` out to the left, with the
sign of the number of generators. -/
theorem berezin_θ_mul (l : List J) (k : J) (hk : k ∉ l) (ω : Grassmann J) :
    berezin l (θ k * ω) = (-1 : ℂ) ^ l.length • (θ k * berezin l ω) := by
  induction l generalizing ω with
  | nil => simp [berezin]
  | cons j l ih =>
    have hjk : j ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    have hl : k ∉ l := fun h => hk (List.mem_cons_of_mem _ h)
    simp only [berezin, LinearMap.comp_apply, List.length_cons]
    rw [contract_θ_mul]
    simp only [hjk, ↓reduceIte, zero_smul, zero_sub]
    rw [map_neg, ih hl, pow_succ, mul_neg_one, neg_smul]

omit [LinearOrder J] in
/-- Contractions with generators anticommute. -/
theorem contract_comm (i j : J) (a : Grassmann J) :
    contract i (contract j a) = -contract j (contract i a) :=
  CliffordAlgebra.contractLeft_comm _ _ a

omit [LinearOrder J] in
/-- Berezin integration after a contraction: the contraction comes out with the sign of the
number of generators. -/
theorem berezin_contract (l : List J) (j : J) (a : Grassmann J) :
    berezin l (contract j a) = (-1 : ℂ) ^ l.length • contract j (berezin l a) := by
  induction l generalizing a with
  | nil => simp [berezin]
  | cons i l ih =>
    simp only [berezin, LinearMap.comp_apply, List.length_cons]
    rw [contract_comm, map_neg, ih, pow_succ, mul_neg_one, neg_smul]

omit [LinearOrder J] in
/-- Berezin integration over a list of generators kills a contraction with one of them. -/
theorem berezin_contract_of_mem (l : List J) {j : J} (hj : j ∈ l) (a : Grassmann J) :
    berezin l (contract j a) = 0 := by
  induction l generalizing a with
  | nil => simp at hj
  | cons i l ih =>
    simp only [berezin, LinearMap.comp_apply]
    rcases List.mem_cons.mp hj with rfl | hjl
    · have h : contract j (contract j a) = 0 := CliffordAlgebra.contractLeft_contractLeft _ a
      rw [h, map_zero]
    · rw [contract_comm, map_neg, ih hjl, neg_zero]

/-- One step of removing a generator `θ t` from a product: for `i ≠ t`,
`E((c θ_i - e θ_t) ω) = (c θ_i) E(ω)`, where `E(ω) = ω - θ_t (∂/∂θ_t) ω`. -/
theorem sub_θ_mul_contract_step (t i : J) (hi : i ≠ t) (c e : ℂ) (ω : Grassmann J) :
    (c • θ i - e • θ t) * ω - θ t * contract t ((c • θ i - e • θ t) * ω)
      = (c • θ i) * (ω - θ t * contract t ω) := by
  have hBB : θ t * θ t = 0 := θ_mul_self t
  have hBA : θ t * θ i = -(θ i * θ t) := by
    have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single t (1 : ℂ) : J → ℂ)
      (Pi.single i (1 : ℂ) : J → ℂ)
    exact eq_neg_of_add_eq_zero_left h
  have h1 : contract t (θ i * ω) = -(θ i * contract t ω) := by
    rw [contract_θ_mul]
    simp only [Ne.symm hi, ↓reduceIte, zero_smul, zero_sub]
  have h2 : contract t (θ t * ω) = ω - θ t * contract t ω := by
    rw [contract_θ_mul]
    simp only [↓reduceIte, one_smul]
  have h3 : contract t ((c • θ i - e • θ t) * ω)
      = c • (-(θ i * contract t ω)) - e • (ω - θ t * contract t ω) := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul, h1, h2]
  have h4 : θ t * (θ i * contract t ω) = -(θ i * (θ t * contract t ω)) := by
    rw [← mul_assoc, hBA, neg_mul, mul_assoc]
  have h5 : θ t * (θ t * contract t ω) = 0 := by
    rw [← mul_assoc, hBB, zero_mul]
  rw [h3]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, h4, h5,
    neg_neg, sub_zero]
  module

/-- Removing a generator `θ t` from an ordered product of combinations `c θ_g - e θ_t`. -/
theorem sub_θ_mul_contract_prod (t : J) {n : ℕ} (g : Fin n → J) (hg : ∀ k, g k ≠ t)
    (c e : Fin n → ℂ) (ω : Grassmann J) :
    (List.ofFn fun k => c k • θ (g k) - e k • θ t).prod * ω
        - θ t * contract t ((List.ofFn fun k => c k • θ (g k) - e k • θ t).prod * ω)
      = (List.ofFn fun k => c k • θ (g k)).prod * (ω - θ t * contract t ω) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, mul_assoc]
    rw [sub_θ_mul_contract_step t (g 0) (hg 0) (c 0) (e 0),
      ih (fun k => g k.succ) (fun k => hg k.succ) (fun k => c k.succ) (fun k => e k.succ)]

omit [LinearOrder J] in
/-- An ordered product of multiples by the same scalar. -/
theorem prod_ofFn_smul (c : ℂ) {n : ℕ} (v : Fin n → Grassmann J) :
    (List.ofFn fun k => c • v k).prod = c ^ n • (List.ofFn v).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun k => v k.succ), smul_mul_smul_comm, pow_succ']

end Grassmann

end HTProof
