module

public import HTProof.Fields.BracketOutput
public import HTProof.Fields.MoveSigns
public import HTProof.Fields.SymbolRule

/-!
# The coefficient of given letters in an interaction

Layer F, for statement M5 of `SPEC.md`, section 8. Let `b 1, …, b k` be fields. The coefficient of the letters
`∂^(n 1) φ_(b 1), …, ∂^(n k) φ_(b k)` in an interaction, for all derivatives together, is a polynomial in the
derivatives of the `k` letters modulo total derivatives. It is a linear function of the interaction (`coefficient`). On
the interaction of a list of letters it is the sum over all ways to identify these letters with the given ones, with the
signs of Koszul (`coefficient_word`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Pairing Pairing.Operator Pairing.Koszul MvPolynomial
open scoped Classical

/-! ## Signs -/

section Signs

variable {k l m : ℕ}

theorem letterSign_signs (s : Finset (Fin k)) (τ : Fin k ≃ Fin l) :
    letterSign s τ = signs s (fun i j => i < j) fun i j => τ i < τ j := by
  rw [letterSign_eq, signs]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · have h1 := τ.injective.ne h.ne
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · simp [h, h2, h2.not_gt, Koszul.flip]
    · simp [h, h2, h2.not_gt, Koszul.flip]
  · simp [h]

/-- The signs of two permutations one after the other. -/
theorem letterSign_trans (s : Finset (Fin k)) (σ : Fin k ≃ Fin l) (τ : Fin l ≃ Fin m) :
    letterSign s (σ.trans τ) = letterSign s σ * letterSign (s.map σ.toEmbedding) τ := by
  have h : letterSign (s.map σ.toEmbedding) τ =
      signs s (fun i j => σ i < σ j) fun i j => τ (σ i) < τ (σ j) := by
    rw [letterSign_eq, signs, Finset.prod_map]
    simp only [Finset.prod_map, Equiv.toEmbedding_apply]
    -- both products run over the pairs of letters with different orders
    let f (i j : Fin k) : ℂ := if σ i < σ j ∧ τ (σ j) < τ (σ i) then -1 else 1
    refine (triangles s f fun i => by simp [f]).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · have h1 := σ.injective.ne h.ne
      have h2 := τ.injective.ne h1
      rcases lt_or_gt_of_ne h1 with h3 | h3 <;> rcases lt_or_gt_of_ne h2 with h4 | h4 <;>
        simp [f, h, h3, h3.not_gt, h4, h4.not_gt, Koszul.flip]
    · simp [h]
  rw [h, letterSign_signs, letterSign_signs, signs_trans]
  rfl

/-- The sign for the exchange of two neighbours. -/
theorem letterSign_swap (s : Finset (Fin k)) {i j : Fin k} (h : i.val + 1 = j.val) :
    letterSign s (Equiv.swap i j) = if i ∈ s ∧ j ∈ s then -1 else 1 := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  have h1 (a b : Fin k) : (a < b ∧ Equiv.swap i j b < Equiv.swap i j a) ↔ a = i ∧ b = j := by
    constructor
    · rintro ⟨h2, h3⟩
      rcases eq_or_ne a i with rfl | hai
      · rcases eq_or_ne b j with rfl | hbj
        · exact ⟨rfl, rfl⟩
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.ne' hbj] at h3
          rw [Fin.lt_def] at h2 h3
          omega
      · rcases eq_or_ne a j with rfl | haj
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hij.trans h2).ne' h2.ne'] at h3
          exact absurd (h3.trans hij) h2.not_gt
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj] at h3
          rcases eq_or_ne b i with rfl | hbi
          · rw [Equiv.swap_apply_left] at h3
            exact absurd (hij.trans h3) h2.not_gt
          · rcases eq_or_ne b j with rfl | hbj
            · rw [Equiv.swap_apply_right] at h3
              rw [Fin.lt_def] at h2 h3
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj] at h3
              exact absurd h3 h2.not_gt
    · rintro ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨hij, hij⟩
  rw [letterSign_eq]
  simp only [h1]
  by_cases hi : i ∈ s
  · rw [Finset.prod_eq_single_of_mem i hi fun a _ ha => Finset.prod_eq_one fun b _ => by simp [ha]]
    by_cases hj : j ∈ s
    · rw [Finset.prod_eq_single_of_mem j hj fun b _ hb => by simp [hb]]
      simp [hi, hj]
    · rw [ite_eq_right fun h => hj h.2]
      refine Finset.prod_eq_one fun b hb => ite_eq_right ?_
      rintro ⟨-, rfl⟩
      exact hj hb
  · rw [ite_eq_right fun h => hi h.1]
    refine Finset.prod_eq_one fun a ha => Finset.prod_eq_one fun b _ => ite_eq_right ?_
    rintro ⟨rfl, -⟩
    exact hi ha

end Signs

/-! ## The coefficient -/

variable {ν : Type} {H T k l : ℕ}

theorem rename_total {l k : ℕ} (ρ : Fin l ≃ Fin k) (a : Fin H) :
    rename (Prod.map ρ id) (total a : Jets (Fin l) H) = total a := by
  rw [total, total, map_sum]
  simp only [rename_X, Prod.map_apply, id]
  exact ρ.sum_comp fun i => (X (i, a) : Jets (Fin k) H)

/-- The class of a polynomial in the derivatives after the letters get other numbers. -/
def renumber (ρ : Fin l ≃ Fin k) : Jets (Fin l) H →ₗ[ℂ] JetClass k H :=
  (jetClass k H).comp (rename (Prod.map ρ id)).toLinearMap

theorem renumber_total (ρ : Fin l ≃ Fin k) (a : Fin H) (P : Jets (Fin l) H) :
    renumber ρ (total a * P) = 0 := by
  rw [renumber, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rename_total]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩))

variable (o : ν → Bool) (b : Fin k → ν)

/-- The sum over all ways to identify the letters with the given ones. -/
def matchLetters (a : Fin l → ν) : Jets (Fin l) H →ₗ[ℂ] JetClass k H :=
  ∑ ρ : Fin l ≃ Fin k, if a = b ∘ ρ then letterSign (oddPlaces o a) ρ • renumber ρ else 0

/-- The rule for the coefficient of the letters `b`. -/
def letterRule : SymbolRule o H (JetClass k H) where
  act a := matchLetters o b a
  swap {l} a u i j h := by
    let σ : Equiv.Perm (Fin l) := Equiv.swap i j
    have h2 : letterSign (oddPlaces o (a ∘ σ)) σ = exchange o (a i) (a j) := by
      rw [letterSign_swap _ h, exchange]
      simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      rw [show σ i = j from Equiv.swap_apply_left i j, show σ j = i from Equiv.swap_apply_right i j]
      simp only [and_comm]
    have h3 : σ * σ = 1 := Equiv.swap_mul_self i j
    have h4 : (oddPlaces o (a ∘ σ)).map σ.toEmbedding = oddPlaces o a := by
      ext x
      rw [Finset.mem_map_equiv]
      simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply]
    rw [matchLetters, matchLetters, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum,
      ← (Equiv.equivCongr σ (Equiv.refl (Fin k))).sum_comp]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h5 : (Equiv.equivCongr σ (Equiv.refl (Fin k))) ρ = σ.trans ρ := by
      refine Equiv.ext fun x => ?_
      change ρ (σ.symm x) = ρ (σ x)
      rw [show σ.symm = σ from Equiv.symm_swap _ _]
    have h6 : a ∘ σ = b ∘ σ.trans ρ ↔ a = b ∘ ρ := by
      constructor
      · intro h7
        funext x
        have h8 := congrFun h7 (σ x)
        have h9 : σ (σ x) = x := congrFun (congrArg DFunLike.coe h3) x
        simpa [h9] using h8
      · intro h7
        rw [h7]
        rfl
    rw [h5]
    by_cases h7 : a = b ∘ ρ
    · rw [ite_eq_left h7, ite_eq_left (h6.mpr h7), LinearMap.smul_apply, LinearMap.smul_apply, letterSign_trans, h2, h4,
        mul_smul]
      refine congrArg (fun x => exchange o (a i) (a j) • letterSign (oddPlaces o a) ρ • x) ?_
      rw [renumber, renumber, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply]
      refine congrArg _ ?_
      rw [tensorJets, tensorJets, map_prod, map_prod, ← Equiv.prod_comp σ fun x => rename (Prod.map ρ id)
        (rename (fun j => (x, j)) (u x))]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [rename_rename, rename_rename]
      rfl
    · rw [ite_eq_right h7, ite_eq_right fun h8 => h7 (h6.mp h8), LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
  total_zero {l} a p P := by
    rw [matchLetters, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, renumber_total, smul_zero]
    · rfl

variable (F : PairingData ν H T)

/-- **The coefficient of the letters `b`** in an interaction. -/
def coefficient : In F.odd H →ₗ[ℂ] JetClass k H := PairingData.descend (G := F) (letterRule F.odd b)

theorem coefficient_word (x : JetWord ν H) : coefficient b F (F.wordClass x) =
    ∑ ρ : Fin x.len ≃ Fin k, if x.label = b ∘ ρ then
      letterSign (oddPlaces F.odd x.label) ρ • renumber ρ (tensorJets x.jet) else 0 := by
  rw [coefficient, PairingData.descend_word]
  change matchLetters F.odd b x.label _ = _
  rw [matchLetters, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs <;> rfl

end HTProof.Uniform
end
