module

public import HTProof.Analysis.Berezin

/-!
# Berezin integration and linear substitutions of the generators

Layer A of `SPEC.md`: no graph and no field appears here.

A linear map `M` of the vectors of generators induces an algebra map of the Grassmann algebra.
A contraction after it is the map after the contraction with the functional composed with `M`
(`Grassmann.contractLeft_map`).

`Grassmann.substMap κ α g` is the substitution whose component at `j` is
`κ_j c_j + ∑_w α_{j w} c_{g(j, w)}`. If the generators `g(j, w)` which enter with a nonzero
coefficient are themselves not modified, and the list of integrated generators contains them
whenever it contains `j`, then Berezin integration commutes with the substitution up to the
product of the factors `κ` (`Grassmann.berezin_substMap`). This is the invariance of the
Berezin integral under a shear, and its scaling by the determinant in the diagonal directions.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J J' : Type*}

/-- Contraction with a functional after the algebra map of a linear substitution. -/
theorem contractLeft_map (M : (J → ℂ) →ₗ[ℂ] (J' → ℂ)) (d : Module.Dual ℂ (J' → ℂ))
    (a : Grassmann J) :
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.map M a)
      = ExteriorAlgebra.map M (CliffordAlgebra.contractLeft (d ∘ₗ M) a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : CliffordAlgebra.contractLeft d (algebraMap ℂ (Grassmann J') r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    have h2 : CliffordAlgebra.contractLeft (d ∘ₗ M) (algebraMap ℂ (Grassmann J) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [AlgHom.commutes, h1, h2, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    have e1 : ExteriorAlgebra.map M (ExteriorAlgebra.ι ℂ v * x)
        = ExteriorAlgebra.ι ℂ (M v) * ExteriorAlgebra.map M x := by
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
    have e2 : ExteriorAlgebra.map M
          (ExteriorAlgebra.ι ℂ v * CliffordAlgebra.contractLeft (d ∘ₗ M) x)
        = ExteriorAlgebra.ι ℂ (M v)
          * ExteriorAlgebra.map M (CliffordAlgebra.contractLeft (d ∘ₗ M) x) := by
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
    have c1 : CliffordAlgebra.contractLeft d
          (ExteriorAlgebra.ι ℂ (M v) * ExteriorAlgebra.map M x)
        = d (M v) • ExteriorAlgebra.map M x
          - ExteriorAlgebra.ι ℂ (M v)
            * CliffordAlgebra.contractLeft d (ExteriorAlgebra.map M x) :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    have c2 : CliffordAlgebra.contractLeft (d ∘ₗ M) (ExteriorAlgebra.ι ℂ v * x)
        = d (M v) • x - ExteriorAlgebra.ι ℂ v * CliffordAlgebra.contractLeft (d ∘ₗ M) x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    change CliffordAlgebra.contractLeft d (ExteriorAlgebra.map M (ExteriorAlgebra.ι ℂ v * x))
      = ExteriorAlgebra.map M (CliffordAlgebra.contractLeft (d ∘ₗ M) (ExteriorAlgebra.ι ℂ v * x))
    rw [e1, c1, hx, c2, map_sub, map_smul, e2]

variable {ι : Type*} [Fintype ι]

/-- The linear substitution with component `κ_j c_j + ∑_w α_{j w} c_{g(j, w)}` at `j`. -/
noncomputable def substMap (κ : J → ℂ) (α : J → ι → ℂ) (g : J → ι → J) :
    (J → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun c j := κ j * c j + ∑ w, α j w * c (g j w)
  map_add' c c' := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r c := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun w _ => by ring

theorem substMap_apply (κ : J → ℂ) (α : J → ι → ℂ) (g : J → ι → J) (c : J → ℂ) (j : J) :
    substMap κ α g c j = κ j * c j + ∑ w, α j w * c (g j w) := rfl

/-- A contraction after the substitution. -/
theorem contract_substMap (κ : J → ℂ) (α : J → ι → ℂ) (g : J → ι → J) (j : J)
    (a : Grassmann J) :
    contract j (ExteriorAlgebra.map (substMap κ α g) a)
      = ExteriorAlgebra.map (substMap κ α g)
          (κ j • contract j a + ∑ w, α j w • contract (g j w) a) := by
  have hd : (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ) ∘ₗ substMap κ α g
      = κ j • (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ)
        + ∑ w, α j w • (LinearMap.proj (g j w) : (J → ℂ) →ₗ[ℂ] ℂ) := by
    refine LinearMap.ext fun c => ?_
    simp [substMap_apply]
  have hlin : CliffordAlgebra.contractLeft
        (κ j • (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ)
          + ∑ w, α j w • (LinearMap.proj (g j w) : (J → ℂ) →ₗ[ℂ] ℂ)) a
      = κ j • contract j a + ∑ w, α j w • contract (g j w) a := by
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply]
    rfl
  have h := contractLeft_map (substMap κ α g) (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ) a
  rw [hd, hlin] at h
  exact h

/-- **Berezin integration after a linear substitution of the generators.** If the generators
which enter the component at `j` with a nonzero coefficient are not modified themselves, and
the list contains them whenever it contains `j`, the substitution comes out with the product of
the factors `κ` of the list. -/
theorem berezin_substMap (κ : J → ℂ) (α : J → ι → ℂ) (g : J → ι → J)
    (hα : ∀ j w, α j w ≠ 0 → ∀ w', α (g j w) w' = 0) (l : List J)
    (hl : ∀ j ∈ l, ∀ w, α j w ≠ 0 → g j w ∈ l) (η : Grassmann J) :
    berezin l (ExteriorAlgebra.map (substMap κ α g) η)
      = (l.map κ).prod • ExteriorAlgebra.map (substMap κ α g) (berezin l η) := by
  have key : ∀ (l : List J) (ζ : Grassmann J),
      (∀ j ∈ l, ∀ w, α j w ≠ 0 → g j w ∈ l ∨ contract (g j w) ζ = 0) →
      berezin l (ExteriorAlgebra.map (substMap κ α g) ζ)
        = (l.map κ).prod • ExteriorAlgebra.map (substMap κ α g) (berezin l ζ) := by
    intro l
    induction l with
    | nil =>
      intro ζ _
      simp [berezin]
    | cons j l ih =>
      intro ζ hζ
      obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : Grassmann J,
          ζ₁ = κ j • contract j ζ + ∑ w, α j w • contract (g j w) ζ := ⟨_, rfl⟩
      have hjj : ∀ w, α j w ≠ 0 → g j w ≠ j := fun w hw hgj =>
        hw (by have h := hα j w hw w; rwa [hgj] at h)
      have hterm : ∀ w, α j w • berezin l (contract (g j w) ζ) = 0 := by
        intro w
        by_cases hw : α j w = 0
        · rw [hw, zero_smul]
        · rcases hζ j List.mem_cons_self w hw with hmem | h0
          · rcases List.mem_cons.mp hmem with hgj | hmem'
            · exact absurd hgj (hjj w hw)
            · rw [berezin_contract_of_mem l hmem', smul_zero]
          · rw [h0, map_zero, smul_zero]
      have hb : berezin l ζ₁ = κ j • berezin l (contract j ζ) := by
        rw [hζ₁, map_add, map_smul, map_sum]
        simp only [map_smul, hterm, Finset.sum_const_zero, add_zero]
      have hhyp : ∀ j' ∈ l, ∀ w, α j' w ≠ 0 → g j' w ∈ l ∨ contract (g j' w) ζ₁ = 0 := by
        intro j' hj' w hw
        rcases hζ j' (List.mem_cons_of_mem _ hj') w hw with hmem | h0
        · rcases List.mem_cons.mp hmem with hgj | hmem'
          · right
            have hz : ∀ w', α j w' = 0 := fun w' => by
              have h := hα j' w hw w'
              rwa [hgj] at h
            have hζ₁' : ζ₁ = κ j • contract j ζ := by
              rw [hζ₁]
              simp only [hz, zero_smul, Finset.sum_const_zero, add_zero]
            have hsq : contract j (contract j ζ) = 0 :=
              CliffordAlgebra.contractLeft_contractLeft _ ζ
            rw [hgj, hζ₁', map_smul, hsq, smul_zero]
          · exact Or.inl hmem'
        · right
          have hanti : ∀ k, contract (g j' w) (contract k ζ) = 0 := fun k => by
            rw [contract_comm, h0, map_zero, neg_zero]
          rw [hζ₁, map_add, map_smul, map_sum]
          simp only [map_smul, hanti, smul_zero, Finset.sum_const_zero, add_zero]
      simp only [berezin, LinearMap.comp_apply, List.map_cons, List.prod_cons]
      rw [contract_substMap, ← hζ₁, ih ζ₁ hhyp, hb, map_smul, smul_smul, mul_comm]
  exact key l η fun j hj w hw => Or.inl (hl j hj w hw)

end Grassmann

end HTProof
