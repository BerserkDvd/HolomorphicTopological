module

public import HTProof.Analysis.TwoOneForms

/-!
# The Berezin integral over the first generators

Layer A of `SPEC.md`: no graph and no field appears here. It is used for statement D13, for a graph
with a leaf: the differentials of the position of the leaf are the first ones in the order of the
generators.

The coefficient of a form at a monomial which starts with the generators of a list `l` is a
coefficient of the Berezin integral over `l` (`coeff_block`). If the generators in `l` do not occur
in the second factor of a product, the Berezin integral acts on the first factor only
(`berezin_mul_right`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

variable {J J₁ : Type}

/-- Contraction with a generator `f i` after the map of the generators `f`. -/
theorem contract_ext_same {f : J₁ → J} (hf : Function.Injective f) (i : J₁) (x : Grassmann J₁) :
    contract (f i) (ext f x) = ext f (contract i x) := by
  have h : (LinearMap.proj (f i) : (J → ℂ) →ₗ[ℂ] ℂ) ∘ₗ extLin f = LinearMap.proj i :=
    LinearMap.ext fun v => extLin_apply hf v i
  refine (contractLeft_map (extLin f) (LinearMap.proj (f i)) x).trans ?_
  rw [h]
  rfl

/-- Contraction of a product with a generator which does not occur in the second factor. -/
theorem contract_mul_right {j : J} {y : Grassmann J} (hy : contract j y = 0) (x : Grassmann J) :
    contract j (x * y) = contract j x * y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : contract j (algebraMap ℂ (Grassmann J) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [← Algebra.smul_def, map_smul, hy, smul_zero, h1, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
  | ι_mul x v hx =>
    change contract j (ExteriorAlgebra.ι ℂ v * x * y) = contract j (ExteriorAlgebra.ι ℂ v * x) * y
    rw [mul_assoc, contract_ι_mul, hx, contract_ι_mul, sub_mul, smul_mul_assoc, mul_assoc]

/-- Berezin integration over generators which do not occur in the second factor. -/
theorem berezin_mul_right {l : List J} {y : Grassmann J} (hy : ∀ j ∈ l, contract j y = 0)
    (x : Grassmann J) : berezin l (x * y) = berezin l x * y := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [berezin, LinearMap.comp_apply]
    rw [contract_mul_right (hy j List.mem_cons_self),
      ih fun i hi => hy i (List.mem_cons_of_mem _ hi)]

variable [LinearOrder J] [Fintype J]

/-- **The coefficient at a monomial which starts with the generators in `l`** is a coefficient of
the Berezin integral over these generators. -/
theorem coeff_block {l : List J} (hl : l.Pairwise (· < ·)) {S T : Finset J}
    (hT : ∀ i ∈ l, ∀ j ∈ T, i < j) (hS : ∀ j, j ∈ S ↔ j ∈ l ∨ j ∈ T) (x : Grassmann J) :
    coeff S x = coeff T (berezin l x) := by
  induction l generalizing S x with
  | nil =>
    rw [show S = T from Finset.ext fun j => by simp [hS]]
    rfl
  | cons i l ih =>
    have h1 := List.pairwise_cons.mp hl
    have h2 : S.filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj => by
      rcases (hS j).mp hj with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact lt_irrefl _
        · exact (h1.1 j h).le.not_gt
      · exact (hT i List.mem_cons_self j h).le.not_gt
    rw [coeff_eq_contract ((hS i).mpr (.inl List.mem_cons_self)), h2, Finset.card_empty, pow_zero,
      one_mul, ih h1.2 (fun k hk => hT k (List.mem_cons_of_mem _ hk)) fun j => ?_]
    · rfl
    · rw [Finset.mem_erase, hS, List.mem_cons]
      refine ⟨fun h => h.2.imp_left fun h2 => h2.resolve_left h.1, fun h => ⟨?_, h.imp_left .inr⟩⟩
      rintro rfl
      exact h.elim (fun h => lt_irrefl _ (h1.1 _ h)) fun h =>
        lt_irrefl _ (hT _ List.mem_cons_self _ h)

end HTProof.Grassmann
end
