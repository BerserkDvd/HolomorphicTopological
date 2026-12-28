module

public import HTProof.Analysis.BerezinSubst
public import HTProof.Analysis.Dilation
public import HTProof.Analysis.FormPullback

/-!
# The coefficients of a form with two one-forms in front

Layer A of `SPEC.md`: no graph and no field appears here.

A form `P` in the generators `f i` is multiplied by two one-forms `w` and `w'`. Consider the
coefficients at the monomials which contain two more generators `a` and `b`. They are, up to a sign,
the coefficients of `P` times the determinant of the components of `w` and `w'` along `a` and `b`
(`coeff_two_front`). For the proof contract with `a` and then with `b`. A coefficient at a monomial
which contains a generator is a coefficient of the contraction with this generator
(`coeff_eq_contract`), and the contractions of `P` vanish.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

variable {J J₁ : Type} [LinearOrder J] [Fintype J] [LinearOrder J₁] [Fintype J₁]

/-- A coefficient at a monomial which contains the generator `j` as a coefficient of the contraction
with `j`. The sign is that of moving `j` to the front. -/
theorem coeff_eq_contract {S : Finset J} {j : J} (hj : j ∈ S) (x : Grassmann J) :
    coeff S x = (-1 : ℂ) ^ (S.filter (· < j)).card * coeff (S.erase j) (contract j x) := by
  suffices h : coeff S = (-1 : ℂ) ^ (S.filter (· < j)).card • coeff (S.erase j) ∘ₗ contract j from
    DFunLike.congr_fun h x
  refine monomial.ext fun K => ?_
  have h0 {K : Finset J} (hK : j ∉ K) : contract j (monomial K) = 0 := by
    rw [monomial_sorted]
    exact contract_prod_θ_of_notMem j _ (by simpa using hK)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
  by_cases hK : j ∈ K
  · have h1 := θ_mul_monomial (S' := K) (Finset.notMem_erase j K) fun i => by
      rw [Finset.mem_erase]
      exact ⟨fun hi => or_iff_not_imp_left.mpr fun h => ⟨h, hi⟩, fun h => h.elim (· ▸ hK) (·.2)⟩
    have h2 := congrArg (contract j) h1
    rw [contract_θ_mul, ite_eq_left rfl, one_smul, h0 (Finset.notMem_erase j K), mul_zero,
      sub_zero, map_smul] at h2
    have h3 : ((K.erase j).filter (· < j)) = K.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
    have h4 : contract j (monomial K) =
        (-1 : ℂ) ^ (K.filter (· < j)).card • monomial (K.erase j) := by
      rw [h2, h3, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [h4, map_smul, smul_eq_mul]
    by_cases hS : S = K
    · rw [hS, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      simp [coeff]
    · have h5 : S.erase j ≠ K.erase j := fun h => hS (by
        rw [← Finset.insert_erase hj, h, Finset.insert_erase hK])
      simp [coeff, Ne.symm hS, h5.symm]
  · have hS : K ≠ S := fun h => hK (h ▸ hj)
    rw [h0 hK, map_zero, mul_zero]
    simp [coeff, hS]

omit [LinearOrder J] [Fintype J] [LinearOrder J₁] [Fintype J₁] in
/-- The contraction with a generator which does not occur. -/
theorem contract_ext {f : J₁ → J} {j : J} (hj : ∀ i, f i ≠ j) (x : Grassmann J₁) :
    contract j (ext f x) = 0 := by
  have h : (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ) ∘ₗ extLin f = 0 :=
    LinearMap.ext fun v => extLin_apply_of_notMem f v hj
  refine (contractLeft_map (extLin f) (LinearMap.proj j) x).trans ?_
  rw [h, map_zero, LinearMap.zero_apply, map_zero]

/-- The coefficients of a form after an increasing map of the generators. -/
theorem coeff_ext {f : J₁ ↪ J} (hf : StrictMono f) (U : Finset J₁) (x : Grassmann J₁) :
    coeff (U.map f) (ext f x) = coeff U x := by
  suffices h : coeff (U.map f) ∘ₗ (ext f).toLinearMap = coeff U from DFunLike.congr_fun h x
  refine monomial.ext fun K => ?_
  have h : ext f (monomial K) = monomial (K.map f) := by
    rw [monomial_sorted, monomial_sorted, ← (hf.strictMonoOn (s := K)).map_finsetSort,
      map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => ext_θ f.injective i)
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h]
  simp [coeff, Finsupp.single_apply]

/-- **Two one-forms in front of a form in other generators.** Let `a < b` be generators which are
not among the generators `f i` of the form `P`, and let `b` be larger than all of them. The
coefficient at `a`, `b` and the `f i` with `i ∈ U` is the determinant of the components of the two
one-forms along `a` and `b`, times the coefficient of `P` at `U`, with the sign of moving `a` and
`b` to their places. -/
theorem coeff_two_front {f : J₁ → J} (hf : StrictMono f) {a b : J} (ha : ∀ i, f i ≠ a)
    (hb : ∀ i, f i < b) (hab : a < b) (w w' : J → ℂ) (P : Grassmann J₁) {U : Finset J₁}
    {S : Finset J} (hS : ∀ j, j ∈ S ↔ (j = a ∨ j = b) ∨ ∃ i ∈ U, f i = j) :
    coeff S (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ w' * ext f P) =
      (w a * w' b - w b * w' a) * ((-1 : ℂ) ^ (U.card + (U.filter fun i => f i < a).card) *
        coeff U P) := by
  let g : J₁ ↪ J := ⟨f, hf.injective⟩
  have h1 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.ne', (hS b).mpr (.inl (.inr rfl))⟩
  have h2 : (S.erase a).erase b = U.map g := by
    ext j
    simp only [Finset.mem_erase, hS, Finset.mem_map]
    refine ⟨fun h => (h.2.2.resolve_left (not_or.mpr ⟨h.2.1, h.1⟩)), fun ⟨i, hi, h⟩ => ?_⟩
    exact ⟨h ▸ (hb i).ne, h ▸ ha i, .inr ⟨i, hi, h⟩⟩
  have h3 : S.filter (· < a) = (U.filter fun i => f i < a).map g := by
    ext j
    simp only [Finset.mem_filter, hS, Finset.mem_map]
    refine ⟨fun ⟨h, hj⟩ => ?_, fun ⟨i, ⟨hi, hia⟩, h⟩ => ⟨.inr ⟨i, hi, h⟩, h ▸ hia⟩⟩
    obtain ⟨i, hi, rfl⟩ := h.resolve_left (not_or.mpr ⟨hj.ne, (hj.trans hab).ne⟩)
    exact ⟨i, ⟨hi, hj⟩, rfl⟩
  have h4 : (S.erase a).filter (· < b) = U.map g := by
    rw [← h2]
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, hS]
    refine ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    obtain ⟨i, _, rfl⟩ := h.2.2.resolve_left (not_or.mpr ⟨h.2.1, h.1⟩)
    exact hb i
  have h5 : contract a (ext g P) = 0 := contract_ext ha P
  have h6 : contract b (ext g P) = 0 := contract_ext (fun i => (hb i).ne) P
  change coeff S (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ w' * ext g P) = _
  rw [coeff_eq_contract ((hS a).mpr (.inl (.inl rfl))), coeff_eq_contract h1, h2, h3, h4,
    Finset.card_map, Finset.card_map, mul_assoc (ExteriorAlgebra.ι ℂ w)]
  simp only [contract_ι_mul, h5, h6, map_sub, map_smul, smul_zero, mul_zero, sub_zero, smul_eq_mul,
    coeff_ext (f := g) hf, pow_add]
  ring

end HTProof.Grassmann
end
