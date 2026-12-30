module

public import HTProof.Uniform.MesonValues

/-!
# The values of interactions with singlets and mesons

Layer F, for statements M8 and M9 of `SPEC.md`, section 8, together. Let `o` and `f` be two types, `o ≠ f`, of each of
which there is exactly one index. The fields of the type `o` are the singlets, and a closed word in which exactly one
letter has rows of the type `f` is a meson. The coefficients are polynomials in the variable `ħ` and the `ν_a`,
`a ≠ o, f`. Let `κ` be an even parameter with `κ² = ħ`. A closed word has the factor `κ²`, all mesons of a product
together have the factor `κ²`, a singlet has the factor `κ`, and there is `1/κ²` in front.

* `singletMesonWeight`: the value of a coefficient. The variable `ħ` is replaced by `ν_f`, and there is one index of the
  type `f`, so the values of M8 can be used (`singletMesonWeight_fold`).
* `Alone.exponent_cut`: the exponents of a product of closed words and of the product of its mesons.
* `singletMesonValue_product`: the value of `s₁ ⋯ s_n M₁ ⋯ M_m w₁ ⋯ w_b ⊗ ħ^k ∏ ν_a^(h_a) r` has the factor
  `κ^(2k + 2b + 2[m > 0] + 2∑h_a + n - 2) ∏ N_a^(h_a)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν R : Type} [Ring R] [Algebra ℂ R] {o f : A}

/-! ## The coefficients -/

namespace Coeff

open MvPolynomial

theorem specialize_comp (w w' : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ) (c : Coeff A R) :
    specialize w (specialize w' c) = specialize (w.comp w') c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g r => simp only [specialize_tmul, AlgHom.comp_apply]

/-- The constant term does not change if every variable is replaced by a polynomial without constant term. -/
theorem constant_specialize {w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ}
    (hw : ∀ v, aeval (fun _ => (0 : ℂ)) (w (X v)) = 0) (c : Coeff A R) : constant (specialize w c) = constant c := by
  have h : (aeval fun _ : Option A => (0 : ℂ)).comp w = aeval fun _ => 0 := algHom_ext fun v => by
    rw [AlgHom.comp_apply, hw, aeval_X]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g r =>
    rw [specialize_tmul, constant_tmul, constant_tmul]
    exact congrArg (· • r) (DFunLike.congr_fun h g)

theorem constant_fold (c : Coeff A R) : constant (fold f c) = constant c :=
  constant_specialize (fun v => by
    cases v with
    | none => simp [folding]
    | some a => by_cases h : a = f <;> simp [folding, h]) c

theorem constant_unfold (c : Coeff A R) : constant (unfold f c) = constant c :=
  constant_specialize (fun v => by cases v <;> simp [unfolding]) c

theorem atOne_fold_comm (h : o ≠ f) (c : Coeff A R) : atOne o (fold f c) = fold f (atOne o c) := by
  have h1 : (oneAt o).comp (folding f) = (folding f).comp (oneAt o) := algHom_ext fun v => by
    cases v with
    | none => simp [folding]
    | some a =>
      by_cases h1 : a = o
      · subst h1
        simp [folding, h]
      · by_cases h2 : a = f
        · subst h2
          simp [folding, h.symm]
        · simp [folding, h1, h2]
  exact (specialize_comp _ _ c).trans ((congrArg (specialize · c) h1).trans (specialize_comp _ _ c).symm)

theorem atOne_unfold_comm (h : o ≠ f) (c : Coeff A R) : atOne o (unfold f c) = unfold f (atOne o c) := by
  have h1 : (oneAt o).comp (unfolding f) = (unfolding f).comp (oneAt o) := algHom_ext fun v => by
    cases v with
    | none => simp [unfolding, h.symm]
    | some a => by_cases h1 : a = o <;> simp [unfolding, h1]
  exact (specialize_comp _ _ c).trans ((congrArg (specialize · c) h1).trans (specialize_comp _ _ c).symm)

end Coeff

/-! ## The weights -/

section Weight

variable (κ : Subalgebra.center ℂ R) (N : A → ℕ)

variable (o f) in
/-- **The value of a coefficient** with the variable `ħ`, for a product with the exponent `j`: the variable `ħ` has the
value `κ²`, `ν_a` the value `κ² N_a`, and the result is multiplied by `κ^(j-2)` as in `singletWeight`. -/
def singletMesonWeight (j : ℕ) : Coeff A R →ₗ[ℂ] R :=
  singletWeight κ (Function.update N f 1) o j ∘ₗ (Coeff.unfold f).toLinearMap

variable {κ N}

/-- **The map `Φ` does not change the values of the coefficients**, if there is one index of the type `f`. The factor
`ħ^w` changes the exponent. -/
theorem singletMesonWeight_fold (hof : o ≠ f) (hN : N f = 1) (j w : ℕ) (c : Coeff A R) :
    singletMesonWeight o f κ N j (Coeff.loop w * Coeff.fold f c) = singletWeight κ N o (j + 2 * w) c := by
  have h0 : Function.update N f 1 = N := by rw [← hN, Function.update_eq_self]
  have h1 : (powers N o).comp ((Coeff.unfolding f).comp (Coeff.folding f)) = powers N o :=
    MvPolynomial.algHom_ext fun v => by
      cases v with
      | none => simp [powers, Coeff.unfolding, Coeff.folding, hof.symm, hN, ← pow_mul]
      | some a => by_cases h : a = f <;> simp [powers, Coeff.unfolding, Coeff.folding, h]
  have h2 : powersMap N o (Coeff.unfold f (Coeff.fold f c)) = powersMap N o c := by
    rw [Coeff.specialize_comp]
    induction c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul g r =>
      rw [Coeff.specialize_tmul, powersMap_tmul, powersMap_tmul]
      exact congrArg (· ⊗ₜ[ℂ] r) (DFunLike.congr_fun h1 g)
  have h3 : powersMap N o (Coeff.unfold f (Coeff.loop w)) = monomialAt R (2 * w) := by
    rw [Coeff.loop, Coeff.specialize_tmul, powersMap_tmul, monomialAt]
    simp [powers, Coeff.unfolding, hof.symm, hN, ← pow_mul]
  rw [singletMesonWeight, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h0, map_mul, singletWeight_apply,
    singletWeight_apply, map_mul, h2, h3]
  refine congrArg _ ?_
  induction powersMap N o c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul g r =>
    rw [monomialAt, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← pow_add]

/-- **The powers of `κ`.** The value of `ħ^k ∏ ν_a^(h_a) r` with `h_o = h_f = 0` is
`κ^(2k + 2∑h_a + j - 2) ∏ N_a^(h_a) r`, if the exponent is not negative. -/
theorem singletMesonWeight_monomial (hof : o ≠ f) (j k : ℕ) (h : A →₀ ℕ) (ho : h o = 0) (hf : h f = 0) (r : R)
    (hj : 2 ≤ 2 * k + 2 * (h.sum fun _ n => n) + j) :
    singletMesonWeight o f κ N j ((MvPolynomial.X none ^ k * h.prod fun a n => MvPolynomial.X (some a) ^ n) ⊗ₜ[ℂ] r) =
      (κ : R) ^ (2 * k + 2 * (h.sum fun _ n => n) + j - 2) * ((h.prod fun a n => N a ^ n : ℕ) * r) := by
  let h' := h + Finsupp.single f k
  have h1 : Coeff.unfolding f (MvPolynomial.X none ^ k * h.prod fun a n => MvPolynomial.X (some a) ^ n) =
      MvPolynomial.X none ^ 0 * h'.prod fun a n => MvPolynomial.X (some a) ^ n := by
    rw [Finsupp.prod_add_index' (h := fun a n => MvPolynomial.X (some a) ^ n) (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _, Finsupp.prod_single_index (h := fun a n => MvPolynomial.X (some a) ^ n)
        (pow_zero _), map_mul, map_pow, Finsupp.prod, map_prod, pow_zero, one_mul, mul_comm]
    simp [Coeff.unfolding]
  have h2 : (h'.sum fun _ n => n) = (h.sum fun _ n => n) + k := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
  have h3 : (h'.prod fun a n => Function.update N f 1 a ^ n) = h.prod fun a n => N a ^ n := by
    rw [Finsupp.prod_add_index' (h := fun a n => Function.update N f 1 a ^ n) (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _, Finsupp.prod_single_index (h := fun a n => Function.update N f 1 a ^ n)
        (pow_zero _), Function.update_self, one_pow, mul_one]
    refine Finset.prod_congr rfl fun a ha => ?_
    refine congrArg (· ^ h a) (Function.update_of_ne ?_ _ _)
    rintro rfl
    exact Finsupp.mem_support_iff.mp ha hf
  have h4 : h' o = 0 := by rw [Finsupp.add_apply, ho, Finsupp.single_eq_of_ne hof, add_zero]
  rw [singletMesonWeight, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Coeff.specialize_tmul, h1,
    singletWeight_monomial j 0 h' h4 r (by rw [h2]; omega), h2, h3]
  congr 2
  omega

end Weight

/-! ## Letters with a permutation -/

/-- **The exponent** `2b + 2[u > 0] + n` for a product of `m = b + n + u` words, among them `n` singlets and `u`
mesons. -/
def singletMesonExponent (m n u : ℕ) : ℕ := 2 * (m - u + min u 1) - n

section Letters

variable {k : ℕ} {c : Fin k → A} {S : Fin k → Prop} {π π' : Perm (Fin k)} (h : Alone o c π) (hS : ∀ s, c s = o → ¬S s)
include h hS

/-- The singlets are words of their own for all permutations which are the same up to stops of other types. -/
theorem Alone.same (h' : SameUpToStops S π π') : Alone o c π' := fun s hs => by
  have h1 := h s hs
  rw [h' s (by rw [h1]; exact hS s hs), h1]

/-- The singlets are among the words without stops. -/
theorem Alone.le_withoutStop : singlets o c ≤ withoutStop S π := by
  rw [singlets, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, withoutStop]
  exact Nat.card_le_card_of_injective (fun s : {s // c s = o} => (⟨Quot.mk _ s.1, fun t ht =>
    h.eq_of_mk s.2 ht.symm ▸ hS _ s.2⟩ : {z : Quot fun x y => y = π x // ∀ s, Quot.mk _ s = z → ¬S s}))
      fun s s' hs => (Subtype.ext (h.eq_of_mk s.2 (congrArg Subtype.val hs))).symm

/-- **The exponents fit together**: that of the product cut at the stops, and `2w` for the factor `ħ^w`. -/
theorem Alone.exponent_cut : singletMesonExponent (cycleCount (cut S π)) (singlets o c) (stops S) +
    2 * (withStop S π - 1) = exponent o c π := by
  have h1 := h.le_withoutStop hS
  have h2 := withoutStop_add S π
  have h3 := withoutStop_add S (cut S π)
  have h4 := withStop_pos (S := S) (π := π)
  rw [(oneStop_cut (S := S) (π := π)).withStop_eq, (same_cut (S := S) (π := π)).withoutStop] at h3
  rw [exponent, singletMesonExponent]
  omega

/-- The exponent is one, that is, the product is a single singlet, for all permutations which are the same up to the
stops, or for none of them. -/
theorem Alone.exponent_same (h' : SameUpToStops S π π') (h1 : exponent o c π' = 1) : exponent o c π = 1 := by
  have h2 := h.le_withoutStop hS
  have h3 := withoutStop_add S π
  have h4 := withoutStop_add S π'
  have h5 := h'.withoutStop
  have h6 := withStop_pos (S := S) (π := π)
  have h7 := withStop_pos (S := S) (π := π')
  rw [exponent] at h1 ⊢
  omega

/-- The coefficients which are allowed for a product of singlets, mesons and closed words. -/
theorem Alone.allowed (h1 : OneStop S π) (hk : 0 < k) {x : Coeff A R} (hx : Allowed o (exponent o c π) x) :
    Allowed o (singletMesonExponent (cycleCount π) (singlets o c) (stops S)) x := by
  have h2 := h.le_withoutStop hS
  have h3 := withoutStop_add S π
  have h4 := cycleCount_pos hk π
  rw [h1.withStop_eq] at h3
  rw [exponent] at hx
  rw [singletMesonExponent]
  exact ⟨by omega, fun h5 => hx.2 (by omega)⟩

end Letters

/-! ## The values -/

variable {odd : ι → Bool} {q : Types ι A} {H : ℕ}

section Value

variable {τ : I → A} {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I]
  (κ : Subalgebra.center ℂ R) (N : A → ℕ)

variable (o f) in
/-- The value of a combination of products of words, sorted by the numbers of the words, of the singlets and of the
letters with rows of the type `f`. -/
def singletMesonWords : Words odd H →ₗ[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  (Polynomial.lsum fun n => sortedWords (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) f F e fun m u =>
    (LinearMap.lcomp ℂ _ (singletMesonWeight o f κ N (singletMesonExponent m n u))) ∘ₗ
      TensorProduct.mk ℂ (In F.odd H) R) ∘ₗ (countSinglets q o odd H).toLinearMap

theorem singletMesonWords_derivative (a : Fin H) (x : Words odd H) :
    singletMesonWords o f F e κ N (derivative odd a x) = 0 := by
  rw [singletMesonWords, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply, Polynomial.sum_def]
  exact Finset.sum_eq_zero fun n _ => by rw [countSinglets_derivative, sortedWords_derivative]

variable (o f) in
/-- **The value of an interaction in singlets, mesons and closed words**, for the indices `I`, for the numbers `N a` of
the indices of the types `a ≠ o, f`, and for the even parameter `κ`. The coefficients are polynomials in the variable
`ħ`, with the value `κ²`, and the `ν_a`. -/
def singletMesonValue : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  TensorProduct.lift (liftClasses (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) (singletMesonWords o f F e κ N)
    (singletMesonWords_derivative F e κ N))

theorem singletMesonValue_of_count {x : Words odd H} {m n u : ℕ}
    (h : countWords _ x = Polynomial.X ^ m * Polynomial.C x)
    (h1 : countSinglets q o odd H x = Polynomial.X ^ n * Polynomial.C x)
    (h2 : countSinglets q f odd H x = Polynomial.X ^ u * Polynomial.C x) (c : Coeff A R) :
    singletMesonValue o f F e κ N (wordClass odd H x ⊗ₜ[ℂ] c) =
      F.localClass (evaluate e x) ⊗ₜ[ℂ] singletMesonWeight o f κ N (singletMesonExponent m n u) c := by
  change singletMesonWords o f F e κ N x c = _
  rw [singletMesonWords, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h1, Polynomial.X_pow_mul_C,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp),
    sortedWords_of_count F e _ h h2]
  rfl

/-- **The value for letters with a permutation** is a sum over the indices. -/
theorem singletMesonValue_traceClass {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (K : JetClass k H)
    (c : Coeff A R) : singletMesonValue o f F e κ N (traceClass odd H i π K ⊗ₜ[ℂ] c) = traceSum i π fun y =>
      F.realizeClass (e.name ∘ y) K ⊗ₜ[ℂ] singletMesonWeight o f κ N (singletMesonExponent (cycleCount π)
        (singlets o (q.src ∘ i)) (stops (rowsOf q f i))) c := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [traceClass_apply, singletMesonValue_of_count F e κ N (countWords_traces i π Q) (countSinglets_traces i π Q)
    (countSinglets_traces i π Q), evaluate_traces F e h, map_sum, sum_tmul, traceSum_closed h,
    singlets_rowsOf (f := f)]
  rfl

/-- **The formula for the values.** Let `s₁, …, s_n` be letters of singlets, let `M` be a list of mesons and `W` a list
of `b` words without the type `f`, both without singlets, and let `h_o = h_f = 0`. The product with the coefficient
`ħ^k ∏ ν_a^(h_a) r` has the value `κ^(2k + 2b + 2[m > 0] + 2∑h_a + n - 2) ∏ N_a^(h_a) s₁ ⋯ s_n M₁ ⋯ M_m tr w₁ ⋯ tr w_b ⊗
r`, where a singlet and a meson stand for their traces. Let the exponent of `κ` not be negative (`hw`). This excludes
only a single singlet and the empty product, both with `k = 0` and `h = 0`. -/
theorem singletMesonValue_product (hof : o ≠ f) (S : List (Jet ι H)) (hS : ∀ j ∈ S, q.src j.1 = o)
    (M W : List (List (Jet ι H))) (ho : ∀ w ∈ M ++ W, ∀ j ∈ w, q.src j.1 ≠ o)
    (hM : ∀ w ∈ M, w.countP (fun j => q.src j.1 = f) = 1) (hW : ∀ w ∈ W, ∀ j ∈ w, q.src j.1 ≠ f) (k : ℕ) (h : A →₀ ℕ)
    (h0 : h o = 0) (h1 : h f = 0) (r : R)
    (hw : 2 ≤ 2 * k + 2 * W.length + (if 0 < M.length then 2 else 0) + 2 * (h.sum fun _ n => n) + S.length) :
    singletMesonValue o f F e κ N (wordClass odd H (wordProduct _ (S.map (fun j => [j]) ++ (M ++ W))) ⊗ₜ[ℂ]
      ((MvPolynomial.X none ^ k * h.prod fun a n => MvPolynomial.X (some a) ^ n) ⊗ₜ[ℂ] r)) =
      F.localClass ((S.map fun j => (block e j).trace).prod *
        ((M ++ W).map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
          ((κ : R) ^ (2 * k + 2 * W.length + (if 0 < M.length then 2 else 0) + 2 * (h.sum fun _ n => n) + S.length -
            2) * ((h.prod fun a n => N a ^ n : ℕ) * r)) := by
  have h2 (L : List (List (Jet ι H))) (a : A) (hL : ∀ w ∈ L, ∀ j ∈ w, q.src j.1 ≠ a) :
      (L.map fun w => w.countP fun j => q.src j.1 = a).sum = 0 := List.sum_eq_zero fun m hm => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hm
    exact List.countP_eq_zero.mpr fun j hj => by simpa using hL w hw' j hj
  have h3 : ((S.map fun j => [j]).map fun w : List (Jet ι H) => w.countP fun j => q.src j.1 = o).sum = S.length := by
    rw [List.map_map, List.map_congr_left (g := fun _ => 1) fun j hj => by simp [hS j hj], List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one]
  have h4 : (M.map fun w => w.countP fun j => q.src j.1 = f).sum = M.length := by
    rw [List.map_congr_left (g := fun _ => 1) hM, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  have h5 := h2 (S.map fun j => [j]) f fun w hw j hj => by
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hw
    rw [List.mem_singleton.mp hj, hS j' hj']
    exact hof
  have h6 : singletMesonExponent (S.map (fun j => [j]) ++ (M ++ W)).length
      ((S.map (fun j => [j]) ++ (M ++ W)).map fun w => w.countP fun j => q.src j.1 = o).sum
        ((S.map (fun j => [j]) ++ (M ++ W)).map fun w => w.countP fun j => q.src j.1 = f).sum =
          2 * W.length + (if 0 < M.length then 2 else 0) + S.length := by
    rw [List.map_append, List.sum_append, h3, h2 _ o ho, List.map_append, List.sum_append, h5, List.map_append,
      List.sum_append, h4, h2 _ f hW, List.length_append, List.length_append, List.length_map, singletMesonExponent]
    split_ifs <;> omega
  rw [singletMesonValue_of_count F e κ N (countWords_wordProduct _ _) (countLetters_wordProduct _ _ _)
    (countLetters_wordProduct _ _ _), h6, singletMesonWeight_monomial hof _ _ _ h0 h1 _ (by omega), wordProduct,
    map_list_prod, List.map_map, List.map_append, List.prod_append, List.map_map]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (congrArg F.localClass (congrArg₂ (· * ·) (congrArg List.prod
    (List.map_congr_left fun j _ => ?_)) (congrArg List.prod (List.map_congr_left fun w _ => evaluate_word e w))))
      (congrArg (· * _) (congrArg (_ ^ ·) (by omega)))
  rw [Function.comp_apply, Function.comp_apply, evaluate_word, product_cons, product_nil, mul_one]

/-! ### Families of words -/

variable (o f) in
/-- The values of the coefficients of a family of products of singlets, mesons and words. -/
def TraceFamily.singletMesonCoeff (g : TraceFamily q H (Coeff A R)) (i : g.Index) : R :=
  singletMesonWeight o f κ N (singletMesonExponent (g.word i).words (singlets o (q.src ∘ (g.word i).label))
    (stops (rowsOf q f (g.word i).label))) (g.coeff i)

/-- **The value of a sum of words** is the sum of the words in the entries. -/
theorem TraceFamily.singletMesonValue_sum (g : TraceFamily q H (Coeff A R)) :
    singletMesonValue o f F e κ N (g.sum odd) = (g.expandWith e (g.singletMesonCoeff o f κ N)).value F := by
  rw [TraceFamily.sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (singletMesonValue_traceClass F e κ N (g.word i).closed _ _).trans
    (traceSum_closed (g.word i).closed _)) ?_
  exact (Fintype.sum_sigma fun x : Σ i, Typed τ (q.src ∘ (g.word i).label) =>
    F.wordClass ((g.word x.1).entry e x.2) ⊗ₜ[ℂ] g.singletMesonCoeff o f κ N x.1).symm

end Value

/-- The letters of the type `o` are not among those with rows of the type `f`. -/
theorem singlet_not_rowsOf (hof : o ≠ f) {k : ℕ} (i : Fin k → ι) (s : Fin k) (h : (q.src ∘ i) s = o) :
    ¬rowsOf q f i s := fun h1 => hof (h.symm.trans h1)

end HTProof.Uniform
end
