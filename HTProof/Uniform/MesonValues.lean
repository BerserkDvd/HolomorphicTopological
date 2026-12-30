module

public import HTProof.Uniform.MesonWords
public import HTProof.Uniform.SingletValues

/-!
# The values of interactions with mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. The value of
a product of `m` mesons and `b` closed words without the type `f` has the factor `ħ^(b-1)` for `m = 0`, and `ħ^b` for
`m ≥ 1` (`mesonExponent`). So all mesons together have the factor of one trace. The coefficients are polynomials in the
variable `ħ` and the `ν_a`, with the values `ħ` and `ħ N_a` (`Coeff.loopValue`).

* `mesonValue_product`: the formula of `SPEC.md`,
  `ev(M₁ ⋯ M_m w₁ ⋯ w_b ⊗ ħ^k ν^h r) = M₁ ⋯ M_m tr w₁ ⋯ tr w_b ⊗ ħ^(k + b - 1 + [m > 0]) (ħ N)^h r`.
* `mesonValue_toMesons`: the map `Φ` to mesons does not change the values, if there is one index of the type `f`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν : Type} {odd : ι → Bool} {q : Types ι A} {τ : I → A} {H T : ℕ} {f : A} {R : Type} [Ring R]
  [Algebra ℂ R]

/-! ## The powers of `ħ` -/

/-- **The exponent of `ħ`** for `m` words, of which `n` are mesons: `b - 1 + [n > 0]` for `b = m - n`. -/
def mesonExponent (m n : ℕ) : ℕ := m - n + min n 1 - 1

/-- **The exponents fit together.** For a product of closed words with a permutation `π` the exponent of the mesons and
what is missing for the words with letters with rows of the type `f` add up to the number of the words minus one. -/
theorem mesonExponent_cut {k : ℕ} (hk : 0 < k) (S : Fin k → Prop) (π : Perm (Fin k)) :
    mesonExponent (cycleCount (cut S π)) (stops S) + (withStop S π - 1) = cycleCount π - 1 := by
  have h1 := withoutStop_add S (cut S π)
  rw [(oneStop_cut (S := S) (π := π)).withStop_eq, (same_cut (S := S) (π := π)).withoutStop] at h1
  rw [cycleCount_sub_one hk S π, mesonExponent, ← h1, Nat.add_sub_cancel]

variable (f) in
/-- The value of a coefficient for a product of `m` words, of which `n` are mesons. -/
def mesonWeight (P : Parameters R) (N : A → ℕ) (m n : ℕ) : Coeff A R →ₗ[ℂ] R :=
  LinearMap.mulLeft ℂ (P.hbar ^ mesonExponent m n) ∘ₗ (Coeff.loopValue f P N).toLinearMap

theorem mesonWeight_apply (P : Parameters R) (N : A → ℕ) (m n : ℕ) (c : Coeff A R) :
    mesonWeight f P N m n c = P.hbar ^ mesonExponent m n * Coeff.loopValue f P N c := rfl

theorem mesonWeight_parity (P : Parameters R) (N : A → ℕ) (m n : ℕ) (c : Coeff A R) :
    P.parity (mesonWeight f P N m n c) = mesonWeight f P N m n (Coeff.parity A P c) := by
  rw [mesonWeight_apply, map_mul, map_pow, P.even, Coeff.loopValue_parity]
  rfl

theorem mesonWeight_mem (P : Parameters R) (N : A → ℕ) (m n : ℕ) {c : Coeff A R} (hc : c ∈ Coeff.ideal A P) :
    mesonWeight f P N m n c ∈ P.ideal := P.ideal.mul_mem_left _ (Coeff.loopValue_mem P hc)

/-! ## The value -/

section Value

variable (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I] (P : Parameters R) (N : A → ℕ)

variable (f) in
/-- An interaction with the value of the coefficient for a product of `m` words, of which `n` are mesons. -/
def withMesons (m n : ℕ) : In F.odd H →ₗ[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  (LinearMap.lcomp ℂ _ (mesonWeight f P N m n)) ∘ₗ TensorProduct.mk ℂ (In F.odd H) R

theorem withMesons_apply (m n : ℕ) (y : In F.odd H) (c : Coeff A R) :
    withMesons f F P N m n y c = y ⊗ₜ[ℂ] mesonWeight f P N m n c := rfl

variable (f) in
/-- The value of a combination of products of words, sorted by the numbers of the words and of the letters with rows of
the type `f`. -/
abbrev mesonWords : Words odd H →ₗ[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  sortedWords (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) f F e (withMesons f F P N)

variable (f) in
/-- **The value of an interaction in mesons** and closed words without the type `f`, for the indices `I`, for the
numbers `N a` of the indices of the types `a ≠ f` and for the loop parameter of `P`. The coefficients are polynomials in
the variable `ħ` and the `ν_a`. The terms are sorted by the numbers of the words and of the letters with rows of the
type `f`. -/
def mesonValue : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  TensorProduct.lift (liftClasses (M := Coeff A R →ₗ[ℂ] In F.odd H ⊗[ℂ] R) (mesonWords f F e P N)
    (sortedWords_derivative F e _))

theorem mesonValue_tmul (x : Words odd H) (c : Coeff A R) :
    mesonValue f F e P N (wordClass odd H x ⊗ₜ[ℂ] c) = mesonWords f F e P N x c := rfl

/-- The number of the letters with rows of the type `f`. -/
theorem singlets_rowsOf {k : ℕ} (i : Fin k → ι) : singlets f (q.src ∘ i) = stops (rowsOf q f i) :=
  (Fintype.card_subtype _).symm

/-- **The value for letters with a permutation** is a sum over the indices. -/
theorem mesonValue_traceClass {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (K : JetClass k H)
    (c : Coeff A R) : mesonValue f F e P N (traceClass odd H i π K ⊗ₜ[ℂ] c) = traceSum i π fun y =>
      F.realizeClass (e.name ∘ y) K ⊗ₜ[ℂ] mesonWeight f P N (cycleCount π) (stops (rowsOf q f i)) c := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [traceClass_apply, mesonValue_tmul, sortedWords_of_count F e _ (countWords_traces i π Q)
    (countSinglets_traces i π Q), evaluate_traces F e h, map_sum, map_sum, LinearMap.sum_apply, traceSum_closed h,
    singlets_rowsOf]
  rfl

/-- The value of a product of words with a coefficient. -/
theorem mesonValue_words (L : List (List (Jet ι H))) (c : Coeff A R) :
    mesonValue f F e P N (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) =
      F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
        mesonWeight f P N L.length (L.map fun w => w.countP fun j => q.src j.1 = f).sum c := by
  rw [mesonValue_tmul, sortedWords_of_count F e _ (countWords_wordProduct _ L) (countLetters_wordProduct _ _ L),
    withMesons_apply, wordProduct, map_list_prod, List.map_map]
  congr 3
  exact List.map_congr_left fun w _ => evaluate_word e w

/-- **The formula of `SPEC.md` for the values.** Let `M` be a list of `m` mesons, that is, words with exactly one letter
with rows of the type `f`, let `W` be a list of `b` words without such letters, `m + b ≥ 1`, and let `h_f = 0`. The
product with the coefficient `ħ^k ∏ ν_a^(h_a) r` has the value
`M₁ ⋯ M_m tr w₁ ⋯ tr w_b ⊗ ħ^(k + b - 1 + [m > 0]) ∏ (ħ N_a)^(h_a) r`, where a meson stands for its trace. -/
theorem mesonValue_product (M W : List (List (Jet ι H))) (hM : ∀ w ∈ M, w.countP (fun j => q.src j.1 = f) = 1)
    (hW : ∀ w ∈ W, ∀ j ∈ w, q.src j.1 ≠ f) (h0 : 0 < M.length + W.length) (k : ℕ) (h : A →₀ ℕ) (hf : h f = 0) (r : R) :
    mesonValue f F e P N (wordClass odd H (wordProduct _ (M ++ W)) ⊗ₜ[ℂ]
      ((MvPolynomial.X none ^ k * h.prod fun a n => MvPolynomial.X (some a) ^ n) ⊗ₜ[ℂ] r)) =
        F.localClass ((M.map fun w => (Strings.product (block e) w).trace).prod *
          (W.map fun w => (Strings.product (block e) w).trace).prod) ⊗ₜ[ℂ]
            (P.hbar ^ (k + W.length + (if 0 < M.length then 1 else 0) - 1 + h.sum fun _ n => n) *
              ((h.prod fun a n => N a ^ n : ℕ) * r)) := by
  have h1 : (M.map fun w => w.countP fun j => q.src j.1 = f).sum = M.length := by
    rw [List.map_congr_left (g := fun _ => 1) hM, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  have h2 : (W.map fun w => w.countP fun j => q.src j.1 = f).sum = 0 := List.sum_eq_zero fun m hm => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hm
    exact List.countP_eq_zero.mpr fun j hj => by simpa using hW w hw' j hj
  have h3 : mesonExponent (M ++ W).length M.length + (k + h.sum fun _ n => n) =
      k + W.length + (if 0 < M.length then 1 else 0) - 1 + h.sum fun _ n => n := by
    rw [mesonExponent, List.length_append, Nat.add_sub_cancel_left]
    split_ifs with h4 <;> omega
  have h4 : ((M ++ W).map fun w => w.countP fun j => q.src j.1 = f).sum = M.length := by
    rw [List.map_append, List.sum_append, h1, h2, add_zero]
  rw [mesonValue_words, h4, mesonWeight_apply, Coeff.loopValue_monomial P k h hf r, ← mul_assoc, ← pow_add, h3,
    List.map_append, List.prod_append]

variable {N} in
/-- **The map `Φ` does not change the values.** Let there be one index of the type `f`. The value of a product of closed
words with exact powers of `ħ`, as in M2, is the value of the product of its mesons. -/
theorem mesonValue_toMesons_traceClass (hτ : sizes τ f = 1) {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)}
    (h : q.Closed i π) (K : JetClass k H) (c : Coeff A R) :
    mesonValue f F e P (sizes τ) (toMesons q f (traceClass odd H i π K ⊗ₜ[ℂ] c)) =
      value F e P (traceClass odd H i π K ⊗ₜ[ℂ] c) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [toMesons_traceClass hk h, mesonValue_traceClass F e P _ (closed_same h same_cut), traceSum_same hτ h same_cut,
    traceSum_closed h, value_tmul, classValue_traces F e _ h, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mesonWeight_apply, Coeff.loopValue_loop, Coeff.loopValue_fold P hτ, ← mul_assoc, ← pow_add,
    mesonExponent_cut hk, LoopPolynomial.times_tmul]

variable {N} in
/-- The same for the sum of a family of products of closed words. -/
theorem TraceFamily.mesonValue_toMesons (hτ : sizes τ f = 1) (g : TraceFamily q H (Coeff A R)) :
    mesonValue f F e P (sizes τ) (toMesons q f (g.sum odd)) = value F e P (g.sum odd) := by
  rw [TraceFamily.sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => mesonValue_toMesons_traceClass F e P hτ (g.word i).pos (g.word i).closed _ _

variable {N} in
/-- **The map `Φ` does not change the values** of the products of closed words, if there is one index of the type
`f`. -/
theorem mesonValue_toMesons (hτ : sizes τ f = 1) {P₀ : Parameters R} {free : ι → Prop} {d : ℕ}
    {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P₀ free d) :
    mesonValue f F e P (sizes τ) (toMesons q f y) = value F e P y := by
  obtain ⟨g, -, rfl⟩ := mem_couplings_iff.mp hy
  exact g.mesonValue_toMesons F e P hτ

end Value

/-! ## Families of words -/

section Family

variable (P : Parameters R) (N : A → ℕ)

variable (f) in
/-- The values of the coefficients of a family of products of mesons and words. -/
def TraceFamily.mesonCoeff (g : TraceFamily q H (Coeff A R)) (i : g.Index) : R :=
  mesonWeight f P N (g.word i).words (stops (rowsOf q f (g.word i).label)) (g.coeff i)

/-- **The value of a sum of words** is the sum of the words in the entries. -/
theorem TraceFamily.mesonValue_sum [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (g : TraceFamily q H (Coeff A R)) :
    mesonValue f F e P N (g.sum odd) = (g.expandWith e (g.mesonCoeff f P N)).value F := by
  rw [TraceFamily.sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (mesonValue_traceClass F e P N (g.word i).closed _ _).trans
    (traceSum_closed (g.word i).closed _)) ?_
  exact (Fintype.sum_sigma fun x : Σ i, Typed τ (q.src ∘ (g.word i).label) =>
    F.wordClass ((g.word x.1).entry e x.2) ⊗ₜ[ℂ] g.mesonCoeff f P N x.1).symm

end Family

end HTProof.Uniform
end
