module

public import HTProof.Strings.Stops
public import HTProof.Uniform.MesonCoefficients
public import HTProof.Uniform.Surfaces
public import HTProof.Uniform.WordMaps

/-!
# Words cut into mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. A closed word
in which exactly one letter has rows of the type `f` is a meson. The trace of a closed word with `m ≥ 1` such letters is
the product of `m` mesons, because the index of the type `f` has only one value. In the terms of
`HTProof/Strings/Stops.lean` the letters whose rows have the type `f` are the stops (`rowsOf q f`).

* `traceSum_same`: for one index of the type `f` the sum over the indices is the same for permutations which are the
  same up to the stops. There is no sign.
* `toMesons q f` is the map `Φ` of `SPEC.md`. It replaces every closed word with the type `f` by the product of its
  mesons, `ħ²` by the square of the variable `ħ`, and `ν_f` by `ħ`. The other words do not change. If `b_f ≥ 1` words
  have letters with rows of the type `f`, there is the factor `ħ^(b_f - 1)`. For letters with a permutation this is
  `toMesons_traceClass`.
* `toMesons_mapBy`: it commutes with linear maps of the parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I : Type} {odd : ι → Bool} {q : Types ι A} {H : ℕ} {f : A} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S]
  [Algebra ℂ S]

/-! ## The letters with rows of the type `f` -/

variable (q f) in
/-- **The letters whose rows have the type `f`**, among given letters. -/
abbrev rowsOf {k : ℕ} (i : Fin k → ι) (s : Fin k) : Prop := q.src (i s) = f

/-- If there is one index of the type `f`, two indices of this type are equal. -/
theorem index_unique [Finite I] {τ : I → A} (hτ : sizes τ f = 1) {p p' : I} (hp : τ p = f) (hp' : τ p' = f) :
    p = p' := by
  have h := (Nat.card_eq_one_iff_unique.mp hτ).1
  exact congrArg Subtype.val (h.elim ⟨p, hp⟩ ⟨p', hp'⟩)

section Closed

variable {k : ℕ} {i : Fin k → ι} {π π' : Perm (Fin k)}

/-- The words remain closed for a permutation which is the same up to the letters with rows of the type `f`. -/
theorem closed_same (h : q.Closed i π) (h' : SameUpToStops (rowsOf q f i) π π') : q.Closed i π' := fun s => by
  by_cases hs : rowsOf q f i (π s)
  · exact (h s).trans (hs.trans ((h'.stop_iff s).mpr hs).symm)
  · rw [h' s hs, h s]

variable {τ : I → A} [Fintype I] (hτ : sizes τ f = 1)
include hτ

/-- The entries of the matrices along the words are the same. -/
theorem entries_same (h : q.Closed i π) (h' : SameUpToStops (rowsOf q f i) π π') (p : Typed τ (q.src ∘ i)) :
    entries (closed_same h h') p = entries h p := funext fun s => by
  have h1 : p.1 (π' s) = p.1 (π s) := by
    by_cases hs : rowsOf q f i (π s)
    · exact index_unique hτ ((p.2 _).trans ((h'.stop_iff s).mpr hs)) ((p.2 _).trans hs)
    · rw [h' s hs]
  refine Subtype.ext ?_
  change (i s, p.1 s, p.1 (π' s)) = (i s, p.1 s, p.1 (π s))
  rw [h1]

/-- **For one index of the type `f` the order of the mesons does not matter.** The sum over the indices is the same for
permutations of the letters which are the same up to the letters with rows of the type `f`. -/
theorem traceSum_same {M : Type*} [AddCommMonoid M] (h : q.Closed i π)
    (h' : SameUpToStops (rowsOf q f i) π π') (Φ : (Fin k → Entry q τ) → M) :
    traceSum i π' Φ = traceSum i π Φ := by
  rw [traceSum_closed h, traceSum_closed (closed_same h h')]
  exact Finset.sum_congr rfl fun p _ => congrArg Φ (entries_same hτ h h' p)

end Closed

/-! ## The map to mesons -/

variable (odd q f H) in
/-- The words cut into mesons, with the power of `ħ`. -/
def mesonTraces (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) :
    Jets (Fin k) H →ₗ[ℂ] Classes odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
  ((TensorProduct.mk ℂ _ _).flip (MvPolynomial.X none ^ (withStop (rowsOf q f i) π - 1))) ∘ₗ
    traceClass odd H i (cut (rowsOf q f i) π) ∘ₗ jetClass k H

theorem mesonTraces_apply {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    mesonTraces odd q H f k i π Q = traceClass odd H i (cut (rowsOf q f i) π) (jetClass k H Q) ⊗ₜ[ℂ]
      (MvPolynomial.X none ^ (withStop (rowsOf q f i) π - 1)) := rfl

theorem exists_mesonClass (odd : ι → Bool) (q : Types ι A) (H : ℕ) (f : A) :
    ∃ L : Classes odd H →ₗ[ℂ] Classes odd H ⊗[ℂ] MvPolynomial (Option A) ℂ, ∀ X : TraceWord q H,
      L (X.class' odd) = mesonTraces odd q H f X.len X.label X.next (tensorJets X.jet) := by
  refine exists_classMap (mesonTraces odd q H f) (fun {k k'} i π ρ Q _ => ?_) fun {k} i π a Q _ => ?_
  · have h : rowsOf q f (i ∘ ρ.symm) = rowsOf q f i ∘ ρ.symm := rfl
    rw [mesonTraces_apply, mesonTraces_apply, h, cut_permCongr, withStop_permCongr, traceClass_renumber, smul_tmul']
  · rw [mesonTraces_apply, traceClass_apply, traces_total, wordClass_derivative, zero_tmul]

variable (odd q H f) in
/-- The words cut into mesons, with a power of the variable `ħ`. -/
def mesonClass : Classes odd H →ₗ[ℂ] Classes odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
  (exists_mesonClass odd q H f).choose

theorem mesonClass_traceClass {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (K : JetClass k H) : mesonClass odd q H f (traceClass odd H i π K) =
      traceClass odd H i (cut (rowsOf q f i) π) K ⊗ₜ[ℂ] (MvPolynomial.X none ^ (withStop (rowsOf q f i) π - 1)) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, map_add, hQ, hQ', map_add, add_tmul]
  | monomial d z =>
    have h1 : MvPolynomial.monomial d z = z • tensorJets (separate d) := by
      rw [tensor_separate, ← map_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_tmul']
    exact congrArg (z • ·) ((exists_mesonClass odd q H f).choose_spec ⟨⟨k, hk, i, separate d⟩, π, h⟩)

/-- The multiplication of a polynomial with a coefficient, as a linear function of both. -/
def polyTimes : Coeff A R →ₗ[ℂ] MvPolynomial (Option A) ℂ →ₗ[ℂ] Coeff A R :=
  (LinearMap.lcomp ℂ _ (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := MvPolynomial (Option A) ℂ)
    (B := R)).toLinearMap) ∘ₗ (LinearMap.mul ℂ (Coeff A R)).flip

theorem polyTimes_apply (c : Coeff A R) (p : MvPolynomial (Option A) ℂ) : polyTimes c p = (p ⊗ₜ[ℂ] 1) * c := rfl

variable (q f) in
/-- **The map `Φ` of `SPEC.md`** from interactions in words to interactions in mesons and words without the type `f`. It
replaces every closed word with the type `f` by the product of its mesons, `ħ²` by the square of the variable `ħ`, and
`ν_f` by `ħ`. The other words do not change. If `b_f ≥ 1` of the words have letters with rows of the type `f`, there is
the factor `ħ^(b_f - 1)`. For letters with a permutation see `toMesons_traceClass`. -/
def toMesons : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Classes odd H ⊗[ℂ] Coeff A R :=
  TensorProduct.lift (LinearMap.flip ((LinearMap.lTensorHom (Classes odd H)) ∘ₗ polyTimes ∘ₗ
    (Coeff.fold f).toLinearMap) ∘ₗ mesonClass odd q H f)

theorem toMesons_tmul (x : Classes odd H) (c : Coeff A R) :
    toMesons q f (x ⊗ₜ[ℂ] c) = (polyTimes (Coeff.fold f c)).lTensor _ (mesonClass odd q H f x) := rfl

/-- **The map `Φ` for letters with a permutation.** The words are cut at the letters with rows of the type `f`. The
number of the words with such letters is `withStop`. -/
theorem toMesons_traceClass {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (K : JetClass k H) (c : Coeff A R) : toMesons q f (traceClass odd H i π K ⊗ₜ[ℂ] c) =
      traceClass odd H i (cut (rowsOf q f i) π) K ⊗ₜ[ℂ]
        (Coeff.loop (withStop (rowsOf q f i) π - 1) * Coeff.fold f c) := by
  rw [toMesons_tmul, mesonClass_traceClass hk h, LinearMap.lTensor_tmul]
  rfl

/-- **Linear maps of the parameters** commute with the map to mesons. -/
theorem toMesons_mapBy (u : R →ₗ[ℂ] S) (y : Classes odd H ⊗[ℂ] Coeff A R) :
    toMesons q f ((Coeff.mapBy u).lTensor _ y) = (Coeff.mapBy u).lTensor _ (toMesons q f y) := by
  have h (c : Coeff A R) : (Coeff.mapBy u).comp (polyTimes c) = polyTimes (Coeff.mapBy u c) := LinearMap.ext fun p => by
    rw [LinearMap.comp_apply, polyTimes_apply, polyTimes_apply]
    induction c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul g r => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Coeff.mapBy_tmul, Coeff.mapBy_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c =>
    rw [LinearMap.lTensor_tmul, toMesons_tmul, toMesons_tmul, Coeff.specialize_mapBy, ← h, LinearMap.lTensor_comp_apply]

/-! ## Products of words -/

namespace TraceWord

variable (X : TraceWord q H)

variable (f) in
/-- **A product of mesons and closed words without the type `f`**: every word has at most one letter with rows of the
type `f`. -/
abbrev Mesonic : Prop := OneStop (rowsOf q f X.label) X.next

/-- The same letters with another permutation, which is the same up to the letters with rows of the type `f`. -/
def withNext (π : Perm (Fin X.len)) (h : SameUpToStops (rowsOf q f X.label) X.next π) : TraceWord q H :=
  ⟨X.toJetWord, π, closed_same X.closed h⟩

variable (f) in
/-- **The product of the mesons** of all words, and of the words without the type `f`. -/
def cut : TraceWord q H := X.withNext (f := f) (Strings.cut (rowsOf q f X.label) X.next) same_cut

variable (f) in
/-- **All mesons in one closed word.** The order is arbitrary. -/
def join : TraceWord q H :=
  X.withNext (f := f) (exists_join (rowsOf q f X.label) X.next).choose (exists_join _ _).choose_spec.1

variable (f) in
/-- The number of the words with letters with rows of the type `f`. -/
abbrev flavourWords : ℕ := withStop (rowsOf q f X.label) X.next

theorem cut_mesonic : (X.cut f).Mesonic f := oneStop_cut

theorem join_joined : Joined (rowsOf q f X.label) (X.join f).next := (exists_join _ _).choose_spec.2

theorem join_flavourWords : (X.join f).flavourWords f - 1 = 0 := Nat.sub_eq_zero_of_le X.join_joined.withStop_le

variable {X}

/-- A product of mesons is obtained if the mesons are joined and cut again. -/
theorem Mesonic.cut_join (h : X.Mesonic f) : (X.join f).cut f = X := by
  have h1 : Strings.cut (rowsOf q f X.label) (X.join f).next = X.next :=
    (SameUpToStops.symm (exists_join (rowsOf q f X.label) X.next).choose_spec.1).cut_eq h
  obtain ⟨Y, π, hc⟩ := X
  unfold cut withNext
  congr 1

variable (X)

/-- The map `Φ` for a product of words. -/
theorem toMesons_class (c : Coeff A R) : toMesons q f (X.class' odd ⊗ₜ[ℂ] c) =
    (X.cut f).class' odd ⊗ₜ[ℂ] (Coeff.loop (X.flavourWords f - 1) * Coeff.fold f c) :=
  toMesons_traceClass X.pos X.closed _ c

end TraceWord

namespace TraceFamily

variable (g : TraceFamily q H (Coeff A R))

variable (f) in
/-- **The families for couplings with mesons**: all words are mesons or do not contain the type `f`, and the
coefficients do not contain `ν_f`. -/
def Mesonic : Prop := ∀ i, (g.word i).Mesonic f ∧ Coeff.atOne f (g.coeff i) = g.coeff i

variable (f) in
/-- The map `Φ` for a family of products of words. -/
def cut : TraceFamily q H (Coeff A R) :=
  ⟨g.Index, g.finite, fun i => (g.word i).cut f, g.parity, fun i =>
    Coeff.loop ((g.word i).flavourWords f - 1) * Coeff.fold f (g.coeff i)⟩

variable (f) in
/-- The mesons of each product joined to one closed word, with `ν_f` in place of the variable `ħ`. -/
def join : TraceFamily q H (Coeff A R) :=
  ⟨g.Index, g.finite, fun i => (g.word i).join f, g.parity, fun i => Coeff.unfold f (g.coeff i)⟩

theorem cut_mesonic : (g.cut f).Mesonic f := fun i => ⟨(g.word i).cut_mesonic, by
  change Coeff.atOne f (Coeff.loop _ * Coeff.fold f (g.coeff i)) = Coeff.loop _ * Coeff.fold f (g.coeff i)
  rw [map_mul, Coeff.atOne_loop, Coeff.atOne_fold]⟩

theorem toMesons_sum : toMesons q f (g.sum odd) = (g.cut f).sum odd := by
  rw [sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (g.word i).toMesons_class _

variable {g} in
/-- **Every combination of products of mesons is in the image of `Φ`.** -/
theorem Mesonic.toMesons_join (h : g.Mesonic f) : toMesons q f ((g.join f).sum odd) = g.sum odd := by
  rw [toMesons_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((g.word i).join f).cut f).class' odd ⊗ₜ[ℂ] (Coeff.loop (((g.word i).join f).flavourWords f - 1) *
    Coeff.fold f (Coeff.unfold f (g.coeff i))) = _
  rw [(h i).1.cut_join, TraceWord.join_flavourWords, Coeff.loop_zero, one_mul, Coeff.fold_unfold (h i).2]

end TraceFamily

end HTProof.Uniform
end
