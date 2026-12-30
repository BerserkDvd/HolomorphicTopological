module

public import HTProof.Strings.StopWords
public import HTProof.Uniform.AddedField
public import HTProof.Uniform.MesonEta

/-!
# Local operators in mesons

Layer D, for statement M4 (c) of `SPEC.md`, section 8, with the mesons of M9. A local operator is an element of
the algebra of cyclic words, with nothing divided out. Let `f` be the type of which there is exactly one index.

* `toMesonOperators q f` is the map `Φ` on local operators: every closed word with the type `f` is replaced by the
  product of its mesons, `ħ²` by the square of the variable `ħ`, and `ν_f` by `ħ`. The other words do not change. If
  `b ≥ 1` of the words have letters with rows of the type `f`, there is the factor `ħ^(b-1)`.
* To the theory let a field `s` without pairing be added (`AddedField.lean`). For a local operator `x` let
  `smearAdded G x` be the interaction `∫ x [s]`. It determines `x` (`smearAdded_injective`). If the rows of `s` have a
  type `a ≠ f`, then `Φ(∫ x [s]) = ∫ Φ(x) [s]` (`toMesons_smear`). If `a = f`, there is one more factor `ħ` for the
  operators which contain mesons, because `[s]` is one more word with this type.
* `mesonOperators_congr`: let `Q_g` be the operator of a uniform coupling `g` on the local operators. Then `Φ(Q_g(x))`
  depends only on `Φ(g)` and `Φ(x)`. This follows from the same statement for the vector field (`mesonEta_mesons`),
  because `Q_g` is its linear part in the presence of the field `s`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open OddExtension (base coeff)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {f : A} {H T : ℕ} {R S : Type} [Ring R] [Algebra ℂ R]
  [Ring S] [Algebra ℂ S]

/-! ## Words which are cut into mesons -/

section Cut

variable (odd q H f) in
/-- The words cut into mesons, with the factor `ħ^(e b)`, where `b` is the number of the words with letters with rows of
the type `f`. -/
def cutTraces (e : ℕ → ℕ) (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) :
    Jets (Fin k) H →ₗ[ℂ] Words odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
  ((TensorProduct.mk ℂ _ _).flip (MvPolynomial.X none ^ e (withStop (rowsOf q f i) π))) ∘ₗ
    traces odd H i (cut (rowsOf q f i) π)

theorem exists_cutWords (odd : ι → Bool) (q : Types ι A) (H : ℕ) (f : A) (e : ℕ → ℕ) :
    ∃ L : Words odd H →ₗ[ℂ] Words odd H ⊗[ℂ] MvPolynomial (Option A) ℂ, ∀ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)),
      q.Closed i π → ∀ Q : Jets (Fin k) H, L (traces odd H i π Q) = cutTraces odd q f H e k i π Q := by
  obtain ⟨L, hL⟩ := exists_operatorMap (odd := odd) (q := q) (cutTraces odd q f H e) (fun {k k'} i π ρ Q _ => by
    have h : rowsOf q f (i ∘ ρ.symm) = rowsOf q f i ∘ ρ.symm := rfl
    change traces odd H _ (cut (rowsOf q f (i ∘ ρ.symm)) (ρ.permCongr π)) _ ⊗ₜ[ℂ]
      (MvPolynomial.X none ^ e (withStop (rowsOf q f (i ∘ ρ.symm)) (ρ.permCongr π))) = _ • (_ ⊗ₜ[ℂ] _)
    rw [h, cut_permCongr, withStop_permCongr, traces_renumber, smul_tmul'])
  -- the product of zero words
  let C : Words odd H →ₗ[ℂ] Words odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
    (TensorProduct.mk ℂ _ _).flip (MvPolynomial.X none ^ e 0) ∘ₗ (LinearMap.id - withoutConstant H odd)
  refine ⟨L ∘ₗ withoutConstant H odd + C, fun k i π h Q => ?_⟩
  let x := traces odd H i π Q
  change L (withoutConstant H odd x) + (x - withoutConstant H odd x) ⊗ₜ[ℂ] (MvPolynomial.X none ^ e 0) = _
  cases k with
  | zero =>
    have h1 : cut (rowsOf q f i) π = π := Equiv.ext fun s => s.elim0
    have h2 : withStop (rowsOf q f i) π = 0 := by
      refine Nat.eq_zero_of_not_pos fun h2 => ?_
      obtain ⟨s⟩ := Fintype.card_pos_iff.mp (withStop_pos.mp h2)
      exact s.1.elim0
    rw [withoutConstant_empty, map_zero, zero_add, sub_zero]
    change x ⊗ₜ[ℂ] _ = traces odd H i (cut (rowsOf q f i) π) Q ⊗ₜ[ℂ]
      (MvPolynomial.X none ^ e (withStop (rowsOf q f i) π))
    rw [h1, h2]
  | succ k =>
    rw [withoutConstant_traces (Nat.succ_pos k), sub_self, zero_tmul, add_zero]
    induction Q using MvPolynomial.induction_on' with
    | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add]
    | monomial d z =>
      have h1 : MvPolynomial.monomial d z = z • tensorJets (separate d) := by
        rw [tensor_separate, ← map_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, map_smul]
      exact congrArg (z • ·) (hL ⟨⟨k + 1, Nat.succ_pos k, i, separate d⟩, π, h⟩)

variable (q f) in
/-- **The map on the local operators with coefficients** which cuts the words into mesons, with the factor `ħ^(e b)` for
`b` words with letters with rows of the type `f`, and with the homomorphism `w` for the polynomials. -/
def cutOperators (e : ℕ → ℕ) (w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ) :
    Words odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Words odd H ⊗[ℂ] Coeff A R :=
  TensorProduct.lift (LinearMap.flip ((LinearMap.lTensorHom (Words odd H)) ∘ₗ polyTimes ∘ₗ
    (Coeff.specialize w).toLinearMap) ∘ₗ (exists_cutWords odd q H f e).choose)

variable (q f) in
/-- **The map `Φ` on local operators.** It replaces every closed word with the type `f` by the product of its mesons,
`ħ²` by the square of the variable `ħ`, and `ν_f` by `ħ`. The other words do not change. If `b ≥ 1` of the words have
letters with rows of the type `f`, there is the factor `ħ^(b-1)`. Nothing is divided out. -/
abbrev toMesonOperators : Words odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Words odd H ⊗[ℂ] Coeff A R :=
  cutOperators q f (· - 1) (Coeff.folding f)

variable (e : ℕ → ℕ) (w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ)

theorem cutOperators_tmul (x : Words odd H) (c : Coeff A R) : cutOperators q f e w (x ⊗ₜ[ℂ] c) =
    (polyTimes (Coeff.specialize w c)).lTensor _ ((exists_cutWords odd q H f e).choose x) := rfl

theorem cutOperators_traces {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (Q : Jets (Fin k) H)
    (c : Coeff A R) : cutOperators q f e w (traces odd H i π Q ⊗ₜ[ℂ] c) =
      traces odd H i (cut (rowsOf q f i) π) Q ⊗ₜ[ℂ]
        (Coeff.loop (e (withStop (rowsOf q f i) π)) * Coeff.specialize w c) := by
  rw [cutOperators_tmul, (exists_cutWords odd q H f e).choose_spec k i π h Q]
  rfl

/-- Linear maps of the parameters commute with the map. -/
theorem cutOperators_mapBy (u : R →ₗ[ℂ] S) (y : Words odd H ⊗[ℂ] Coeff A R) :
    cutOperators q f e w ((Coeff.mapBy u).lTensor _ y) = (Coeff.mapBy u).lTensor _ (cutOperators q f e w y) := by
  have h (c : Coeff A R) : (Coeff.mapBy u).comp (polyTimes c) = polyTimes (Coeff.mapBy u c) := LinearMap.ext fun p => by
    rw [LinearMap.comp_apply, polyTimes_apply, polyTimes_apply]
    induction c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul g r => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Coeff.mapBy_tmul, Coeff.mapBy_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c =>
    rw [LinearMap.lTensor_tmul, cutOperators_tmul, cutOperators_tmul, Coeff.specialize_mapBy, ← h,
      LinearMap.lTensor_comp_apply]

/-- The product with a coefficient on the right. -/
theorem cutOperators_mulRight (c : Coeff A R) (y : Words odd H ⊗[ℂ] Coeff A R) :
    cutOperators q f e w ((LinearMap.mulRight ℂ c).lTensor _ y) =
      (LinearMap.mulRight ℂ (Coeff.specialize w c)).lTensor _ (cutOperators q f e w y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b =>
    rw [LinearMap.lTensor_tmul, cutOperators_tmul, cutOperators_tmul, LinearMap.mulRight_apply, map_mul,
      ← LinearMap.lTensor_comp_apply]
    refine congrArg (fun F : MvPolynomial (Option A) ℂ →ₗ[ℂ] Coeff A R => F.lTensor _ _) (LinearMap.ext fun p => ?_)
    exact (mul_assoc _ _ _).symm

end Cut

/-! ## Local operators with coefficients -/

section Operators

variable (q H R odd) in
/-- **The local operators with coefficients**: the combinations of products of closed words with coefficients. -/
abbrev operatorsWith : Submodule ℂ (Words odd H ⊗[ℂ] Coeff A R) :=
  LinearMap.range ((localOperators q H odd).subtype.rTensor (Coeff A R))

theorem traces_mem_operatorsWith {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (Q : Jets (Fin k) H)
    (c : Coeff A R) : traces odd H i π Q ⊗ₜ[ℂ] c ∈ operatorsWith odd q H R :=
  ⟨⟨_, traces_mem_localOperators h Q⟩ ⊗ₜ c, rfl⟩

theorem operator_mem_operatorsWith (O : TraceWord q H) (c : Coeff A R) :
    O.operator odd ⊗ₜ[ℂ] c ∈ operatorsWith odd q H R := traces_mem_operatorsWith O.closed _ c

/-- Linear maps of the coefficients. -/
theorem lTensor_mem_operatorsWith (u : Coeff A R →ₗ[ℂ] Coeff A S) {y : Words odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ operatorsWith odd q H R) : u.lTensor _ y ∈ operatorsWith odd q H S := by
  obtain ⟨y, rfl⟩ := hy
  exact ⟨u.lTensor _ y, by rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]⟩

section Ext

variable {M : Type} [AddCommGroup M] [Module ℂ M] {F F' : Words odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] M}
  {y : Words odd H ⊗[ℂ] Coeff A R} (hy : y ∈ operatorsWith odd q H R)
include hy

/-- **Linear maps on the local operators with coefficients** are equal if they are equal on the products of closed words
and on the product of zero words. -/
theorem eq_on_products (h1 : ∀ c : Coeff A R, F (1 ⊗ₜ[ℂ] c) = F' (1 ⊗ₜ[ℂ] c))
    (h : ∀ (O : TraceWord q H) (c : Coeff A R), F (O.operator odd ⊗ₜ[ℂ] c) = F' (O.operator odd ⊗ₜ[ℂ] c)) :
    F y = F' y := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x c =>
    obtain ⟨x, hx⟩ := x
    change F (x ⊗ₜ[ℂ] c) = F' (x ⊗ₜ[ℂ] c)
    induction hx using Submodule.span_induction with
    | zero => rw [zero_tmul, map_zero, map_zero]
    | add x y _ _ hx hy => rw [add_tmul, map_add, map_add, hx, hy]
    | smul z x _ hx => rw [← smul_tmul', map_smul, map_smul, hx]
    | mem x hx =>
      rcases hx with rfl | ⟨O, rfl⟩
      · exact h1 c
      · exact h O c

/-- The same for the words along permutations. -/
theorem eq_on_operatorsWith (h : ∀ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)), q.Closed i π →
    ∀ (Q : Jets (Fin k) H) (c : Coeff A R), F (traces odd H i π Q ⊗ₜ[ℂ] c) = F' (traces odd H i π Q ⊗ₜ[ℂ] c)) :
    F y = F' y := by
  refine eq_on_products hy (fun c => ?_) fun O c => h _ _ _ O.closed _ c
  rw [← traces_empty (Fin.elim0 : Fin 0 → ι) 1 (Fin.elim0 : Fin 0 → MvPolynomial (Fin H) ℂ)]
  exact h 0 _ _ (fun j => j.elim0) _ c

end Ext

/-- A linear map maps the local operators with coefficients to a subspace, if it maps the products of closed words to
it. -/
theorem mem_of_operatorsWith {M : Type} [AddCommGroup M] [Module ℂ M] {F : Words odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] M}
    {N : Submodule ℂ M} (h : ∀ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)), q.Closed i π → ∀ (Q : Jets (Fin k) H)
      (c : Coeff A R), F (traces odd H i π Q ⊗ₜ[ℂ] c) ∈ N) {y : Words odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ operatorsWith odd q H R) : F y ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).mp (eq_on_operatorsWith hy (F := N.mkQ ∘ₗ F) (F' := 0)
    fun k i π h' Q c => (Submodule.Quotient.mk_eq_zero N).mpr (h k i π h' Q c))

variable {w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ} {y : Words odd H ⊗[ℂ] Coeff A R}

/-- The values are again local operators with coefficients. -/
theorem cutOperators_mem (e : ℕ → ℕ) (hy : y ∈ operatorsWith odd q H R) :
    cutOperators q f e w y ∈ operatorsWith odd q H R :=
  mem_of_operatorsWith (fun k i π h Q c => by
    rw [cutOperators_traces e w h]
    exact traces_mem_operatorsWith (closed_same h same_cut) Q _) hy

/-- Words which are already cut into mesons do not change, and the powers of `ħ` are multiplied. -/
theorem cutOperators_twice {e e' e'' : ℕ → ℕ} (he : ∀ b b', (0 < b ↔ 0 < b') → e b' + e' b = e'' b)
    (hy : y ∈ operatorsWith odd q H R) :
    cutOperators q f e (AlgHom.id ℂ _) (cutOperators q f e' w y) = cutOperators q f e'' w y := by
  refine eq_on_operatorsWith hy (F := cutOperators q f e (AlgHom.id ℂ _) ∘ₗ cutOperators q f e' w)
    fun k i π h Q c => ?_
  rw [LinearMap.comp_apply, cutOperators_traces e' w h, cutOperators_traces e _ (closed_same h same_cut),
    cutOperators_traces e'' w h, oneStop_cut.cut_eq, Coeff.specialize, Algebra.TensorProduct.map_id, AlgHom.id_apply,
    ← mul_assoc, Coeff.loop_mul, he _ _ (withStop_pos.trans withStop_pos.symm)]

/-- One more factor `ħ`. -/
theorem cutOperators_succ (e : ℕ → ℕ) (hy : y ∈ operatorsWith odd q H R) :
    cutOperators q f (fun b => 1 + e b) w y =
      (LinearMap.mulLeft ℂ (Coeff.loop 1)).lTensor _ (cutOperators q f e w y) := by
  refine eq_on_operatorsWith hy (F' := (LinearMap.mulLeft ℂ (Coeff.loop 1)).lTensor _ ∘ₗ cutOperators q f e w)
    fun k i π h Q c => ?_
  rw [LinearMap.comp_apply, cutOperators_traces _ w h, cutOperators_traces _ w h, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, ← mul_assoc, Coeff.loop_mul]

/-- The multiplication with the variable `ħ` is injective. -/
theorem loop_injective {V : Type} [AddCommGroup V] [Module ℂ V] {y : V ⊗[ℂ] Coeff A R}
    (h : (LinearMap.mulLeft ℂ (Coeff.loop 1)).lTensor V y = 0) : y = 0 := by
  have h1 : Function.Injective (LinearMap.mulLeft ℂ (MvPolynomial.X none ^ 1 : MvPolynomial (Option A) ℂ)) :=
    fun a b hab => mul_left_cancel₀ (pow_ne_zero 1 (MvPolynomial.X_ne_zero _)) hab
  have h2 : (LinearMap.mulLeft ℂ (Coeff.loop 1) : Coeff A R →ₗ[ℂ] Coeff A R) =
      (LinearMap.mulLeft ℂ (MvPolynomial.X none ^ 1 : MvPolynomial (Option A) ℂ)).rTensor R :=
    TensorProduct.ext' fun p r => by
      rw [LinearMap.mulLeft_apply, Coeff.loop, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
        LinearMap.mulLeft_apply]
  rw [h2] at h
  exact (map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := V) _
    (Module.Flat.rTensor_preserves_injective_linearMap (M := R) _ h1))).mp h

/-- The map with the factor `ħ^b` in place of `ħ^(b-1)` has the same zeros. -/
theorem cutOperators_eq_zero (hy : y ∈ operatorsWith odd q H R) :
    cutOperators q f id w y = 0 ↔ cutOperators q f (· - 1) w y = 0 := by
  constructor
  · intro h
    refine loop_injective ?_
    rw [← cutOperators_succ _ hy, ← cutOperators_twice (e := fun b => 1 - b) (e' := id) (fun b b' h => by
      simp only [id]
      omega) hy, h, map_zero]
  · intro h
    rw [← cutOperators_twice (e := fun b => min b 1) (e' := (· - 1)) (fun b b' h => by
      simp only [id]
      omega) hy, h, map_zero]

end Operators

/-! ## The interaction with a field without pairing -/

section Added

variable (G : PairingData ι H T) (a : A)

/-- **The interaction `∫ x [s]`** of a local operator `x` of a theory with the word `[s]`, where `s` is the field
without pairing which is added to the theory. -/
def smearAdded : Words G.odd H →ₗ[ℂ] Classes (addField G).odd H :=
  wordClass _ H ∘ₗ LinearMap.mulRight ℂ (word _ [((none, 0) : Jet (Option ι) H)]) ∘ₗ (liftWords G).toLinearMap

theorem smearAdded_traces {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    smearAdded G (traces G.odd H i π Q) = traceClass (addField G).odd H (Fin.append (some ∘ i) fun _ : Fin 1 => none)
      (sideBySide π 1) (jetClass (k + 1) H (besideJets H Q 1)) := by
  change wordClass _ H (liftWords G (traces G.odd H i π Q) * word _ [((none, 0) : Jet (Option ι) H)]) = _
  have h1 : Fin.append (some ∘ i) (fun _ : Fin 1 => none) ∘ Fin.castAdd 1 = some ∘ i :=
    funext fun j => Fin.append_left (some ∘ i) _ j
  have h2 : Fin.append (some ∘ i) (fun _ : Fin 1 => none) ∘ Fin.natAdd k = fun _ => none :=
    funext fun j => Fin.append_right (some ∘ i) _ j
  rw [traceClass_apply, liftWords_traces, ← traces_letter]
  refine congrArg (wordClass _ H) (Eq.symm ?_)
  refine (traces_sideBySide (Fin.append (some ∘ i) fun _ : Fin 1 => none) π 1 Q 1).trans ?_
  rw [h1, h2]

variable {G} {y : Words G.odd H ⊗[ℂ] Coeff A R} (hy : y ∈ operatorsWith G.odd q H R)
include hy

/-- **The map `Φ` for an interaction `∫ x [s]`.** If the rows of `s` have a type `a ≠ f`, it is `∫ Φ(x) [s]`. If
`a = f`, the word `[s]` is one more word with this type. -/
theorem toMesons_smear : toMesons (addType q a) f ((smearAdded G).rTensor _ y) = (smearAdded G).rTensor _
    (cutOperators q f (fun b => b + (if a = f then 1 else 0) - 1) (Coeff.folding f) y) := by
  refine eq_on_operatorsWith hy (F := toMesons (addType q a) f ∘ₗ (smearAdded G).rTensor _)
    (F' := (smearAdded G).rTensor _ ∘ₗ cutOperators q f (fun b => b + (if a = f then 1 else 0) - 1) (Coeff.folding f))
      fun k i π h Q c => ?_
  let S := rowsOf (addType q a) f (Fin.append (some ∘ i) fun _ : Fin 1 => none)
  have h1 : S ∘ Fin.castAdd 1 = rowsOf q f i :=
    funext fun j => congrArg (fun j => (addType q a).src j = f) (Fin.append_left (some ∘ i) (fun _ : Fin 1 => none) j)
  have h2 : S (Fin.natAdd k 0) = (a = f) :=
    congrArg (fun j => (addType q a).src j = f) (Fin.append_right (some ∘ i) (fun _ : Fin 1 => none) 0)
  have h3 : (addType q a).Closed (Fin.append (some ∘ i) fun _ : Fin 1 => none) (sideBySide π 1) :=
    closed_append h fun _ => rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cutOperators_traces _ _ h, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, smearAdded_traces, smearAdded_traces, toMesons_traceClass (Nat.succ_pos k) h3]
  change traceClass _ H _ (cut S _) _ ⊗ₜ[ℂ] (Coeff.loop (withStop S _ - 1) * _) = _
  rw [cut_letter, withStop_letter, h1, h2]

include a in
/-- **The interaction `∫ x [s]` determines the local operator `x`.** Nothing is divided out. -/
theorem smearAdded_injective (h : (smearAdded G).rTensor _ y = 0) : y = 0 := by
  obtain ⟨L, hL⟩ := exists_read (q := addType q a) (odd := (addField G).odd) (H := H) (s := none) rfl rfl
  obtain ⟨ψ, hψ⟩ := exists_dropWords (H := H) G
  have h1 : (ψ.toLinearMap ∘ₗ L).rTensor _ ((smearAdded G).rTensor _ y) = y := by
    refine eq_on_operatorsWith hy (F := (ψ.toLinearMap ∘ₗ L).rTensor _ ∘ₗ (smearAdded G).rTensor _)
      (F' := LinearMap.id) fun k i π h Q c => congrArg (· ⊗ₜ[ℂ] c) ?_
    have h2 : liftWords G (traces G.odd H i π Q) ∈ operatorsIn (addType q a) H (addField G).odd (· ≠ none) := by
      rw [liftWords_traces]
      induction Q using MvPolynomial.induction_on' with
      | add Q Q' hQ hQ' => rw [map_add]; exact add_mem hQ hQ'
      | monomial d z =>
        have h3 : MvPolynomial.monomial d z = z • tensorJets (separate d) := by
          rw [tensor_separate, ← map_smul, smul_eq_mul, mul_one]
        rw [h3, map_smul]
        exact Submodule.smul_mem _ z (Submodule.subset_span ⟨k, some ∘ i, π, separate d, h,
          fun _ => Option.some_ne_none _, rfl⟩)
    exact (congrArg ψ (hL _ h2)).trans (hψ _)
  rw [← h1, h, map_zero]

/-- The interaction `∫ x [s]`, written in mesons, determines `Φ(x)`. -/
theorem toMesonOperators_eq_zero (h : toMesons (addType q f) f ((smearAdded G).rTensor _ y) = 0) :
    toMesonOperators q f y = 0 := by
  rw [toMesons_smear f hy] at h
  refine (cutOperators_eq_zero hy).mp (Eq.trans ?_ (smearAdded_injective f (cutOperators_mem _ hy) h))
  refine congrArg (fun e => cutOperators q f e (Coeff.folding f) y) (funext fun b => ?_)
  rw [ite_eq_left rfl]
  exact (Nat.add_sub_cancel b 1).symm

end Added

/-! ## The linear part of the vector field -/

section Linear

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- The map `Φ` in the theory with one more field. -/
theorem toMesons_lift (a : A) {d : ℕ} (g : Space q G P d) :
    toMesons (addType q a) f ((liftInteraction G).rTensor _ g.val) =
      (liftInteraction G).rTensor _ (toMesons q f g.val) := by
  obtain ⟨F, -, hg⟩ := g.exists_family
  rw [← hg, TraceFamily.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (X : TraceWord q H) : liftInteraction G (X.class' G.odd) = (liftWord a X).class' (addField G).odd :=
    liftInteraction_traces G _ _ _
  rw [TraceWord.toMesons_class, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h, h, TraceWord.toMesons_class]
  rfl

/-- **The coupling `g + θ ∫ O [s] c`** in the theory with one more field, and the coefficient of `θ` in its vector
field, for a product `O` of closed words and a coefficient `c` with the right parity. -/
theorem exists_added (a : A) (g : Space q G P (H + T)) (O : TraceWord q H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) :
    ∃ g' : Space (addType q a) (addField G) P.extend (H + T),
      g'.val = (Coeff.mapBy (base P.parity).toLinearMap).lTensor _ ((liftInteraction G).rTensor _ g.val) +
        (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _
          ((smearAdded G).rTensor _ (O.operator G.odd ⊗ₜ[ℂ] c)) ∧
      (Coeff.mapBy (coeff P.parity)).lTensor _
        (eta hd (addField_compatible hG) (addField_opposite hq a) g').val = (-1 : ℂ) ^ (H + T + 1) •
          (smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c).lTensor _
            (localDifferential hd hG hq g (O.operator G.odd))) := by
  obtain ⟨F, hF, hg⟩ := g.exists_family
  have hF' : (F.lift a).Good (addField G).odd P (fun _ => False) (H + T) := hF
  let g₀ : Space (addType q a) (addField G) P (H + T) := ⟨_, mem_couplings_iff.mpr ⟨_, hF', rfl⟩⟩
  have hg₀ : g₀.val = (liftInteraction G).rTensor _ g.val := by
    rw [← hg, TraceFamily.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[ℂ] _) (liftInteraction_traces G _ _ _).symm
  let X : TraceWord (addType q a) H := withLetter none rfl (liftWord a O).closed O.jet
  have hX : X.class' (addField G).odd = smearAdded G (O.operator G.odd) :=
    congrArg (wordClass _ H) ((withLetter_operator none rfl (addField G).odd (liftWord a O).closed O.jet).trans
      (congrArg (· * _) (liftWord_operator G a O)))
  have h3 : (-1 : ℂ) ^ (X.degree (addField G).odd + t) = (-1) ^ (H + T + 1) :=
    (congrArg (fun k => (-1 : ℂ) ^ (k + t)) (withLetter_degree (odd := (addField G).odd) none rfl rfl
      (liftWord a O).closed O.jet)).trans h1
  let g' : Space (addType q a) (addField G) P.extend (H + T) :=
    ⟨_, mem_couplings_iff.mpr ⟨_, hF'.shift (f' := .single X t c) (fun _ => h3) (fun _ => h2), rfl⟩⟩
  have h4 : g'.val = (Coeff.mapBy (base P.parity).toLinearMap).lTensor _ g₀.val + (-1 : ℂ) ^ (H + T + 1) •
      (Coeff.mapBy (timesTheta P)).lTensor _ (smearAdded G (O.operator G.odd) ⊗ₜ[ℂ] c) := by
    refine ((F.lift a).sum_shift P (H + T + 1) (.single X t c) (addField G).odd).trans ?_
    rw [TraceFamily.sum_single, hX]
  refine ⟨g', by rw [h4, hg₀]; rfl, ?_⟩
  refine (coeff_eta_lift hd hG hq a hF hg rfl O.closed O.jet h1 h2 h4).trans (congrArg (_ • ·) ?_)
  rw [smearAdded, LinearMap.rTensor_comp, LinearMap.rTensor_comp, lTensor_rTensor, lTensor_rTensor, lTensor_rTensor]
  rfl

/-- **The linear part of the vector field in mesons** depends only on the coupling and the operator in mesons. -/
theorem toMesons_linear_congr (a : A) {g g' : Space q G P (H + T)} (hg : g.mesons f = g'.mesons f)
    {O O' : TraceWord q H} {t : ℕ} {c c' : Coeff A R} (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1))
    (h1' : (-1 : ℂ) ^ (O'.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    (h2' : Coeff.parity A P c' = (-1 : ℂ) ^ t • c')
    (h : toMesons (addType q a) f ((smearAdded G).rTensor _ (O.operator G.odd ⊗ₜ[ℂ] c)) =
      toMesons (addType q a) f ((smearAdded G).rTensor _ (O'.operator G.odd ⊗ₜ[ℂ] c'))) :
    toMesons (addType q a) f ((smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c).lTensor _
        (localDifferential hd hG hq g (O.operator G.odd)))) =
      toMesons (addType q a) f ((smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c').lTensor _
        (localDifferential hd hG hq g' (O'.operator G.odd)))) := by
  obtain ⟨z, hz, hz'⟩ := exists_added hd hG hq a g O h1 h2
  obtain ⟨y, hy, hy'⟩ := exists_added hd hG hq a g' O' h1' h2'
  have h3 : z.mesons f = y.mesons f := Subtype.ext (by
    change toMesons (addType q a) f z.val = toMesons (addType q a) f y.val
    rw [hz, hy, map_add, map_add, map_smul, map_smul, toMesons_mapBy, toMesons_mapBy, toMesons_mapBy, toMesons_mapBy,
      h, toMesons_lift, toMesons_lift, show toMesons q f g.val = toMesons q f g'.val from congrArg Subtype.val hg])
  -- the vector field in mesons is the same
  have h4 : toMesons (addType q a) f (eta hd (addField_compatible hG) (addField_opposite hq a) z).val =
      toMesons (addType q a) f (eta hd (addField_compatible hG) (addField_opposite hq a) y).val := by
    have h5 := congrArg (mesonEta hd (addField_compatible hG) (addField_opposite hq a)) h3
    rw [mesonEta_mesons, mesonEta_mesons] at h5
    exact congrArg Subtype.val h5
  have h5 := congrArg ((Coeff.mapBy (coeff P.parity)).lTensor _) h4
  rw [← toMesons_mapBy, ← toMesons_mapBy, hz', hy', map_smul, map_smul] at h5
  exact smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h5

/-- **A factor which corrects the parity.** There is a linear map `u` of the parameters to the parameters with a new odd
parameter `θ`, the inclusion or the inclusion times `θ`, for which `n` and the parity of the values add up to `d`. -/
theorem exists_factor (P : Parameters R) (n d : ℕ) : ∃ (t : ℕ) (u : R →ₗ[ℂ] OddExtension.Ext P.parity),
    (-1 : ℂ) ^ (n + t) = (-1) ^ d ∧
      (∀ c : Coeff A R, Coeff.parity A P c = c →
        Coeff.parity A P.extend (Coeff.mapBy u c) = (-1 : ℂ) ^ t • Coeff.mapBy u c) ∧
      (∀ b c : Coeff A R, Coeff.mapBy u (b * c) = Coeff.base A P b * Coeff.mapBy u c) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {y : V ⊗[ℂ] Coeff A R}, (Coeff.mapBy u).lTensor V y = 0 → y = 0 := by
  rcases Nat.even_or_odd (n + d) with h | h
  · refine ⟨0, (base P.parity).toLinearMap, Strings.sign_congr (by simpa using h), fun c hc => ?_, fun b c => ?_,
      fun {V _ _ y} hy => ?_⟩
    · rw [Coeff.mapBy_base, Coeff.parity_base, hc, pow_zero, one_smul]
    · rw [Coeff.mapBy_base, Coeff.mapBy_base, map_mul]
    · rw [← body_lTensor_base P y, hy, map_zero]
  · refine ⟨1, timesTheta P, Strings.sign_congr (by simpa [add_assoc, add_comm, add_left_comm] using h.add_one),
      fun c hc => ?_, fun b c => ?_, fun hy => timesTheta_injective P hy⟩
    · rw [Coeff.mapBy_timesTheta, map_mul, Coeff.parity_base, Coeff.parity_theta, hc, pow_one, mul_smul_comm]
    · rw [Coeff.mapBy_timesTheta, Coeff.mapBy_timesTheta, map_mul, mul_assoc]

/-- **The operator `Q_g`, written in mesons, depends only on `Φ(g)` and on the local operator in mesons.** Let `g` and
`g'` be uniform couplings with `Φ(g) = Φ(g')`, and let `O` and `O'` be products of closed words of the same parity with
`Φ(O c) = Φ(O' c')` for even coefficients `c` and `c'`. Then `Φ(Q_g(O) c) = Φ(Q_g'(O') c')`. -/
theorem mesonOperators_congr {g g' : Space q G P (H + T)} (hg : g.mesons f = g'.mesons f) {O O' : TraceWord q H}
    (hO : O.degree G.odd = O'.degree G.odd) {c c' : Coeff A R} (hc : Coeff.parity A P c = c)
    (hc' : Coeff.parity A P c' = c')
    (h : toMesonOperators q f (O.operator G.odd ⊗ₜ[ℂ] c) = toMesonOperators q f (O'.operator G.odd ⊗ₜ[ℂ] c')) :
    toMesonOperators q f ((LinearMap.mulRight ℂ c).lTensor _ (localDifferential hd hG hq g (O.operator G.odd))) =
      toMesonOperators q f ((LinearMap.mulRight ℂ c').lTensor _
        (localDifferential hd hG hq g' (O'.operator G.odd))) := by
  obtain ⟨t, u, h1, h2, h3, h4⟩ := exists_factor (A := A) P (O.degree G.odd) (H + T + 1)
  -- the couplings over the parameters with the new odd parameter
  let β := base P.parity
  have hβ (g : Space q G P (H + T)) : (g.shift 0).val = (Coeff.mapAlg A β).toLinearMap.lTensor _ g.val := by
    change _ + _ • (Coeff.mapBy (timesTheta P)).lTensor _ 0 = _
    rw [map_zero, smul_zero, add_zero]
    rfl
  have hp (r : R) : P.extend.parity (β r) = β (P.parity r) := OddExtension.parity_base P.parity r
  have hi (r : R) (hr : r ∈ P.ideal) : β r ∈ P.extend.ideal := by
    change OddExtension.body P.parity (β r) ∈ P.ideal
    rwa [OddExtension.body_base]
  have hm (g : Space q G P (H + T)) (O : TraceWord q H) :
      localDifferential hd hG hq g (O.operator G.odd) ∈ operatorsWith G.odd q H R :=
    localDifferential_mem_localOperators hd hG hq (Submodule.subset_span (.inr ⟨O, rfl⟩))
  have h5 (g : Space q G P (H + T)) (O : TraceWord q H) (c : Coeff A R) :
      (LinearMap.mulRight ℂ (Coeff.mapBy u c)).lTensor _ (localDifferential hd hG hq (g.shift 0) (O.operator G.odd)) =
        (Coeff.mapBy u).lTensor _ ((LinearMap.mulRight ℂ c).lTensor _
          (localDifferential hd hG hq g (O.operator G.odd))) := by
    rw [localDifferential_change β hp hi hd hG hq (hβ g) (Submodule.subset_span (.inr ⟨O, rfl⟩)),
      ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact congrArg (fun F : Coeff A R →ₗ[ℂ] _ => F.lTensor _ _) (LinearMap.ext fun b => (h3 b c).symm)
  -- the interactions `∫ O [s] c` in mesons
  have h6 (O : TraceWord q H) (c : Coeff A R) :
      toMesons (addType q f) f ((smearAdded G).rTensor _ (O.operator G.odd ⊗ₜ[ℂ] Coeff.mapBy u c)) =
        (smearAdded G).rTensor _ ((Coeff.mapBy u).lTensor _ (cutOperators q f (fun b => min b 1) (AlgHom.id ℂ _)
          (toMesonOperators q f (O.operator G.odd ⊗ₜ[ℂ] c)))) := by
    rw [toMesons_smear f (operator_mem_operatorsWith O _), cutOperators_twice (e'' := fun b => b) (fun b b' h => by
      omega) (operator_mem_operatorsWith O c), ← cutOperators_mapBy, ite_eq_left rfl]
    rfl
  have h7 := toMesons_linear_congr hd hG hq f (g := g.shift 0) (g' := g'.shift 0)
    (by rw [Space.mesons_shift, Space.mesons_shift, hg]) h1 (hO ▸ h1) (h2 c hc) (h2 c' hc') (by rw [h6, h6, h])
  rw [h5, h5] at h7
  refine sub_eq_zero.mp (h4 ?_)
  rw [map_sub, ← cutOperators_mapBy, ← cutOperators_mapBy, ← map_sub]
  refine toMesonOperators_eq_zero (sub_mem ?_ ?_) (by rw [map_sub, map_sub, h7, sub_self])
  · exact lTensor_mem_operatorsWith _ (lTensor_mem_operatorsWith _ (hm g O))
  · exact lTensor_mem_operatorsWith _ (lTensor_mem_operatorsWith _ (hm g' O'))

end Linear

end HTProof.Uniform
end
