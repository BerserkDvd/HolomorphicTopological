module

public import HTProof.Uniform.DifferentialSquare

/-!
# One more field without pairing

Layer D, statement M4 (c) of `SPEC.md`, section 8. To every free theory `G` one can add an even field without pairing
(`addField`). The words of `G` are words of the new theory (`liftWords`), and different words stay different
(`exists_dropWords`). On these words the vector field and the operator `Q` on local operators are the same as before
(`eta_lift`, `localDifferential_lift`), because the terms of all graphs are the same.

So the theorems about a field without pairing are available for every theory.

* `coeff_eta_lift`: the operator `Q` is the linear part of the vector field in the presence of an additional even
  field `s` without pairing. In the direction `∫ O [s] c` the linear part is `∫ Q(O) [s] c`, up to a sign. By
  `variation_lift` this is true for the theories of the matrix entries of all sizes.
* `localDifferential_square`: at a zero of the vector field the operator `Q` squares to zero on all local operators.
* `specialize_square`: let `w` be a homomorphism of the polynomials in `ħ²` and the `ν_a` with `w² = w`. If only the
  image of the vector field under `w` is zero, the image of the square of `Q` is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## The theory with one more field -/

section Theory

/-- The types of the indices with one more field. The rows and columns of the matrix of this field have the type `a`. -/
def addType (q : Types ι A) (a : A) : Types (Option ι) A := ⟨fun i => i.elim a q.src, fun i => i.elim a q.tgt⟩

/-- **The free theory with one more field**, which is even and has no pairing. -/
def addField (G : PairingData ι H T) : PairingData (Option ι) H T where
  odd i := i.elim false G.odd
  pair i j := i.elim 0 fun i => j.elim 0 fun j => G.pair i j
  parity i j h := by
    cases i with
    | none => exact absurd rfl h
    | some i =>
      cases j with
      | none => exact absurd rfl h
      | some j => exact G.parity i j h

variable {G : PairingData ι H T}

/-- The pairing is graded symmetric. -/
theorem addField_compatible (hG : G.fields.Compatible) : (addField G).fields.Compatible := fun i j => by
  cases i with
  | none => cases j <;> exact (mul_zero _).symm
  | some i =>
    cases j with
    | none => exact (mul_zero _).symm
    | some j => exact hG i j

/-- Only fields with opposite types are paired. -/
theorem addField_opposite (hq : Opposite q G) (a : A) : Opposite (addType q a) (addField G) := fun i j h => by
  cases i with
  | none => exact absurd rfl h
  | some i =>
    cases j with
    | none => exact absurd rfl h
    | some j => exact hq i j h

end Theory

/-! ## The same words in the theory with one more field -/

section Lift

variable (H) in
/-- The letters of the theory as letters of the theory with one more field. -/
def liftLetter (j : Jet ι H) : Jet (Option ι) H := (some j.1, j.2)

variable (G : PairingData ι H T)

/-- **The words of the theory** as words of the theory with one more field. -/
def liftWords : Words G.odd H →ₐ[ℂ] Words (addField G).odd H := mapWords (liftLetter H) fun _ => rfl

/-- The image of a single word. -/
theorem liftWords_word (w : List (Jet ι H)) :
    liftWords G (word _ w) = word (letterOdd (addField G).odd H) (w.map (liftLetter H)) := mapWords_word _ _ _

/-- The words along a permutation. -/
theorem liftWords_traces {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    liftWords G (traces G.odd H i π Q) = traces (addField G).odd H (some ∘ i) π Q := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add]
  | monomial p c =>
    rw [traces_monomial, traces_monomial, map_smul]
    exact congrArg (c • ·) (mapWords_cycleProduct _ _ _ _)

variable (a : A)

/-- A product of closed words in the theory with one more field. -/
def liftWord (O : TraceWord q H) : TraceWord (addType q a) H :=
  ⟨⟨O.len, O.pos, some ∘ O.label, O.jet⟩, O.next, O.closed⟩

/-- The local operator of a product of closed words. -/
theorem liftWord_operator (O : TraceWord q H) :
    (liftWord a O).operator (addField G).odd = liftWords G (O.operator G.odd) :=
  (liftWords_traces G O.label O.next (tensorJets O.jet)).symm

variable (ε : ℂ)

/-- The terms of the sum over the graphs are the same. -/
theorem liftWord_operatorTerm {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    operatorTerm (addField G) ε (fun v => liftWord a (x v)) t c p =
      (liftWords G).toLinearMap.rTensor _ (operatorTerm G ε x t c p) :=
  congrArg (· ⊗ₜ[ℂ] _) (liftWords_traces G _ _ _).symm

/-- Different letters stay different. -/
theorem liftLetter_injective : Function.Injective (liftLetter H : Jet ι H → Jet (Option ι) H) := fun _ _ h =>
  Prod.ext (Option.some_injective _ (congrArg (fun x : Jet (Option ι) H => x.1) h))
    (congrArg (fun x : Jet (Option ι) H => x.2) h)

/-- **Different words stay different.** There is a map to the other side, which is zero on the words with the new
letter. -/
theorem exists_dropWords : ∃ ψ : Words (addField G).odd H →ₐ[ℂ] Words G.odd H, ∀ x, ψ (liftWords G x) = x := by
  let u : Jet ι H → Jet (Option ι) H := liftLetter H
  let v (w : List (Jet (Option ι) H)) : Words G.odd H :=
    if h : ∃ w', List.map u w' = w then word _ h.choose else 0
  have h1 (w : List (Jet ι H)) : v (w.map u) = word _ w := by
    have h : ∃ w', List.map u w' = w.map u := ⟨w, rfl⟩
    exact (dite_eq_left h).trans (congrArg _ (List.map_injective_iff.mpr liftLetter_injective h.choose_spec))
  have h2 {w : List (Jet (Option ι) H)} (h : ¬∃ w', List.map u w' = w) : v w = 0 := dite_eq_right h
  have h3 (w : List (Jet ι H)) : deg (letterOdd (addField G).odd H) (w.map u) = deg (letterOdd G.odd H) w :=
    deg_map u (fun _ => rfl) w
  refine ⟨Strings.lift _ v (fun w w' => ?_) (isCyclic_iff.mpr fun i w => ?_), fun x => ?_⟩
  · by_cases hw : ∃ w₀, List.map u w₀ = w
    · by_cases hw' : ∃ w₀, List.map u w₀ = w'
      · obtain ⟨w, rfl⟩ := hw
        obtain ⟨w', rfl⟩ := hw'
        rw [h1, h1, h3, h3, word_comm]
      · rw [h2 hw', mul_zero, zero_mul, smul_zero]
    · rw [h2 hw, mul_zero, zero_mul, smul_zero]
  · by_cases hw : ∃ w₀, List.map u w₀ = i :: w
    · obtain ⟨w₀, hw⟩ := hw
      cases w₀ with
      | nil => exact absurd hw (by simp)
      | cons j w₀ =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        have h4 : w₀.map u ++ [u j] = (w₀ ++ [j]).map u := by simp
        rw [h4, ← List.map_cons, h1, h1, h3]
        exact isCyclic_iff.mp (word_cyclic _) j w₀
    · have hw' : ¬∃ w₀, List.map u w₀ = w ++ [i] := by
        rintro ⟨w₀, h4⟩
        obtain ⟨w₁, w₂, rfl, h5, h6⟩ := List.map_eq_append_iff.mp h4
        obtain ⟨j, rfl, h7⟩ := List.map_eq_singleton_iff.mp h6
        exact hw ⟨j :: w₁, by rw [List.map_cons, h5, h7]⟩
      rw [h2 hw, h2 hw', smul_zero]
  · induction x using str_induction with
    | scalar z => rw [AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | cons w x ih => rw [map_mul, map_mul, ih, liftWords_word, lift_word, h1]

/-- The words of the theory with one more field have the same total derivatives. -/
theorem liftWords_derivative (b : Fin H) (x : Words G.odd H) :
    liftWords G (derivative G.odd b x) = derivative (addField G).odd b (liftWords G x) := by
  induction x using str_induction with
  | scalar z => rw [derivative_scalar, AlgHom.commutes, derivative_scalar, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons w x ih =>
    have h1 : liftWords G (derivedWord G.odd b w) = derivedWord (addField G).odd b (w.map (liftLetter H)) := by
      have h2 {M : Type} [AddCommGroup M] (F : List (Jet (Option ι) H) → Jet (Option ι) H → List (Jet (Option ι) H) → M)
          (w : List (Jet ι H)) : cuts F (w.map (liftLetter H)) =
            cuts (fun x j y => F (x.map (liftLetter H)) (liftLetter H j) (y.map (liftLetter H))) w := by
        induction w generalizing F with
        | nil => rfl
        | cons j w ih => rw [List.map_cons, cuts_cons, cuts_cons, ih]; rfl
      rw [derivedWord, derivedWord, h2]
      refine (cuts_map (liftWords G).toLinearMap _ w).trans (cuts_congr fun x j y _ => ?_)
      rw [AlgHom.toLinearMap_apply, liftWords_word, List.map_append, List.map_cons]
      rfl
    rw [derivative_mul, map_add, map_mul, map_mul, ih, map_mul, derivative_mul, derivative_word, h1, liftWords_word,
      derivative_word]

/-- The interactions of the theory as interactions of the theory with one more field. -/
def liftInteraction : Classes G.odd H →ₗ[ℂ] Classes (addField G).odd H :=
  liftClasses (wordClass _ H ∘ₗ (liftWords G).toLinearMap) fun b x => by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, liftWords_derivative, wordClass_derivative]

/-- The interaction with the words along a permutation. -/
theorem liftInteraction_traces {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (K : JetClass k H) :
    liftInteraction G (traceClass G.odd H i π K) = traceClass (addField G).odd H (some ∘ i) π K := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  rw [traceClass_apply, traceClass_apply, liftInteraction, liftClasses_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, liftWords_traces]

/-- The terms of the brackets are the same. -/
theorem liftWord_bracketTerm {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    bracketTerm (addField G) ε (fun v => liftWord a (x v)) t c p =
      (liftInteraction G).rTensor _ (bracketTerm G ε x t c p) :=
  congrArg (· ⊗ₜ[ℂ] _) (liftInteraction_traces G _ _ _).symm

/-- The same family of words in the theory with one more field. -/
def TraceFamily.lift {S : Type} (f : TraceFamily q H S) : TraceFamily (addType q a) H S :=
  ⟨f.Index, f.finite, fun i => liftWord a (f.word i), f.parity, f.coeff⟩

/-- The sum over the graphs of the vector field is the same. -/
theorem TraceFamily.lift_eta (f : TraceFamily q H (Coeff A R)) (N : ℕ) :
    (f.lift a).eta (addField G) ε N = (liftInteraction G).rTensor _ (f.eta G ε N) := by
  rw [TraceFamily.eta, TraceFamily.eta, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [bracket, bracket, map_sum]
  exact Finset.sum_congr rfl fun p _ => liftWord_bracketTerm G a ε (f.word ∘ e) _ _ p

/-- The sum over the graphs with a local operator is the same. -/
theorem TraceFamily.lift_localOperator (f : TraceFamily q H (Coeff A R)) (N : ℕ) (O : TraceWord q H) :
    (f.lift a).localOperator (addField G) ε N (liftWord a O) =
      (liftWords G).toLinearMap.rTensor _ (f.localOperator G ε N O) := by
  rw [TraceFamily.localOperator, TraceFamily.localOperator, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  have h : finalWord ((f.lift a).word ∘ e) (liftWord a O) = fun v => liftWord a (finalWord (f.word ∘ e) O v) :=
    (final_comp (liftWord a) (f.word ∘ e) O).symm
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun p _ => liftWord_operatorTerm G a ε (finalWord (f.word ∘ e) O) _ _ p

end Lift

/-! ## The operator of a coupling -/

section Operator

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  (a : A) {g : Space q G P (H + T)} {g' : Space (addType q a) (addField G) P (H + T)}
  {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  (hg' : (f.lift a).sum (addField G).odd = g'.val)
include hf hg hg'

/-- The vector field in the theory with one more field. -/
theorem eta_lift : (eta hd (addField_compatible hG) (addField_opposite hq a) g').val =
    (liftInteraction G).rTensor _ (eta hd hG hq g).val := by
  rw [eta_eq hd hG hq g hf hg P.nil, ← TraceFamily.lift_eta G a]
  exact eta_eq hd _ _ g' (f := f.lift a) hf hg' P.nil

/-- **The operator `Q` in the theory with one more field** is the same on the words without the new letter. -/
theorem localDifferential_lift {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    localDifferential hd (addField_compatible hG) (addField_opposite hq a) g' (liftWords G x) =
      (liftWords G).toLinearMap.rTensor _ (localDifferential hd hG hq g x) := by
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul z x _ hx => simp only [map_smul, hx]
  | mem x h =>
    rcases h with rfl | ⟨O, rfl⟩
    · rw [map_one, localDifferential_one, localDifferential_one, map_zero]
    · change localDifferential _ _ _ _ (liftWords G (O.operator G.odd)) = _
      rw [← liftWord_operator G a, localDifferential_operator hd hG hq g hf hg P.nil,
        ← TraceFamily.lift_localOperator G a]
      exact localDifferential_operator hd _ _ g' (f := f.lift a) hf hg' P.nil (liftWord a O)

/-- The same for local operators with coefficients. -/
theorem withCoefficients_lift {y : Words G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ LinearMap.range ((localOperators q H G.odd).subtype.rTensor (Coeff A R))) :
    withCoefficients (localDifferential hd (addField_compatible hG) (addField_opposite hq a) g')
        ((liftWords G).toLinearMap.rTensor (Coeff A R) y) =
      (liftWords G).toLinearMap.rTensor _ (withCoefficients (localDifferential hd hG hq g) y) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul v c =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, withCoefficients_tmul, withCoefficients_tmul,
      AlgHom.toLinearMap_apply, Submodule.subtype_apply, localDifferential_lift hd hG hq a hf hg hg' v.2,
      lTensor_rTensor]

section Linear

variable {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (u : Fin k → MvPolynomial (Fin H) ℂ)
  {t : ℕ} {c : Coeff A R} (h1 : (-1 : ℂ) ^ ((oddPlaces G.odd i).card + t) = (-1) ^ (H + T + 1))
  (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
include h h1 h2

/-- **M4 (c): `Q` is the linear part of the vector field in the presence of a field `s` without pairing.** To any theory
let an even field `s` be added, which has no pairing. Let `O` be a product of closed words of the theory, or `O = 1`.
The coefficient of `θ` in the vector field at `g + θ ∫ O [s] c` is `(-1)^(H+T+1)` times `∫ Q(O) [s] c`, where `Q` is the
operator of the coupling `g` of the given theory. Here `∫` is the class modulo total derivatives, and `θ` is written to
the right of all other factors. The coefficient `c` has the right parity, and it need not be in the ideal of the
parameters. -/
theorem coeff_eta_lift {g'' : Space (addType q a) (addField G) P.extend (H + T)}
    (hg'' : g''.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g'.val +
      (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _
        (wordClass _ H (liftWords G (traces G.odd H i π (tensorJets u)) *
          word _ [((none, 0) : Jet (Option ι) H)]) ⊗ₜ[ℂ] c)) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _
        (eta hd (addField_compatible hG) (addField_opposite hq a) g'').val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass _ H).rTensor _
        ((LinearMap.mulRight ℂ (word _ [((none, 0) : Jet (Option ι) H)])).rTensor _
          ((liftWords G).toLinearMap.rTensor _
            (localDifferential hd hG hq g (traces G.odd H i π (tensorJets u)))))) := by
  rw [← localDifferential_lift hd hG hq a hf hg hg' (traces_mem_localOperators h _), liftWords_traces]
  rw [liftWords_traces] at hg''
  exact coeff_eta_letter (q := addType q a) (G := addField G) (s := none) rfl
    (fun j => ⟨rfl, by cases j <;> rfl⟩) hd _ _ rfl g' (i := some ∘ i) h u h1 h2 hg''

/-- **M4 (c): `Q` is the operator of the theory for all sizes of the matrices.** To any theory let an even field `s`
without pairing be added. Let `I` be a finite set of indices with the types `τ`, and let `ħ` be even. In the theory of
the matrix entries the coefficient of `θ` in the vector field at `ev(g) + θ ev(∫ O [s] c)` is `(-1)^(H+T+1)` times the
value of `∫ Q(O) [s] c`, where `Q` is the operator of the coupling `g` of the given theory. -/
theorem variation_lift (z : Space (addType q a) (addField G) P (H + T + 1))
    (hz : z.val = wordClass _ H (liftWords G (traces G.odd H i π (tensorJets u)) *
      word _ [((none, 0) : Jet (Option ι) H)]) ⊗ₜ[ℂ] c) {I : Type} [Fintype I] (τ : I → A) (ħ : R)
    (hħ : P.parity ħ = ħ) :
    ((addField G).matrices (addType q a) τ).variation hd
        (matrices_compatible (addType q a) τ (addField_compatible hG)) (Bulk.signed H T (P.atLoop ħ hħ))
        (g'.ev τ ħ hħ) (z.ev τ ħ hħ) =
      value ((addField G).matrices (addType q a) τ) (Names.self (addField G)) (P.atLoop ħ hħ)
        ((-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass _ H).rTensor _
          ((LinearMap.mulRight ℂ (word _ [((none, 0) : Jet (Option ι) H)])).rTensor _
            ((liftWords G).toLinearMap.rTensor _
              (localDifferential hd hG hq g (traces G.odd H i π (tensorJets u))))))) := by
  rw [← value_coeff_eta_shift hd (addField_compatible hG) (addField_opposite hq a)]
  exact congrArg _ (coeff_eta_lift hd hG hq a hf hg hg' h u h1 h2 (by rw [← hz]; rfl))

end Linear

end Operator

/-! ## The square of the operator -/

section Square

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  {g : Space q G P (H + T)}

/-- **M4 (c) for special values of the `ν_a`: the square of the operator `Q`.** Let `w` be a homomorphism of the
polynomials in `ħ²` and the `ν_a` with `w² = w`, for example the value at `ν_o = 1`. If the image of `η_∞(g)` under
`w` is zero, the image of `Q(Q(x))` is zero for every local operator `x`, with nothing divided out. -/
theorem specialize_square {w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ} (hw : ∀ f, w (w f) = w f)
    (h0 : specializeBy w (eta hd hG hq g).val = 0) {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    specializeBy w (withCoefficients (localDifferential hd hG hq g) (localDifferential hd hG hq g x)) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | smul z x _ hx => simp only [map_smul, hx, smul_zero]
  | mem x h =>
    rcases h with rfl | ⟨O, rfl⟩
    · rw [localDifferential_one, map_zero, map_zero]
    · -- the theory with one more field
      let a : A := q.src (O.label ⟨0, O.pos⟩)
      let hG' := addField_compatible hG
      let hq' := addField_opposite hq a
      obtain ⟨f, hf, hg⟩ := g.exists_family
      have hf' : (f.lift a).Good (addField G).odd P (fun _ => False) (H + T) := hf
      let g' : Space (addType q a) (addField G) P (H + T) := ⟨_, mem_couplings_iff.mpr ⟨_, hf', rfl⟩⟩
      have h1 : specializeBy w (eta hd hG' hq' g').val = 0 := by
        rw [eta_lift hd hG hq a hf hg rfl, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h0, map_zero]
      have h2 : liftWords G (O.operator G.odd) ∈ operatorsIn (addType q a) H (addField G).odd (· ≠ none) := by
        rw [← liftWord_operator G a]
        exact Submodule.subset_span ⟨O.len, some ∘ O.label, O.next, O.jet, (liftWord a O).closed,
          fun _ => Option.some_ne_none _, rfl⟩
      have h3 := specialize_square_letter hd hG' hq' (s := none) rfl rfl
        (fun j => ⟨rfl, by cases j <;> rfl⟩) hf' rfl (fun _ _ => Option.some_ne_none _) hw h1 h2
      have hO : O.operator G.odd ∈ localOperators q H G.odd := Submodule.subset_span (.inr ⟨O, rfl⟩)
      rw [localDifferential_lift hd hG hq a hf hg rfl hO] at h3
      -- the values of the operator are local operators
      rw [withCoefficients_lift hd hG hq a hf hg rfl (localDifferential_mem_localOperators hd hG hq hO)] at h3
      -- different words stay different
      obtain ⟨ψ, hψ⟩ := exists_dropWords (H := H) G
      have h5 (z : Words G.odd H ⊗[ℂ] Coeff A R) :
          ψ.toLinearMap.rTensor _ (specializeBy w ((liftWords G).toLinearMap.rTensor (Coeff A R) z)) =
            specializeBy w z := by
        induction z using TensorProduct.inductionOn with
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | tmul v c => exact congrArg (· ⊗ₜ[ℂ] _) (hψ v)
      rw [← h5 (withCoefficients _ _), h3, map_zero]

/-- **M4 (c): the operator `Q` squares to zero at a zero of the vector field.** Let `g` be a uniform coupling with
`η_∞(g) = 0`, that is, a theory for all sizes of the matrices. Then `Q(Q(x)) = 0` for every local operator `x`, with
nothing divided out. Here `Q(y c) = Q(y) c` for coefficients `c`. -/
theorem localDifferential_square (h0 : eta hd hG hq g = 0) {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    withCoefficients (localDifferential hd hG hq g) (localDifferential hd hG hq g x) = 0 := by
  have h := specialize_square hd hG hq (w := AlgHom.id ℂ _) (fun _ => rfl) (by rw [h0]; exact map_zero _) hx
  rwa [specializeBy_id] at h

end Square

end HTProof.Uniform
end
