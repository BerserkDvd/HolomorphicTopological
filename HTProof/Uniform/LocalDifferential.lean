module

public import HTProof.Uniform.LinearPart
public import HTProof.Uniform.OperatorFamilies

/-!
# The operator on local operators as the linear part of the vector field

Layer D, statement M4 (c) of `SPEC.md`, section 8. Let `g` be a uniform coupling, and let `Q = localDifferential g` be
its operator on the local operators, the sum over the graphs with the local operator at the last vertex
(`localDifferential_operator`). Here it is shown that `Q` is the linear part of the vector field `η_∞` at `g`, as for
the operator of a theory.

* `coeff_eta_word`, `coeff_eta_shift`: let `θ` be a new odd parameter, and let `X` be a product of closed words with the
  coefficient `c`. The coefficient of `θ` in `η_∞(g + θ X c)` is `(-1)^(H+T+1)` times the interaction of `Q(X)`, times
  `c`. An interaction is a class modulo total derivatives, and the constant term of `Q(X)` is left out.
* `value_coeff_eta_shift`: the values of this coefficient are the linear parts of the vector fields for the theories of
  the matrix entries, for all finite sets of indices and all even `ħ`.
* `localDifferential_mul_letter`: an even field `s` without pairing is a spectator, `Q(x [s]) = Q(x) [s]`. Here `[s]` is
  the word with the one letter `s`.
* `coeff_eta_letter`, `variation_letter`: so for the interaction `∫ O [s] c` the linear part is `∫ Q(O) [s] c`, up to
  the sign. No term is lost, because the letter `s` always remains. By `exists_read` in `SmearedOperators.lean` the
  interaction `∫ Q(O) [s]` determines `Q(O)`, with nothing divided out.

At a zero of `η_∞` the square of `Q` is zero, see `localDifferential_square` in `AddedField.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree appendOwner appendPolynomial append_tensor)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## The operator of a coupling -/

section Interaction

variable (odd : ι → Bool)

variable (H) in
/-- **The interaction of a local operator**: its class modulo total derivatives, without the constant term. -/
def interaction : Words odd H →ₗ[ℂ] Classes odd H := wordClass odd H ∘ₗ withoutConstant H odd

variable {odd}

/-- The interaction of a product of closed words. -/
theorem interaction_operator (O : TraceWord q H) : interaction H odd (O.operator odd) = O.class' odd :=
  congrArg (wordClass odd H) (withoutConstant_traces O.pos _ _ _)

/-- A product with a word has no constant term. -/
theorem interaction_mul_word (x : Words odd H) (w : List (Jet ι H)) :
    interaction H odd (x * word _ w) = wordClass odd H (x * word _ w) :=
  congrArg (wordClass odd H) (withoutConstant_mul_word x w)

/-- The same for elements with coefficients. -/
theorem interaction_mulRight {S : Type} [AddCommGroup S] [Module ℂ S] (y : Words odd H ⊗[ℂ] S) (w : List (Jet ι H)) :
    (interaction H odd).rTensor S ((LinearMap.mulRight ℂ (word _ w)).rTensor S y) =
      (wordClass odd H).rTensor S ((LinearMap.mulRight ℂ (word _ w)).rTensor S y) := by
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul x c => exact congrArg (· ⊗ₜ[ℂ] c) (interaction_mul_word x w)

/-- The product of zero words. -/
theorem traces_empty (i : Fin 0 → ι) (π : Perm (Fin 0)) (u : Fin 0 → MvPolynomial (Fin H) ℂ) :
    traces odd H i π (tensorJets u) = 1 := by
  rw [show tensorJets u = MvPolynomial.monomial 0 1 from Finset.prod_of_isEmpty _]
  exact (traces_monomial i π 0 1).trans (one_smul ℂ _)

/-- The words along a permutation are local operators, if they are closed. -/
theorem traces_mem_localOperators {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (Q : Jets (Fin k) H) :
    traces odd H i π Q ∈ localOperators q H odd := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add]; exact add_mem hQ hQ'
  | monomial p c =>
    rw [show MvPolynomial.monomial p c = c • MvPolynomial.monomial p (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    cases k with
    | zero => exact .inl ((traces_monomial i π p 1).trans (one_smul ℂ _))
    | succ k =>
      refine .inr ⟨⟨⟨k + 1, Nat.succ_pos k, i, separate p⟩, π, h⟩, ?_⟩
      exact congrArg (traces odd H i π) (tensor_separate p)

variable (G : PairingData ι H T) (ε : ℂ) {n : ℕ}

/-- **The bracket is the interaction of the sum over the graphs with nothing divided out.** -/
theorem interaction_operatorTerm (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    (interaction H G.odd).rTensor _ (operatorTerm G ε x t c p) = bracketTerm G ε x t c p := by
  by_cases hp : (unused p).Nonempty
  · rw [← operatorTerm_class G ε x t c p hp, operatorTerm, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[ℂ] _) (congrArg (wordClass G.odd H) (withoutConstant_traces (Finset.card_pos.mpr hp) _ _ _))
  · have h1 {k : ℕ} (hk : k = 0) (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
        withoutConstant H G.odd (traces G.odd H i π Q) = 0 := by
      subst hk
      exact withoutConstant_empty i π Q
    have h2 : G.output (labels (lists x)) ε p (tensorJets (jets (lists x))) = 0 := by
      rw [PairingData.output, ite_eq_right fun h => hp h.2.2]
    rw [bracketTerm, h2, map_zero, zero_tmul, operatorTerm, LinearMap.rTensor_tmul]
    refine (congrArg (· ⊗ₜ[ℂ] _) (congrArg (wordClass G.odd H) (h1 ?_ _ _ _))).trans (by rw [map_zero, zero_tmul])
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hp)

/-- The coefficient at the last place is a factor on the right. -/
theorem bracket_final (y : Fin n → TraceWord q H) (t : Fin n → ℕ) (c : Fin n → Coeff A R) (X : TraceWord q H) (k : ℕ)
    (a : Coeff A R) : bracket G ε (finalWord y X) (finalWord t k) (finalWord c a) =
      (LinearMap.mulRight ℂ a).lTensor _ (bracket G ε (finalWord y X) (finalWord t 0) (finalWord c 1)) := by
  rw [bracket, bracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bracketTerm, bracketTerm, degree_finalWord, collect_final_any, collect_final, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, mul_one, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- The interaction of `Q(X)`, for the coupling which a family presents. -/
theorem interaction_localOperator (f : TraceFamily q H (Coeff A R)) (N : ℕ) (X : TraceWord q H) :
    (interaction H G.odd).rTensor _ (f.localOperator G ε N X) = ∑ n ∈ Finset.range N,
      (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ e : Fin (n + 1) → f.Index,
        bracket G ε (finalWord (f.word ∘ e) X) (finalWord (f.parity ∘ e) 0) (finalWord (f.coeff ∘ e) 1) := by
  rw [TraceFamily.localOperator, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => interaction_operatorTerm G ε _ _ _ p

end Interaction

/-- **The extension of a linear map to elements with coefficients**, `Q(x c) = Q(x) c`. -/
def withCoefficients {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (Q : V →ₗ[ℂ] W ⊗[ℂ] Coeff A R) : V ⊗[ℂ] Coeff A R →ₗ[ℂ] W ⊗[ℂ] Coeff A R :=
  (LinearMap.mul' ℂ (Coeff A R)).lTensor W ∘ₗ (TensorProduct.assoc ℂ W _ _).toLinearMap ∘ₗ Q.rTensor _

theorem withCoefficients_tmul {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (Q : V →ₗ[ℂ] W ⊗[ℂ] Coeff A R) (x : V) (c : Coeff A R) :
    withCoefficients Q (x ⊗ₜ[ℂ] c) = (LinearMap.mulRight ℂ c).lTensor W (Q x) := mul_coefficient _ _

section Differential

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  (g : Space q G P (H + T))

/-- **The operator `Q` of a uniform coupling** on the local operators, with the sign `χ` for every loop as in the vector
field. On words which are not products of closed words it has no meaning. -/
def localDifferential : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  (Space.exists_operator (loopSign (H + T)) hd hG hq g).choose

/-- **The sum over the graphs.** For a product `O` of closed words and every presentation of `g` as a sum of products of
closed words `Q(O)` is the sum over the graphs with `O` at the last vertex. -/
theorem localDifferential_operator {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) (O : TraceWord q H) :
    localDifferential hd hG hq g (O.operator G.odd) = f.localOperator G (loopSign (H + T)) N O :=
  ((Space.exists_operator (loopSign (H + T)) hd hG hq g).choose_spec.choose_spec.1 f hf hg N hN O).symm

/-- The value at the product of zero words is zero. -/
theorem localDifferential_one : localDifferential hd hG hq g 1 = 0 :=
  (Space.exists_operator (loopSign (H + T)) hd hG hq g).choose_spec.choose_spec.2.1

/-- The coefficients of `Q(x)` are in the ideal of the parameters. -/
theorem localDifferential_mem {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    localDifferential hd hG hq g x ∈ (Coeff.ideal A P).baseChange (Words G.odd H) :=
  ((Space.exists_operator (loopSign (H + T)) hd hG hq g).choose_spec.choose_spec.2.2.1 x hx).1

/-- **M4 (c).** In genus zero `Q` is an odd derivation of the algebra of cyclic words. -/
theorem localDifferential_genus_zero : ∃ Q₀ : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R,
    IsDerivation (coeffSign P) 1 Q₀ ∧ ∀ x ∈ localOperators q H G.odd,
      genusExpansion (localDifferential hd hG hq g x) 0 = Q₀ x := by
  obtain ⟨-, -, h1, h2, -⟩ := (Space.exists_operator (loopSign (H + T)) hd hG hq g).choose_spec.choose_spec
  exact ⟨_, h2, fun x hx => (h1 x hx).2⟩

variable {g} in
/-- The linear part of the vector field for families of words. Let `f` present the coupling `g`, and let `g'` be the
coupling `g + θ z`, where `z` is the sum of the products `X_j` of closed words with the coefficients `c_j`. These need
not be in the ideal of the parameters. -/
theorem TraceFamily.Good.coeff_eta {f f' : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
    (h1 : ∀ j, (-1 : ℂ) ^ ((f'.word j).degree G.odd + f'.parity j) = (-1) ^ (H + T + 1))
    (h2 : ∀ j, Coeff.parity A P (f'.coeff j) = (-1 : ℂ) ^ f'.parity j • f'.coeff j)
    {g' : Space q G P.extend (H + T)} (hg' : (f.shift P (H + T + 1) f').sum G.odd = g'.val) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (Uniform.eta hd hG hq g').val =
      (-1 : ℂ) ^ (H + T + 1) • ∑ j, (LinearMap.mulRight ℂ (f'.coeff j)).lTensor _
        ((interaction H G.odd).rTensor _ (localDifferential hd hG hq g ((f'.word j).operator G.odd))) := by
  rw [eta_eq hd hG hq g' (hf.shift h1 h2) hg' (P.extend.nil_of_le (Nat.le_succ (P.bound + 1))),
    hf.coeff_eta_shift (loopSign (H + T)) hd hG hq h1 h2 P.bound]
  refine congrArg (_ • ·) ?_
  have h3 (j) := localDifferential_operator hd hG hq g hf hg P.nil (f'.word j)
  simp only [h3, interaction_localOperator, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.smul_sum, Finset.sum_comm]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => bracket_final G _ _ _ _ _ _ _)

/-- **The linear part of the vector field.** Let `f'` present the interaction `z` of the parity `H + T + 1` as a sum of
products of closed words `X_j` with coefficients `c_j`. The coefficient of `θ` in `η_∞(g + θ z)` is `(-1)^(H+T+1)` times
the sum over `j` of the interaction of `Q(X_j)`, times `c_j`. Here `θ` is written to the right of all other factors. -/
theorem coeff_eta_shift (z : Space q G P (H + T + 1)) {f' : TraceFamily q H (Coeff A R)}
    (hf' : f'.Good G.odd P (fun _ => False) (H + T + 1)) (hz : f'.sum G.odd = z.val) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val =
      (-1 : ℂ) ^ (H + T + 1) • ∑ j, (LinearMap.mulRight ℂ (f'.coeff j)).lTensor _
        ((interaction H G.odd).rTensor _ (localDifferential hd hG hq g ((f'.word j).operator G.odd))) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  refine hf.coeff_eta hd hG hq hg (fun j => (hf' j).1) (fun j => (hf' j).2.1) ?_
  rw [f.sum_shift, hg, hz]
  rfl

/-- **The linear part of the vector field** in the direction of one product `X` of closed words with the coefficient
`c`. The coefficient of `θ` in the vector field at `g' = g + θ X c` is `(-1)^(H+T+1)` times the interaction of `Q(X)`,
times `c`. Here `c` is any coefficient with the right parity. It need not be in the ideal of the parameters, for
example `c = 1`. -/
theorem coeff_eta_word (X : TraceWord q H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (X.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    {g' : Space q G P.extend (H + T)}
    (hg' : g'.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g.val +
      (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ (X.class' G.odd ⊗ₜ[ℂ] c)) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq g').val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _
        ((interaction H G.odd).rTensor _ (localDifferential hd hG hq g (X.operator G.odd))) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  refine (hf.coeff_eta hd hG hq hg (f' := .single X t c) (fun _ => h1) (fun _ => h2) ?_).trans
    (congrArg (_ • ·) (Fintype.sum_unique (ι := Unit) _))
  rw [f.sum_shift, hg, TraceFamily.sum_single, hg']

/-- The same for `g.shift z`, that is, for the coupling `g + θ z` with `z = X c`. -/
theorem coeff_eta_shift_word (z : Space q G P (H + T + 1)) (X : TraceWord q H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (X.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    (hz : z.val = X.class' G.odd ⊗ₜ[ℂ] c) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _
        ((interaction H G.odd).rTensor _ (localDifferential hd hG hq g (X.operator G.odd))) :=
  coeff_eta_word hd hG hq g X h1 h2 (by rw [← hz]; rfl)

/-- **The linear part and the values.** For every finite set `I` of indices and every even `ħ` the value of the
coefficient of `θ` in `η_∞(g + θ z)` is the coefficient of `θ` in the vector field of the theory of the matrix entries
at `ev(g) + θ ev(z)`. -/
theorem value_coeff_eta_shift (z : Space q G P (H + T + 1)) (τ : I → A) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) :
    value (G.matrices q τ) (Names.self G) (P.atLoop ħ he)
      ((Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val) =
        (G.matrices q τ).variation hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atLoop ħ he))
          (g.ev τ ħ he) (z.ev τ ħ he) := by
  let F := G.matrices q τ
  let hF := matrices_compatible q τ hG
  let Q := P.atLoop ħ he
  refine (value_mapBy (P := Q.extend) (P' := Q) (coeff_hbar Q) F (Names.self G) _).trans ?_
  refine congrArg ((OddExtension.coeff P.parity).lTensor _) ?_
  refine (congrArg Subtype.val (eta_ev (P := P.extend) hd hG hq (g.shift z) τ (OddExtension.base P.parity ħ)
    Q.extend.even)).trans ?_
  refine eta_parameters F hd hF (Q.withLoop_extend _).symm _ _ ?_
  exact value_shift (P := Q) g z F (Names.self G)

end Differential

/-! ## A field without pairing -/

section Spectator

variable (s : ι) (hs' : q.tgt s = q.src s)

/-- **One more word.** Some closed words, and the letter `s` without derivatives as another word. -/
def withLetter {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (u : Fin k → MvPolynomial (Fin H) ℂ) :
    TraceWord q H where
  len := k + 1
  pos := Nat.succ_pos k
  label := Fin.append i fun _ : Fin 1 => s
  jet := Fin.append u fun _ : Fin 1 => 1
  next := sideBySide π (1 : Perm (Fin 1))
  closed := closed_append h fun _ => hs'

/-- The parity does not change, because `s` is even. -/
theorem withLetter_degree {odd : ι → Bool} (he : odd s = false) {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)}
    (h : q.Closed i π) (u : Fin k → MvPolynomial (Fin H) ℂ) :
    (withLetter s hs' h u).degree odd = (oddPlaces odd i).card := by
  refine (card_oddPlaces (Fin.append i fun _ : Fin 1 => s)).trans ?_
  rw [card_oddPlaces, Fin.sum_univ_add]
  simp [he]

/-- The polynomial in the derivatives does not contain those of `s`. -/
theorem tensorJets_letter {k : ℕ} (u : Fin k → MvPolynomial (Fin H) ℂ) :
    tensorJets (Fin.append u fun _ : Fin 1 => 1) = besideJets H (tensorJets u) 1 := by
  rw [← append_tensor, show tensorJets (fun _ : Fin 1 => (1 : MvPolynomial (Fin H) ℂ)) = 1 from
    Finset.prod_eq_one fun _ _ => map_one _]
  rfl

/-- The word with the one letter `s`. -/
theorem traces_letter (odd : ι → Bool) :
    traces odd H (fun _ : Fin 1 => s) 1 1 = word (letterOdd odd H) [((s, 0) : Jet ι H)] := by
  have h := cycleProduct_rotate (letterOdd odd H) fun _ : Fin (0 + 1) => ((s, 0) : Jet ι H)
  rw [show finRotate (0 + 1) = 1 from Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _] at h
  rw [show (1 : Jets (Fin 1) H) = MvPolynomial.monomial 0 1 from rfl, traces_monomial, one_smul]
  exact h

/-- **The local operator `x [s]`.** -/
theorem withLetter_operator (odd : ι → Bool) {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (u : Fin k → MvPolynomial (Fin H) ℂ) : (withLetter s hs' h u).operator odd =
      traces odd H i π (tensorJets u) * word _ [((s, 0) : Jet ι H)] := by
  have h1 : Fin.append i (fun _ : Fin 1 => s) ∘ Fin.castAdd 1 = i := funext fun j => Fin.append_left i _ j
  have h2 : Fin.append i (fun _ : Fin 1 => s) ∘ Fin.natAdd k = fun _ => s := funext fun j => Fin.append_right i _ j
  refine (congrArg (traces odd H _ _) (tensorJets_letter u)).trans ?_
  refine (traces_sideBySide (Fin.append i fun _ : Fin 1 => s) π 1 (tensorJets u) 1).trans ?_
  rw [h1, h2, traces_letter]

variable {G : PairingData ι H T} {s} (hs : ∀ j, G.pair s j = 0 ∧ G.pair j s = 0)

section Sum

variable (ε : ℂ) {n N k : ℕ} (w : Fin N → Fin n) {a : Fin N → ι} {τ : Perm (Fin N)} (Q : Jets (Fin N) H)
  (hq : Opposite q G) (hτ : q.Closed a τ) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)

include hs hq hτ h in
/-- **The word `s` is a spectator.** The matchings in which `s` has a partner have the weight zero. -/
theorem lastSum_letter (Q₁ : Jets (Fin k) H) :
    lastSum q R G ε w a τ Q (Fin.append i fun _ : Fin 1 => s) (sideBySide π 1) (besideJets H Q₁ 1) =
      (LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _ (lastSum q R G ε w a τ Q i π Q₁) := by
  rw [← traces_letter, ← sum_first ε w Q hq hτ h Q₁ 1, lastSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h1
  · rfl
  · obtain ⟨t, ht⟩ := not_forall.mp h1
    obtain ⟨e, he, h2⟩ : ∃ e ∈ p.val, Fin.natAdd N (Fin.natAdd k t) ∈ ends e := by
      simpa [unused] using ht
    have h3 : ∏ e ∈ p.val, G.fields.coeff (Fin.append a (Fin.append i fun _ : Fin 1 => s)) e = 0 := by
      refine Finset.prod_eq_zero he ?_
      rw [show G.fields.coeff _ e = G.pair _ _ from ite_eq_right (p.prop.ordered e he).ne]
      have h4 : Fin.append a (Fin.append i fun _ : Fin 1 => s) (Fin.natAdd N (Fin.natAdd k t)) = s := by
        rw [Fin.append_right, Fin.append_right]
      rcases Finset.mem_insert.mp h2 with h5 | h5
      · rw [← h5, h4, (hs _).1]
      · rw [← Finset.mem_singleton.mp h5, h4, (hs _).2]
    rw [gluedWords_apply, operatorJet_eq_zero ε h3, LinearMap.zero_apply, map_zero, zero_tmul]

/-- A vertex without letters is not connected to the others. -/
theorem lastSum_empty (hd : 0 < H + T) (hn : 0 < n) (i : Fin 0 → ι) (π : Perm (Fin 0)) (Q₁ : Jets (Fin 0) H) :
    lastSum q R G ε w a τ Q i π Q₁ = 0 := by
  rw [lastSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_contra h1
  obtain ⟨h2, h3⟩ := gluedWords_support q R ε _ h1
  obtain ⟨e, he, j, hj, hw⟩ := exists_paired p (h3.connected hd (Finset.card_pos.mpr h2)) (z := Fin.last n) (v := 0)
    fun h => hn.ne' (congrArg Fin.val h)
  induction j using Fin.addCases with
  | left j => exact absurd ((Fin.append_left _ _ j).symm.trans hw) (Fin.castSucc_lt_last (w j)).ne
  | right j => exact j.elim0

end Sum

variable (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (he : G.odd s = false)
  (f : TraceFamily q H (Coeff A R)) (N : ℕ)
include hs hd hG hq he

/-- `Q(O [s])` as a sum over the words at the other vertices. -/
theorem localOperator_letter {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (u : Fin k → MvPolynomial (Fin H) ℂ) : f.localOperator G ε N (withLetter s hs' h u) =
      (LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _ (∑ n ∈ Finset.range N,
        (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ e : Fin (n + 1) → f.Index,
          (-1 : ℂ) ^ ((∑ v, f.parity (e v)) * (oddPlaces G.odd i).card) •
            (LinearMap.mulRight ℂ (collect (degree G.odd ∘ lists (f.word ∘ e)) (f.parity ∘ e) (f.coeff ∘ e)
              Finset.univ)).lTensor _ (lastSum q R G ε (owner (lists (f.word ∘ e))) (labels (lists (f.word ∘ e)))
                (nextAll (f.word ∘ e)) (tensorJets (jets (lists (f.word ∘ e)))) i π (tensorJets u))) := by
  have h1 : (oddPlaces G.odd (Fin.append i fun _ : Fin 1 => s)).card = (oddPlaces G.odd i).card := by
    rw [card_oddPlaces, card_oddPlaces, Fin.sum_univ_add]
    simp [he]
  rw [TraceFamily.localOperator, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  let y := f.word ∘ e
  refine (sum_operatorTerm_final y (f.parity ∘ e) (f.coeff ∘ e) (withLetter s hs' h u) ε hd hG hq).trans ?_
  have h3 := lastSum_letter hs ε (owner (lists y)) (tensorJets (jets (lists y))) hq (closed_nextAll y) h (R := R)
    (tensorJets u)
  rw [← tensorJets_letter] at h3
  rw [map_smul, ← lTensor_rTensor, ← h3, ← h1]
  rfl

variable {P : Parameters R} (g : Space q G P (H + T))

include hs' in
/-- **A field without pairing is a spectator.** For an even field `s` without pairing and the word `[s]` with the one
letter `s` this is `Q(x [s]) = Q(x) [s]`. This holds for all powers of `ħ²`. -/
theorem localDifferential_mul_letter {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    localDifferential hd hG hq g (x * word _ [((s, 0) : Jet ι H)]) =
      (LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _ (localDifferential hd hG hq g x) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]
  | smul z x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, map_smul]
  | mem x h =>
    rcases h with rfl | ⟨O, rfl⟩
    · let i : Fin 0 → ι := Fin.elim0
      have h1 : q.Closed i 1 := fun j => j.elim0
      have h2 : (withLetter s hs' h1 (Fin.elim0 : Fin 0 → MvPolynomial (Fin H) ℂ)).operator G.odd =
          1 * word _ [((s, 0) : Jet ι H)] := by
        rw [withLetter_operator, traces_empty]
      rw [← h2, localDifferential_operator hd hG hq g hf hg P.nil, localDifferential_one, map_zero,
        localOperator_letter hs' hs _ hd hG hq he f _ h1]
      simp only [lastSum_empty _ _ _ hd (Nat.succ_pos _), map_zero, smul_zero, Finset.sum_const_zero]
    · have h2 := withLetter_operator s hs' G.odd O.closed O.jet
      refine (congrArg (localDifferential hd hG hq g) h2.symm).trans ?_
      rw [localDifferential_operator hd hG hq g hf hg P.nil,
        localOperator_letter hs' hs _ hd hG hq he f _ O.closed O.jet]
      refine congrArg _ (Eq.trans ?_ (localDifferential_operator hd hG hq g hf hg P.nil O).symm)
      refine Finset.sum_congr rfl fun n _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
      exact (sum_operatorTerm_final (f.word ∘ e) (f.parity ∘ e) (f.coeff ∘ e) O _ hd hG hq).symm

/-! ### The operator as the linear part of the vector field -/

section Linear

variable {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (u : Fin k → MvPolynomial (Fin H) ℂ)
  {t : ℕ} {c : Coeff A R} (h1 : (-1 : ℂ) ^ ((oddPlaces G.odd i).card + t) = (-1) ^ (H + T + 1))
  (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)

include hs' h h1 h2 in
/-- **M4 (c), the operator `Q` as the linear part of the vector field.** Let `s` be an even field without pairing, and
let `O` be a product of closed words, or `O = 1`. The coefficient of `θ` in the vector field at
`g' = g + θ ∫ O [s] c` is `(-1)^(H+T+1)` times `∫ Q(O) [s] c`. Here `∫` is the class modulo total derivatives, and `θ`
is written to the right of all other factors. No term is lost, because the letter `s` always remains. The interaction
`∫ Q(O) [s] c` has the parity `H + T`. So if `θ` is moved to the left, the linear part is `-θ ∫ Q(O) [s] c`.

The coefficient `c` has the right parity, and it need not be in the ideal of the parameters. If `O` has the parity
`H + T + 1`, one can take `c = 1`. Otherwise one can take a new odd parameter. In both cases the vector field determines
`Q(O)`, see `exists_read` in `SmearedOperators.lean`. -/
theorem coeff_eta_letter {g' : Space q G P.extend (H + T)}
    (hg' : g'.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g.val +
      (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _
        (wordClass G.odd H (traces G.odd H i π (tensorJets u) * word _ [((s, 0) : Jet ι H)]) ⊗ₜ[ℂ] c)) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq g').val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass G.odd H).rTensor _
        ((LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _
          (localDifferential hd hG hq g (traces G.odd H i π (tensorJets u))))) := by
  let X := withLetter s hs' h u
  have h4 : X.degree G.odd = (oddPlaces G.odd i).card := withLetter_degree s hs' he h u
  have h5 : X.operator G.odd = traces G.odd H i π (tensorJets u) * word _ [((s, 0) : Jet ι H)] :=
    withLetter_operator s hs' G.odd h u
  refine (coeff_eta_word hd hG hq g X (by rw [h4, h1]) h2 (hg'.trans ?_)).trans ?_
  · rw [← h5]
    rfl
  · refine congrArg (_ • ·) (congrArg _ ?_)
    rw [h5, localDifferential_mul_letter hs' hs hd hG hq he g (traces_mem_localOperators h _), interaction_mulRight]

variable (z : Space q G P (H + T + 1))
  (hz : z.val = wordClass G.odd H (traces G.odd H i π (tensorJets u) * word _ [((s, 0) : Jet ι H)]) ⊗ₜ[ℂ] c)
include hs' h h1 h2 hz

/-- The same for `g.shift z`, that is, for the coupling `g + θ z` with `z = ∫ O [s] c`. -/
theorem coeff_eta_shift_letter :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ (eta hd hG hq (g.shift z)).val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass G.odd H).rTensor _
        ((LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _
          (localDifferential hd hG hq g (traces G.odd H i π (tensorJets u))))) :=
  coeff_eta_letter hs' hs hd hG hq he g h u h1 h2 (by rw [← hz]; rfl)

/-- **M4 (c): `Q` is the operator of the theory for all sizes of the matrices.** Let `I` be a finite set of indices
with the types `τ`, and let `ħ` be even. In the theory of the matrix entries the coefficient of `θ` in the vector field
at `ev(g) + θ ev(∫ O [s] c)` is `(-1)^(H+T+1)` times the value of `∫ Q(O) [s] c`. -/
theorem variation_letter (τ : I → A) [Fintype I] (ħ : R) (hħ : P.parity ħ = ħ) :
    (G.matrices q τ).variation hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atLoop ħ hħ)) (g.ev τ ħ hħ)
        (z.ev τ ħ hħ) = value (G.matrices q τ) (Names.self G) (P.atLoop ħ hħ) ((-1 : ℂ) ^ (H + T + 1) •
      (LinearMap.mulRight ℂ c).lTensor _ ((wordClass G.odd H).rTensor _
        ((LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _
          (localDifferential hd hG hq g (traces G.odd H i π (tensorJets u)))))) := by
  rw [← value_coeff_eta_shift hd hG hq, coeff_eta_shift_letter hs' hs hd hG hq he g h u h1 h2 z hz]

end Linear

end Spectator

end HTProof.Uniform
end
