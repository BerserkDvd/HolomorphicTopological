module

public import HTProof.Examples.AbelianAnomaly
public import HTProof.Examples.PoissonSigma
public import HTProof.Universal.GraphTwoEdge

/-!
# Gauged `βγ` and `bc` systems

Layer D, statement D6 of `SPEC.md`. Let `(H,T) = (1,0)`. As in `AbelianAnomaly.lean`, an odd gauge
field `c` is coupled to finitely many fields `X^i` of parities `s_i` and charges `q_i` by the
density

  `F = ∑ q_i Ψ_i c X^i`,

where `Ψ_i` is the momentum of `X^i`. An even field and its momentum form a `βγ` system, an odd
field and its momentum a `bc` system. Over every parameter algebra

  `η(F ⊗ r) = -½ (∑ (-1)^(s_i) q_i²) [∂c c] ⊗ ħ r²`   (`betaGamma_eta`),

and the class `[∂c c]` is not zero (`BetaGamma.class_ne_zero`). So `F` defines a theory if and only
if the one-loop anomaly vanishes,

  `∑ (-1)^(s_i) q_i² = 0`   (`betaGamma_iff`).

The classical master equation holds for all charges (`betaGamma_classical`; `abelian_classical` for
every `H ≥ 1`). For `T ≥ 2` it is sufficient for the existence of a theory
(`consistent_iff_classical`). Here it is not, and a graph with a loop decides: one `βγ` system of
charge one does not define a theory (`betaGamma_single`), but together with a `bc` system of the
same charge it does (`betaGamma_pair`).

For `(H,T) = (1,0)` the free theory is a chiral algebra. The interaction adds a differential with
the BRST current `F`. For every such theory the quantum master equation is the Maurer–Cartan
equation for the zero mode of `F` (Li, arXiv:1612.01292, Theorem 3.15). The square of the
differential is controlled by the simple pole of the operator product of `F` with itself
(Gaiotto–Kulp–Wu, arXiv:2403.13049, section "Brackets in 2d Chiral Algebras"). Here `F = c J` with
the `U(1)` current `J = ∑ (-1)^(s_i) q_i Ψ_i X^i`, and `∑ (-1)^(s_i) q_i²` is the level of `J` up to
a sign. So the theorem says that the BRST charge squares to zero if and only if the level vanishes.
This reading is not formalized.

In the proof the closed loops of `Abelian.loopTerm` are computed. Two words `Ψ c X` are joined by a
closed loop in one way: `Ψ` in each word is paired with `X` in the other (`BetaGamma.eq_loop`). The
graph has two parallel edges and the weight `-λ` (`Graph.I_twoEdge`), so minus the derivative acts
on the letter `c` of the first word (`BetaGamma.loop_jet`). The operator `∂c c` is not a total
derivative, because its coefficient vanishes on total derivatives
(`BetaGamma.coefficient_derivative`): it could only come from `∂(c c)`, and `c c = 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct
open scoped Classical

namespace BetaGamma

section Loop

open Abelian

/-- Two parallel edges from the first word to the second, between letters without derivatives, give
minus the total derivative of the free letters of the first word. -/
theorem applyI_twoEdge {m k : ℕ} (hm : m = 2) (F : Graph 2 m) (hF : ∀ e, F.src e = 0)
    (r : Fin k → Fin 2) : applyI (H := 1) F 0 r 1 = -Pairing.momentum r 0 := by
  subst hm
  obtain rfl := F.eq_twoEdge hF
  rw [applyI_eq _ Graph.twoEdge.connected_two (Graph.twoEdge.laman_two rfl)]
  apply MvPolynomial.funext
  intro x
  rw [eval_contract, amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    Graph.Iz_twoEdge, map_neg, Pairing.momentum, map_sum, remainder]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [apply_ite (MvPolynomial.eval x), MvPolynomial.eval_X, map_zero]
  rfl

/-- The matching of two words `Ψ c X` with the pairs `Ψ_0 X_1` and `X_0 Ψ_1`. -/
def loop : Matching (vertex : Place 1 1 → Fin 2) :=
  ⟨{toLex (site 0 0, site 1 2), toLex (site 0 2, site 1 0)}, by
    have h {v u : Fin 2} {k l : Fin 3} (h : v ≠ u ∨ k ≠ l) : (site v k : Place 1 1) ≠ site u l :=
      fun h' => h.elim (· (site_injective h').1) (· (site_injective h').2)
    refine ⟨?_, ?_, ?_⟩
    · simp [site_lt]
    · simp [vertex_site]
    · simp [ends, h]⟩

theorem loop_card : loop.val.card = 2 := Finset.card_pair fun h =>
  absurd (site_injective (congrArg (fun f => (ofLex f).1) h)).2 (by decide)

theorem loop_joined : Abelian.Joined loop := by
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl | hf
  · exact .inl ⟨kind_site _ _, kind_site _ _⟩
  · rw [Finset.mem_singleton.mp hf]
    exact .inr ⟨kind_site _ _, kind_site _ _⟩

/-- Both edges of the graph start at the first word. -/
theorem loop_src (e : Fin loop.val.card) : (graph loop).src e = 0 := by
  have h : ∀ f ∈ loop.val, vertex (ofLex f).1 = 0 := by simp [loop, vertex_site]
  exact h _ (label_mem loop e)

/-- The free letters are the two letters `c`. -/
theorem mem_unused_loop (r : Place 1 1) : r ∈ unused loop ↔ ∃ v : Fin 2, site v 1 = r := by
  constructor
  · exact fun h => ⟨vertex r, by rw [← loop_joined.kind_unused loop_card h, site_eq]⟩
  · rintro ⟨v, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf h => ?_⟩
    have h1 : kind (site v 1 : Place 1 1) = 1 := kind_site v 1
    rw [ends, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> rcases loop_joined f hf with h' | h' <;> rw [← h, h1] at h' <;>
      simp at h'

section Unique

variable {p : Matching (vertex : Place 1 1 → Fin 2)} (hj : Abelian.Joined p) (hc : p.val.card = 2)

include hj hc

/-- A closed loop through two words exchanges them. -/
theorem exists_swap : ∃ (σ : Equiv.Perm (Fin 2)) (J : Fin 2 ≃ Fin p.val.card),
    (∀ v, Pairing.label p (J v) = if σ v < v then toLex (site (σ v) 2, site v 0)
      else toLex (site v 0, site (σ v) 2)) ∧ σ 0 = 1 ∧ σ 1 = 0 := by
  obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
  have hv (v : Fin 2) : σ v ≠ v := fun h => (graph p).src_ne_tgt (J v) <| by
    rcases edge_ends hJ v with h' | h' <;> rw [h'.1, h'.2, h]
  have h : ∀ a : Fin 2, (a ≠ 0 → a = 1) ∧ (a ≠ 1 → a = 0) := by decide
  exact ⟨σ, J, hJ, (h _).1 (hv 0), (h _).2 (hv 1)⟩

/-- There is one closed loop through two words. -/
theorem eq_loop : p = loop := by
  obtain ⟨σ, J, hJ, h0, h1⟩ := exists_swap hj hc
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun f hf => ?_)
    (hc.trans loop_card.symm).le).symm
  rcases Finset.mem_insert.mp hf with rfl | hf
  · have h := label_mem p (J 0)
    rwa [hJ, h0, ite_eq_right (by decide)] at h
  · rw [Finset.mem_singleton.mp hf]
    have h := label_mem p (J 1)
    rwa [hJ, h1, ite_eq_left (by decide)] at h

end Unique

/-- The weight `-λ` of two parallel edges becomes minus the derivative of the free letter of the
first word. -/
theorem loop_jet : wickJet loop 0 (tensorJets (JetWord.jets (shape 1 1))) =
    -Pairing.momentum (vertex ∘ freeLabel loop) 0 := by
  have h : tensorJets (JetWord.jets (shape 1 1)) = 1 := Finset.prod_eq_one fun r _ => by
    change MvPolynomial.rename _ (orders 0) = 1
    rw [orders_zero, map_one]
  rw [h]
  change applyI (graph loop) 0 (freeOwner loop) (arrange loop 1) = _
  rw [map_one]
  exact applyI_twoEdge loop_card _ loop_src _

variable {β : Type} (s : β → Bool) (i : β)

/-- The Wick factor of the closed loop, for the matter field `X^i` in both words. -/
theorem loop_factor : wickFactor (oddPlaces (free 1 s).odd (letters fun _ => i))
    ((free 1 s).fields.coeff (letters fun _ => i)) loop = -(-1) ^ (s i).toNat := by
  obtain ⟨σ, J, hJ, h0, h1⟩ := exists_swap loop_joined loop_card
  have hf : wickFactor (oddPlaces (free 1 s).odd (letters fun _ => i))
      ((free 1 s).fields.coeff (letters fun _ => i)) loop =
        loopSign loop σ (s i ^^ decide (Odd (1 + 0 - 1))) (s i) := by
    have h : ∏ f ∈ loop.val, (free 1 s).fields.coeff (letters fun _ => i) f = ∏ v, if σ v < v then
        (if (s i ^^ decide (Odd (1 + 0 - 1))) = true ∨ s i = true then (1 : ℂ) else -1) else 1 := by
      rw [prod_edges J]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hJ, apply_ite ((free 1 s).fields.coeff _), coeff_site s i _ _ (by decide),
        coeff_site s i _ _ (by decide), pair_backward s one_pos, pair_forward]
    rw [wickFactor, loopSign, h, ← letter_odd]
    rfl
  have hz : loopSign loop σ false false = -1 := by
    rw [loopSign, signs_eq, Fin.prod_univ_two, h0, h1]
    simp [Fin.prod_univ_three, crossings_one hJ]
  have hg : (graph loop).Connected := ((graph loop).laman_two (H := 1) (T := 0) rfl).connected
    one_pos (two_pos.trans_eq loop_card.symm)
  rw [hf, show decide (Odd (1 + 0 - 1)) = false by simp, Bool.xor_false]
  cases s i
  · simpa using hz
  · rw [← Bool.not_false, loopSign_not hJ hg, hz]
    simp

/-- The operator `∂c c`. -/
def anomaly : Alg (cotangentOdd 1 0 (parity s)) 1 :=
  (derivatives _ 1).D 0 (Abelian.gauge 1 s) * Abelian.gauge 1 s

/-- The value of the closed loop. -/
theorem loop_value :
    value s (fun _ => i) loop = -(-1 : ℂ) ^ (s i).toNat • (free 1 s).localClass (anomaly s) := by
  let G := free 1 s
  let a : Place 1 1 → (Unit ⊕ β) ⊕ (Unit ⊕ β) := letters fun _ => i
  let g (v : Fin 2) : Place 1 1 := site v 1
  let F {k : ℕ} (f : Fin k → Place 1 1) : In G.odd 1 :=
    G.localClass ((G.fields.letters (a ∘ f)).realize (-Pairing.momentum (vertex ∘ f) 0))
  have hv : value s (fun _ => i) loop = (-1 : ℂ) ^ (s i).toNat • F (freeLabel loop) := by
    rw [value, PairingData.output, ite_eq_left ⟨Finset.insert_nonempty _ _,
      (graph loop).laman_two rfl, _, (mem_unused_loop _).mpr ⟨0, rfl⟩⟩, loop_jet, loop_factor,
      one_pow, one_smul, map_smul, show diagonal (1 + 0) (1 + 1) = -1 by simp [diagonal],
      neg_one_mul, neg_neg, PairingData.realizeClass_apply]
    rfl
  have ha : a ∘ g = fun _ => .inl (.inl ()) := funext fun v => by
    change letter i (kind (site v 1)) = _
    rw [kind_site]
    rfl
  have hb : vertex ∘ g = id := funext fun v => vertex_site v 1
  have hm : Pairing.momentum (H := 1) (id : Fin 2 → Fin 2) 0 =
      tensorJets fun v => orders ((![Pi.single 0 1, 0] : Fin 2 → Fin 1 → ℕ) v) := by
    simp [Pairing.momentum, tensorJets, orders, Fin.prod_univ_two]
  have hF : F g = -G.localClass (anomaly s) := by
    change G.localClass ((G.fields.letters (a ∘ g)).realize (-Pairing.momentum (vertex ∘ g) 0)) = _
    rw [ha, hb, hm, map_neg, G.realize_product, map_neg, anomaly, Abelian.gauge, step, zero_add]
    change -G.localClass (jet _ (.inl (.inl ())) (Pi.single 0 1) *
      (jet _ (.inl (.inl ())) 0 * 1)) = _
    rw [mul_one]
  rw [hv, freeLabel_unique loop (fun v u h => site_lt.mpr (.inl h)) mem_unused_loop F, hF, smul_neg,
    neg_smul]

/-- The closed loops through two words with the same matter field `X^i`. -/
theorem loopTerm_two : loopTerm s (fun _ : Fin 2 => i) =
    -(-1 : ℂ) ^ (s i).toNat • (free 1 s).localClass (anomaly s) := by
  rw [← loop_value, loopTerm, Finset.sum_eq_single loop (fun p _ hn => ite_eq_right_iff.mpr
    fun hc => by_contra fun h => hn (eq_loop (Abelian.joined (output_ne h)) hc))
    fun h => absurd (Finset.mem_univ _) h, ite_eq_left loop_card]

end Loop

section Coefficient

variable {ι : Type} (odd : ι → Bool) (i : ι)

/-- The commutator of a total derivative with the derivative in a jet. -/
theorem partialJet_derivative {H : ℕ} (p : Fin H → ℕ) (a : Fin H) (x : Alg odd H) :
    Operator.partialJet odd i (p + Pi.single a 1) ((derivatives odd H).D a x) =
      (derivatives odd H).D a (Operator.partialJet odd i (p + Pi.single a 1) x) +
        Operator.partialJet odd i p x := by
  induction x using Operator.induction with
  | c z => simp only [derivative_scalar, partialJet_scalar, map_zero, add_zero]
  | j j q =>
    have h1 : (derivatives odd H).D a 1 = 0 := by simpa using derivative_scalar (H := H) odd a 1
    simp only [step, partialJet_jet, add_left_inj, apply_ite ((derivatives odd H).D a), h1,
      map_zero, ite_self, zero_add]
  | mul x y hx hy =>
    simp only [Derivatives.leibniz, partialJet_mul, map_add, hx, hy, twist_derivative, add_mul,
      mul_add]
    abel
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

/-- The coefficient of `∂φ φ` in an operator, for a field `φ` in one holomorphic dimension. -/
def coefficient : Alg odd 1 →ₗ[ℂ] ℂ := (constant odd 1).toLinearMap ∘ₗ
  Operator.partialJet odd i 0 ∘ₗ Operator.partialJet odd i (0 + Pi.single 0 1)

/-- If `φ` is odd, then `φ φ = 0`, and `∂φ φ` does not occur in total derivatives. -/
theorem coefficient_derivative (hi : odd i = true) (a : Fin 1) (x : Alg odd 1) :
    coefficient odd i ((derivatives odd 1).D a x) = 0 := by
  have h : Operator.partialJet odd i 0 (Operator.partialJet odd i 0 x) = 0 := by
    refine derivation_square odd _ _ _ (by rw [hi]; exact odd_one) (fun j p => ?_) x
    split_ifs
    · exact Poisson.partial_one odd i 0
    · exact map_zero _
  rw [Subsingleton.elim a 0]
  change constant odd 1 (Operator.partialJet odd i 0 (Operator.partialJet odd i _ _)) = 0
  rw [partialJet_derivative, map_add, h, add_zero, Poisson.partial_derivative, constant_derivative]

theorem coefficient_one : coefficient odd i 1 = 0 := by
  change constant odd 1 (Operator.partialJet odd i 0 (Operator.partialJet odd i _ 1)) = 0
  rw [Poisson.partial_one, map_zero, map_zero]

theorem coefficient_jets :
    coefficient odd i ((derivatives odd 1).D 0 (jet odd i 0) * jet odd i 0) = 1 := by
  change constant odd 1 (Operator.partialJet odd i 0 (Operator.partialJet odd i _ _)) = 1
  have h : ¬(0 : Fin 1 → ℕ) = 0 + Pi.single 0 1 := fun h => absurd (congrFun h 0) (by simp)
  rw [step, partialJet_mul, partialJet_jet, partialJet_jet, ite_eq_left ⟨rfl, rfl⟩,
    ite_eq_right fun h' => h h'.2, one_mul, mul_zero, add_zero, partialJet_jet,
    ite_eq_left ⟨rfl, rfl⟩, map_one]

end Coefficient

variable {β : Type} (s : β → Bool)

/-- **The operator `∂c c` is not a total derivative**, up to a constant. -/
theorem class_ne_zero : (cotangent 1 0 (Abelian.parity s)).localClass (anomaly s) ≠ 0 := by
  intro h
  let f := coefficient (cotangentOdd 1 0 (Abelian.parity s)) (.inl (.inl ()))
  have h1 : f (anomaly s) = 0 := PairingData.localClass_detect _ f
    (coefficient_derivative _ _ rfl) (coefficient_one _ _) h
  exact one_ne_zero ((coefficient_jets _ _).symm.trans h1)

/-- The parameter `ħ r²` is not zero in `ℂ[r, ħ]/(r, ħ)^4`. -/
theorem parameter_ne_zero : (Parameters.truncated 4).hbar * Parameters.coupling 4 ^ 2 ≠ 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.X 1) * Ideal.Quotient.mk _ (MvPolynomial.X 0) ^ 2 ≠ 0
  rw [← map_pow, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, map_add, Finsupp.degree_single,
    Finsupp.degree_single]
  omega

/-- A vector vanishes if its product with `ħ r²` vanishes over `ℂ[r, ħ]/(r, ħ)^4`. -/
theorem zero_of_tmul {V : Type} [AddCommGroup V] [Module ℂ V] {x : V}
    (h : x ⊗ₜ[ℂ] ((Parameters.truncated 4).hbar * Parameters.coupling 4 ^ 2) = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := not_forall.mp
    (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp parameter_ne_zero)
  have h1 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hf

variable [Fintype β]

/-- The sum of the brackets of two words, with the charges as coefficients. -/
theorem sum_brackets (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R] (r h : R) :
    ∑ e : Fin 2 → β, (Abelian.free 1 s).wordBracket one_pos (Abelian.word 1 ∘ e) (fun _ => 0)
      (fun v => q (e v) • r) h = (-∑ i, (-1) ^ (s i).toNat * q i ^ 2) •
        (Abelian.free 1 s).localClass (anomaly s) ⊗ₜ[ℂ] (h * r ^ 2) := by
  simp only [Abelian.bracket_loop]
  rw [← Fintype.sum_of_injective (fun (i : β) (_ : Fin 2) => i) Function.const_injective
    (fun i => Abelian.loopTerm s (fun _ : Fin 2 => i) ⊗ₜ[ℂ] (h * (q i • r) ^ 2)) _
    (fun e he => ?_) fun i => by rw [Abelian.collect_const], ← Finset.sum_neg_distrib,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [loopTerm_two, smul_pow, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul, mul_neg,
      mul_comm]
  · rw [not_not.mp fun h => he ⟨e 0, funext (Abelian.loopTerm_ne s one_pos h).2⟩, zero_tmul]

end BetaGamma

variable {β : Type} [Fintype β] (s : β → Bool) (q : β → ℂ)

/-- Without topological directions the density `F = ∑ q_i Ψ_i c X^i` solves the classical master
equation for all charges, in every dimension `H ≥ 1`. For `ħ = 0` eta of `F ⊗ r` is a nonzero
multiple of the classical bracket of `F` with itself, times `r²`. It vanishes, because by
`abelian_eta` it is proportional to `ħ`. -/
theorem abelian_classical {H : ℕ} (hH : 0 < H) :
    (cotangent H 0 (Abelian.parity s)).selfBracket (Abelian.density H s q) = 0 := by
  let P := (Parameters.truncated 3).withLoop 0
  have hP : P.hbar = 0 := zero_smul _ _
  obtain ⟨Z, hZ⟩ := abelian_eta hH s
  have h := ((cotangent H 0 (Abelian.parity s)).eta_classical_limit hH (cotangent_compatible _ _ _)
    P hP (Abelian.density_parity s hH q) (Parameters.coupling_mem 3) rfl).symm.trans
      (hZ q P (Parameters.coupling_mem 3) rfl)
  rw [hP, zero_mul, tmul_zero, smul_zero] at h
  exact PairingData.class_zero_of_tmul _
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) h

/-- Gauged `βγ` and `bc` systems solve the classical master equation for all charges. -/
theorem betaGamma_classical :
    (cotangent 1 0 (Abelian.parity s)).selfBracket (Abelian.density 1 s q) = 0 :=
  abelian_classical s q one_pos

/-- **The anomaly of gauged `βγ` and `bc` systems.** For `(H,T) = (1,0)` and the density
`F = ∑ q_i Ψ_i c X^i`, eta of `F ⊗ r` is `-½ (∑ (-1)^(s_i) q_i²) [∂c c] ⊗ ħ r²`. -/
theorem betaGamma_eta {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) :
    ((cotangent 1 0 (Abelian.parity s)).eta one_pos (cotangent_compatible 1 0 _) P
      ((cotangent 1 0 (Abelian.parity s)).coupling P (Abelian.density_parity s one_pos q)
        hr he)).val =
      (-(2 : ℂ)⁻¹ * ∑ i, (-1) ^ (s i).toNat * q i ^ 2) •
        (cotangent 1 0 (Abelian.parity s)).localClass (BetaGamma.anomaly s) ⊗ₜ[ℂ]
          (P.hbar * r ^ 2) := by
  have h (k : ℕ) (hk : k ≠ 0) : (Abelian.free 1 s).etaOrder one_pos P.hbar (Abelian.word 1)
      (fun _ => 0) (fun i => q i • r) k = 0 := by
    obtain ⟨Z, h0, hZ⟩ := Abelian.sum_brackets s one_pos (k + 1)
    refine (congrArg _ (hZ q r P.hbar)).trans ?_
    rw [h0 (by omega), zero_tmul, smul_zero, smul_zero]
  rw [(Abelian.free 1 s).eta_eq one_pos (cotangent_compatible _ _ _) P _ (Abelian.word 1)
    (fun _ => 0) (fun i => q i • r)
    (P.nil_of_le (le_max_left P.bound 3))
    (Abelian.word_degree s one_pos) (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (Abelian.present_word s q r),
    PairingData.finiteEta, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
      fun k _ hk => h k hk]
  refine (congrArg _ (BetaGamma.sum_brackets s q r P.hbar)).trans ?_
  rw [smul_smul, neg_mul, mul_neg]
  rfl

/-- **Gauged `βγ` and `bc` systems define a theory if and only if the one-loop anomaly vanishes.**
Here `(H,T) = (1,0)`, and the matter fields have parities `s_i` and charges `q_i`. -/
theorem betaGamma_iff : (cotangent 1 0 (Abelian.parity s)).Consistent (Abelian.density 1 s q) ↔
    ∑ i, (-1) ^ (s i).toNat * q i ^ 2 = 0 := by
  refine ⟨fun h => ?_, abelian one_pos s q⟩
  have h1 := (betaGamma_eta s q _ (Parameters.coupling_mem 4) rfl).symm.trans
    (congrArg Subtype.val (h.eta _ (Parameters.coupling_mem 4) rfl))
  have h2 := (smul_eq_zero.mp (BetaGamma.zero_of_tmul h1)).resolve_right
    (BetaGamma.class_ne_zero s)
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- One `βγ` system of charge one does not define a theory, although its density solves the
classical master equation. -/
theorem betaGamma_single : ¬(cotangent 1 0 (Abelian.parity fun _ : Fin 1 => false)).Consistent
    (Abelian.density 1 (fun _ => false) fun _ => 1) := by
  rw [betaGamma_iff]
  simp

/-- A `βγ` system and a `bc` system of the same charge define a theory. -/
theorem betaGamma_pair (q : ℂ) : (cotangent 1 0 (Abelian.parity ![false, true])).Consistent
    (Abelian.density 1 ![false, true] fun _ => q) := by
  rw [betaGamma_iff]
  simp [Fin.sum_univ_two]

end HTProof.Pairing.Examples
end
