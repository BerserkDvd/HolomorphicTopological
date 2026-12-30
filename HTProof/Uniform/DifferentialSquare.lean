module

public import HTProof.Uniform.ParameterChange
public import HTProof.Uniform.SmearedOperators
public import HTProof.Uniform.SpecialValues

/-!
# The square of the operator on local operators

Layer D, for statement M4 (c) of `SPEC.md`, section 8. Let `g` be a zero of the vector field `η_∞`, and let `s` be an
even field without pairing which does not occur in `g`. By `localDifferential_square_letter` the operator `Q` squares to
zero on the local operators which do not contain `s`. For every theory this follows in `AddedField.lean`, where such a
field is added.

For the proof let `O` be a product of closed words. The linear part of the vector field in the direction `∫ O [s] c` is
`∫ Q(O) [s] c`, up to a sign. Here `c` is a coefficient such that the parities are right: it is `1` or a new odd
parameter. The second order is `∫ Q(Q(O)) [s] c` (`exists_second`). The square of `η_∞` is zero, also at
`g + θ ∫ O [s] c`. So `∫ Q(Q(O)) [s] c` is zero (`smear_square`), and this determines `Q(Q(O)) c` by `exists_read`. For
this one has to know that `Q(O)` is again a combination of products of closed words which do not contain `s`
(`TraceFamily.Good.localOperator_mem_operatorSpace`).

The same proof gives more. Let `w` be a homomorphism of the polynomials in `ħ²` and the `ν_a` with `w² = w`, for example
`ν_o ↦ 1`. If the image of `η_∞(g)` under `w` is zero, the image of `Q(Q(O))` is zero (`specialize_square_letter`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open Pairing.OddExtension (Ext)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## The output of the operator -/

section Output

variable {G : PairingData ι H T} {P : Parameters R} {S : ι → Prop} {d : ℕ}

variable (q G P) in
/-- **The local operators with coefficients** of the parity `d`, in the letters `φ_i` with `S i`: the sums of products
of closed words in these letters with coefficients in the ideal of the parameters, such that the parities of the
letters and of the coefficient add up to `d`. -/
def operatorSpace (S : ι → Prop) (d : ℕ) : Submodule ℂ (Words G.odd H ⊗[ℂ] Coeff A R) :=
  Submodule.span ℂ {y | ∃ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) (u : Fin k → MvPolynomial (Fin H) ℂ) (t : ℕ)
    (c : Coeff A R), q.Closed i π ∧ (∀ r, S (i r)) ∧ (-1 : ℂ) ^ ((oddPlaces G.odd i).card + t) = (-1) ^ d ∧
      Coeff.parity A P c = (-1 : ℂ) ^ t • c ∧ c ∈ Coeff.ideal A P ∧ y = traces G.odd H i π (tensorJets u) ⊗ₜ[ℂ] c}

/-- The words along a permutation with a coefficient, for any polynomial in the derivatives. -/
theorem traces_mem_operatorSpace {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (hS : ∀ r, S (i r))
    {t : ℕ} {c : Coeff A R} (h1 : (-1 : ℂ) ^ ((oddPlaces G.odd i).card + t) = (-1) ^ d)
    (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) (h3 : c ∈ Coeff.ideal A P) (Q : Jets (Fin k) H) :
    traces G.odd H i π Q ⊗ₜ[ℂ] c ∈ operatorSpace q G P S d := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial p z =>
    rw [show MvPolynomial.monomial p z = z • tensorJets (separate p) by
      rw [tensor_separate, MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, ← smul_tmul']
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨k, i, π, separate p, t, c, h, hS, h1, h2, h3, rfl⟩)

variable (ε : ℂ) (hd : 0 < H + T) (hq : Opposite q G)
include hd hq

/-- The terms of the operator are products of closed words. -/
theorem operatorTerm_mem {n : ℕ} (hn : 0 < n) {y : Fin n → TraceWord q H} {t : Fin n → ℕ} {c : Fin n → Coeff A R}
    (h1 : ∀ v, (-1 : ℂ) ^ ((y v).degree G.odd + t v) = (-1) ^ (H + T))
    (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v) (h3 : ∀ v, c v ∈ Coeff.ideal A P)
    (hy : ∀ v r, S ((y v).label r)) {O : TraceWord q H} (hO : ∀ r, S (O.label r))
    (p : Matching (owner (lists (finalWord y O)))) :
    operatorTerm G ε (finalWord y O) (finalWord t 0) (finalWord c 1) p ∈
      operatorSpace q G P S (O.degree G.odd + 1) := by
  let x := finalWord y O
  let a := labels (lists x)
  rw [operatorTerm]
  by_cases h4 : p.val.Nonempty ∧ (graph p).Laman H T
  swap
  · rw [operatorJet, ite_eq_right h4, LinearMap.zero_apply, map_zero, zero_tmul]
    exact zero_mem _
  by_cases h5 : ∏ e ∈ p.val, G.fields.coeff a e = 0
  · rw [operatorJet_eq_zero ε h5, LinearMap.zero_apply, map_zero, zero_tmul]
    exact zero_mem _
  have h6 (e) (he : e ∈ p.val) : G.pair (a (ofLex e).1) (a (ofLex e).2) ≠ 0 := by
    have h := Finset.prod_ne_zero_iff.mp h5 e he
    rwa [show G.fields.coeff a e = G.pair (a (ofLex e).1) (a (ofLex e).2) from
      ite_eq_right (p.prop.ordered e he).ne] at h
  refine traces_mem_operatorSpace (t := ∑ v, t v) (closed_newWords (closed_nextAll x) fun e he => hq _ _ (h6 e he))
    (fun r => ?_) ?_ ?_ ?_ _
  · have h7 (v) (j : Fin (x v).len) : S ((x v).label j) := by
      have h8 {X Y : TraceWord q H} (hX : X = Y) (hY : ∀ j, S (Y.label j)) (j : Fin X.len) : S (X.label j) := by
        subst hX
        exact hY j
      induction v using Fin.lastCases with
      | last => exact h8 (finalWord_last y O) hO j
      | cast v => exact h8 (finalWord_cast y O v) (hy v) j
    exact place_cases x (P := fun s => S (labels (lists x) s)) (fun v j => by
      rw [JetWord.labels_place]
      exact h7 v j) _
  · refine (odd_remaining hd (t := t) (fun v => ?_) h4.2 h5).trans ?_
    · rw [JetWord.count_owner]
      change (-1 : ℂ) ^ ((finalWord y O v.castSucc).degree G.odd + t v) = _
      rw [finalWord_cast, h1]
    · rw [JetWord.count_owner]
      change (-1 : ℂ) ^ ((finalWord y O (Fin.last n)).degree G.odd + 1) = _
      rw [finalWord_last]
  · rw [map_mul, degree_finalWord, collect_final, mul_one, map_smul, reflect_collect _ _ _ _ h2]
    rw [show Coeff.parity A P (tupleSurface x p R) = tupleSurface x p R from parity_surface _ _ _ _ _ P,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_comm]
  · refine Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ ⟨Fin.castSucc ⟨0, hn⟩, ?_⟩)
    rw [finalWord_cast]
    exact h3 _

/-- The values of the operator for a family of words. -/
theorem TraceFamily.Good.localOperator_mem_operatorSpace {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hS : ∀ j r, S ((f.word j).label r)) {O : TraceWord q H}
    (hO : ∀ r, S (O.label r)) (N : ℕ) : f.localOperator G ε N O ∈ operatorSpace q G P S (O.degree G.odd + 1) :=
  Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun p _ =>
    operatorTerm_mem ε hd hq (Nat.succ_pos n) (fun v => (hf (e v)).1) (fun v => (hf (e v)).2.1)
      (fun v => hf.coeff_mem (e v)) (fun v => hS (e v)) hO p)

end Output

/-! ## The square -/

section Square

variable {G : PairingData ι H T} {s : ι}

variable (G s) in
/-- The interaction `∫ y [s] c` of a local operator with coefficients `y`. -/
def smear (c : Coeff A R) : Words G.odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Classes G.odd H ⊗[ℂ] Coeff A R :=
  TensorProduct.map (wordClass G.odd H ∘ₗ LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])) (LinearMap.mulRight ℂ c)

/-- The interaction `∫ y [s] c` in single steps. -/
theorem smear_apply (c : Coeff A R) (y : Words G.odd H ⊗[ℂ] Coeff A R) : smear G s c y =
    (LinearMap.mulRight ℂ c).lTensor _ ((wordClass G.odd H).rTensor _
      ((LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _ y)) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b => rfl

/-- The interaction `∫ y [s] c` determines `y c`. -/
theorem smear_eq_zero (he : G.odd s = false) (hs' : q.tgt s = q.src s) {c : Coeff A R}
    {y : Words G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ LinearMap.range ((operatorsIn q H G.odd (· ≠ s)).subtype.rTensor (Coeff A R)))
    (h : smear G s c y = 0) : (LinearMap.mulRight ℂ c).lTensor _ y = 0 := by
  obtain ⟨L, hL⟩ := exists_read (H := H) (odd := G.odd) he hs'
  rw [← map_zero (L.rTensor (Coeff A R)), ← h]
  obtain ⟨y, rfl⟩ := hy
  clear h
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b => exact congrArg (· ⊗ₜ[ℂ] (b * c)) (hL x.1 x.2).symm

/-- The action of `w` on the coefficients of an interaction `∫ y [s] c`. -/
theorem specialize_smear (w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ) (c : Coeff A R)
    (y : Words G.odd H ⊗[ℂ] Coeff A R) :
    specializeBy w (smear G s c y) = smear G s 1 (specializeBy w ((LinearMap.mulRight ℂ c).lTensor _ y)) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b => exact congrArg (_ ⊗ₜ[ℂ] ·) (mul_one (Coeff.specialize w (b * c))).symm

/-- For the image under `w` of a product with a coefficient only the image of this coefficient matters. -/
theorem specialize_mulRight {V : Type} [AddCommGroup V] [Module ℂ V]
    {w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ} (hw : ∀ f, w (w f) = w f) (c : Coeff A R)
    (y : V ⊗[ℂ] Coeff A R) : specializeBy w ((LinearMap.mulRight ℂ (Coeff.specialize w c)).lTensor V y) =
      specializeBy w ((LinearMap.mulRight ℂ c).lTensor V y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b =>
    refine congrArg (x ⊗ₜ[ℂ] ·) ?_
    change Coeff.specialize w (b * Coeff.specialize w c) = Coeff.specialize w (b * c)
    rw [map_mul, map_mul, Coeff.specialize_specialize hw]

/-- The coefficients in the definition of `operatorSpace` are forgotten. -/
theorem operatorSpace_le {P : Parameters R} {S : ι → Prop} {d : ℕ} :
    operatorSpace q G P S d ≤ LinearMap.range ((operatorsIn q H G.odd S).subtype.rTensor (Coeff A R)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, i, π, u, t, c, h, hS, -, -, -, rfl⟩
  exact ⟨⟨_, Submodule.subset_span ⟨k, i, π, u, h, hS, rfl⟩⟩ ⊗ₜ c, rfl⟩

variable {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  {g : Space q G P (H + T)}

/-- The values of `Q` for the operators in the letters `φ_i` with `S i`, if the coupling contains only these letters. -/
theorem localDifferential_mem_range {S : ι → Prop} {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val) (hS : ∀ j r, S ((f.word j).label r))
    {x : Words G.odd H} (hx : x ∈ operatorsIn q H G.odd S) : localDifferential hd hG hq g x ∈
      LinearMap.range ((operatorsIn q H G.odd S).subtype.rTensor (Coeff A R)) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx
  | mem x hx =>
    obtain ⟨k, i, π, u, h, hi, rfl⟩ := hx
    cases k with
    | zero =>
      rw [traces_empty, localDifferential_one]
      exact zero_mem _
    | succ k =>
      let O : TraceWord q H := ⟨⟨k + 1, Nat.succ_pos k, i, u⟩, π, h⟩
      change localDifferential hd hG hq g (O.operator G.odd) ∈ _
      rw [localDifferential_operator hd hG hq g hf hg P.nil]
      exact operatorSpace_le (hf.localOperator_mem_operatorSpace (loopSign (H + T)) hd hq hS (O := O) hi P.bound)

/-- The same for operators with coefficients. -/
theorem withCoefficients_mem_range {S : ι → Prop} {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val) (hS : ∀ j r, S ((f.word j).label r))
    {y : Words G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ LinearMap.range ((operatorsIn q H G.odd S).subtype.rTensor (Coeff A R))) :
    withCoefficients (localDifferential hd hG hq g) y ∈
      LinearMap.range ((operatorsIn q H G.odd S).subtype.rTensor (Coeff A R)) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add]; exact add_mem hy hy'
  | tmul v c =>
    obtain ⟨z, hz⟩ := localDifferential_mem_range hd hG hq hf hg hS v.2
    refine ⟨(LinearMap.mulRight ℂ c).lTensor _ z, ?_⟩
    rw [LinearMap.rTensor_tmul, withCoefficients_tmul, Submodule.subtype_apply, ← hz, lTensor_rTensor]

variable (he : G.odd s = false) (hs' : q.tgt s = q.src s) (hs : ∀ j, G.pair s j = 0 ∧ G.pair j s = 0)
  {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  (hfs : ∀ j r, (f.word j).label r ≠ s) {w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ}
  (hw : ∀ f, w (w f) = w f) (h0 : specializeBy w (eta hd hG hq g).val = 0)

omit hw h0 in
include he hs' hs hf hg hfs in
/-- **The vector field in second order.** Let `O` be a product of closed words and `c` a coefficient, whose parities add
up to `H + T + 1`. Let `z = g + θ ∫ O [s] c` with a new odd parameter `θ`. Then `η_∞(z) = η_∞(g) + Y` for
`Y = -θ ∫ Q(O) [s] c`. For one more odd parameter `θ'` the coefficient of `θ'` in `η_∞(z + θ' Y)` is
`(∫ Q(Q(O)) [s] c) θ`. In the statement `θ` and `θ'` are written to the right of all other factors. -/
theorem exists_second {O : TraceWord q H} (hO : ∀ r, O.label r ≠ s) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) :
    ∃ (z : Space q G P.extend (H + T)) (Y : Space q G P.extend (H + T + 1)),
      z.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g.val +
        (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ (smear G s c (O.operator G.odd ⊗ₜ[ℂ] 1)) ∧
      Y.val = (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _
        (smear G s c (localDifferential hd hG hq g (O.operator G.odd))) ∧
      (eta hd hG hq z).val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ (eta hd hG hq g).val +
        Y.val ∧
      (Coeff.mapBy (OddExtension.coeff P.extend.parity)).lTensor _ (eta hd hG hq (z.shift Y)).val =
        (Coeff.mapBy (timesTheta P)).lTensor _ (smear G s c (withCoefficients (localDifferential hd hG hq g)
          (localDifferential hd hG hq g (O.operator G.odd)))) := by
  let Q := localDifferential hd hG hq g
  let σ : ℂ := (-1) ^ (H + T + 1)
  let X := withLetter s hs' O.closed O.jet
  have hX : X.operator G.odd = O.operator G.odd * word _ [((s, 0) : Jet ι H)] := withLetter_operator _ _ _ _ _
  -- the coupling `g + θ ∫ O [s] c`
  let f₁ : TraceFamily q H (Coeff A R) := .single X t c
  have h3 (j : f₁.Index) : (-1 : ℂ) ^ ((f₁.word j).degree G.odd + f₁.parity j) = (-1) ^ (H + T + 1) :=
    (congrArg (fun k => (-1 : ℂ) ^ (k + t)) (withLetter_degree s hs' he O.closed O.jet)).trans h1
  have hf₁ := hf.shift (f' := f₁) h3 fun _ => h2
  let g' : Space q G P.extend (H + T) := ⟨_, mem_couplings_iff.mpr ⟨_, hf₁, rfl⟩⟩
  have hb : g.val = (Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor _ g'.val := by
    rw [show g'.val = _ from f.sum_shift P (H + T + 1) f₁ G.odd, map_add, map_smul, body_lTensor_base,
      body_lTensor_theta, smul_zero, add_zero, hg]
  -- its vector field
  have h5 : (eta hd hG hq g').val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _
      (eta hd hG hq g).val + (Coeff.mapBy (timesTheta P)).lTensor _ (σ • smear G s c (Q (O.operator G.odd))) := by
    rw [eta_change (bodyHom P) (bodyHom_parity P) (bodyHom_mem P) hd hG hq (g := g') (g' := g) hb]
    refine (decompose_theta P _).symm.trans (congrArg (_ + ·) (congrArg _ ?_))
    refine (hf.coeff_eta hd hG hq hg h3 (fun _ => h2) (g' := g') rfl).trans (congrArg (σ • ·) ?_)
    refine (Fintype.sum_unique (ι := Unit) _).trans ?_
    change (LinearMap.mulRight ℂ c).lTensor _ ((interaction H G.odd).rTensor _ (Q (X.operator G.odd))) = _
    rw [hX, smear_apply]
    dsimp only [Q]
    rw [localDifferential_mul_letter hs' hs hd hG hq he g (Submodule.subset_span (.inr ⟨O, rfl⟩)), interaction_mulRight]
  -- the multiple of `θ` as a sum of words
  have hQ : Q (O.operator G.odd) ∈ operatorSpace q G P (· ≠ s) (O.degree G.odd + 1) := by
    dsimp only [Q]
    rw [localDifferential_operator hd hG hq g hf hg P.nil]
    exact hf.localOperator_mem_operatorSpace _ hd hq hfs hO _
  obtain ⟨n, z, b, hz⟩ := Submodule.mem_span_set'.mp hQ
  choose k i π u t' c' h6 h7 h8 h9 h10 h11 using fun j => (b j).2
  let f₂ : TraceFamily q H (Coeff A (Ext P.parity)) := ⟨Fin n, inferInstance, fun j => withLetter s hs' (h6 j) (u j),
    fun j => t' j + t + 1, fun j => Coeff.mapBy (timesTheta P) (σ • z j • (c' j * c))⟩
  have hf₂ : f₂.Good G.odd P.extend (fun _ => False) (H + T + 1) := by
    refine fun j => ⟨?_, ?_, .inl ?_⟩
    · refine (congrArg (fun k => (-1 : ℂ) ^ (k + (t' j + t + 1))) (withLetter_degree s hs' he (h6 j) (u j))).trans ?_
      rw [← h1, ← add_assoc, ← add_assoc, pow_succ, pow_add, h8]
      ring
    · change Coeff.parity A P.extend (Coeff.mapBy (timesTheta P) _) = _ • Coeff.mapBy (timesTheta P) _
      have h : Coeff.parity A P (σ • z j • (c' j * c)) = (-1 : ℂ) ^ (t' j + t) • σ • z j • (c' j * c) := by
        rw [map_smul, map_smul, map_mul, h9, h2, smul_mul_smul_comm, ← pow_add, smul_comm (z j), smul_comm σ]
      rw [Coeff.mapBy_timesTheta, map_mul, Coeff.parity_base, Coeff.parity_theta, h, map_smul, smul_mul_smul_comm,
        ← pow_succ]
    · change Coeff.mapBy (timesTheta P) _ ∈ _
      rw [Coeff.mapBy_timesTheta]
      exact Coeff.theta_mem _
  have h12 : f₂.sum G.odd = (Coeff.mapBy (timesTheta P)).lTensor _ (σ • smear G s c (Q (O.operator G.odd))) := by
    rw [← hz, map_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul (smear G s c), h11 j]
    change (withLetter s hs' (h6 j) (u j)).class' G.odd ⊗ₜ[ℂ] Coeff.mapBy (timesTheta P) (σ • z j • (c' j * c)) =
      (Coeff.mapBy (timesTheta P)).lTensor _ (σ • z j • (wordClass G.odd H _ ⊗ₜ[ℂ] (c' j * c)))
    rw [← tmul_smul, ← tmul_smul, LinearMap.lTensor_tmul]
    exact congrArg (· ⊗ₜ[ℂ] _) (congrArg (wordClass G.odd H) (withLetter_operator s hs' G.odd (h6 j) (u j)))
  let Y : Space q G P.extend (H + T + 1) := ⟨_, mem_couplings_iff.mpr ⟨f₂, hf₂, rfl⟩⟩
  have h13 : g'.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g.val +
      σ • (Coeff.mapBy (timesTheta P)).lTensor _ (smear G s c (O.operator G.odd ⊗ₜ[ℂ] 1)) := by
    rw [show g'.val = _ from f.sum_shift P (H + T + 1) f₁ G.odd, hg, TraceFamily.sum_single]
    refine congrArg (_ + ·) (congrArg (_ • ·) (congrArg _ ?_))
    change wordClass G.odd H (X.operator G.odd) ⊗ₜ[ℂ] c = wordClass G.odd H (O.operator G.odd * _) ⊗ₜ[ℂ] (1 * c)
    rw [hX, one_mul]
  refine ⟨g', Y, h13, h12.trans (map_smul _ _ _), h5.trans (congrArg (_ + ·) h12.symm), ?_⟩
  -- the terms of the second order
  have h15 (j) : (LinearMap.mulRight ℂ (f₂.coeff j)).lTensor _ ((interaction H G.odd).rTensor _
      (localDifferential hd hG hq g' ((f₂.word j).operator G.odd))) = (Coeff.mapBy (timesTheta P)).lTensor _
        (σ • z j • smear G s c (withCoefficients Q (b j).1)) := by
    have h16 (y : Words G.odd H ⊗[ℂ] Coeff A (Ext P.parity)) (a a' : ℂ) (e : Coeff A R) :
        (LinearMap.mulRight ℂ (a • a' • (e * c))).lTensor _ ((Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor _
          ((wordClass G.odd H).rTensor _ ((LinearMap.mulRight ℂ (word _ [((s, 0) : Jet ι H)])).rTensor _ y))) =
            a • a' • smear G s c ((LinearMap.mulRight ℂ e).lTensor _
              ((Coeff.mapAlg A (bodyHom P)).toLinearMap.lTensor _ y)) := by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul x r =>
        change wordClass G.odd H _ ⊗ₜ[ℂ] (_ * (a • a' • (e * c))) = a • a' • wordClass G.odd H _ ⊗ₜ[ℂ] (_ * e * c)
        rw [mul_smul_comm, mul_smul_comm, mul_assoc, tmul_smul, tmul_smul]
        rfl
    have h17 := localDifferential_change (bodyHom P) (bodyHom_parity P) (bodyHom_mem P) hd hG hq (g := g')
      (g' := g) hb (traces_mem_localOperators (h6 j) (tensorJets (u j)))
    change (LinearMap.mulRight ℂ (Coeff.mapBy (timesTheta P) _)).lTensor _ _ = _
    rw [show (f₂.word j).operator G.odd = _ from withLetter_operator s hs' G.odd (h6 j) (u j),
      localDifferential_mul_letter hs' hs hd hG hq he g' (traces_mem_localOperators (h6 j) _), interaction_mulRight,
      mulRight_theta, h16, ← h17, h11 j, withCoefficients_tmul]
  have h16 : σ * σ = 1 := by rw [← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
  refine (coeff_eta_shift hd hG hq g' Y hf₂ rfl).trans ((congrArg (σ • ·) (?_ : _ = (Coeff.mapBy (timesTheta P)).lTensor
    _ (σ • smear G s c (withCoefficients Q (Q (O.operator G.odd)))))).trans ?_)
  · rw [← hz, map_sum, map_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => (h15 j).trans ?_
    rw [map_smul (withCoefficients Q), map_smul (smear G s c)]
  · rw [map_smul, smul_smul, h16, one_smul]

include he hs' hs hf hg hfs hw h0 in
/-- The image of the interaction `∫ Q(Q(O)) [s] c` under `w` is zero, if that of `η_∞(g)` is zero. For this the square
of the vector field at `g + θ ∫ O [s] c` is written with `exists_second`. -/
theorem smear_square {O : TraceWord q H} (hO : ∀ r, O.label r ≠ s) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) :
    specializeBy w (smear G s c (withCoefficients (localDifferential hd hG hq g)
      (localDifferential hd hG hq g (O.operator G.odd)))) = 0 := by
  obtain ⟨z, Y, -, -, h3, h4⟩ := exists_second hd hG hq he hs' hs hf hg hfs hO h1 h2
  -- the image of the vector field at `z` is that of `Y`
  have h5 : (eta hd hG hq z).specialize w = Y.specialize w := Subtype.ext (by
    change specializeBy w (eta hd hG hq z).val = specializeBy w Y.val
    rw [h3, map_add, specializeBy_mapBy, h0, map_zero, zero_add])
  have h6 := specialize_eta_square hw hd hG hq z
  rw [h5] at h6
  have h7 : (eta hd hG hq (z.shift (Y.specialize w))).specialize w = (eta hd hG hq (z.shift Y)).specialize w := by
    rw [← specialize_eta hw hd hG hq (z.shift (Y.specialize w)), ← specialize_eta hw hd hG hq (z.shift Y),
      Space.specialize_shift, Space.specialize_shift]
    exact congrArg (fun y => (eta hd hG hq ((z.specialize w).shift y)).specialize w)
      (Subtype.ext (specializeBy_specializeBy hw _))
  have h8 : specializeBy w ((Coeff.mapBy (OddExtension.coeff P.extend.parity)).lTensor _
      (eta hd hG hq (z.shift Y)).val) = 0 := by
    refine Eq.trans ?_ h6
    rw [specializeBy_mapBy, specializeBy_mapBy]
    exact congrArg _ (congrArg Subtype.val h7).symm
  rw [h4, specializeBy_mapBy] at h8
  exact timesTheta_injective P h8

include he hs' hs hf hg hfs hw h0 in
/-- **The square of `Q`** for a product `O` of closed words, times a coefficient `c`. The parities of `O` and of `c` add
up to `H + T + 1`. The images under `w` are taken, and that of `η_∞(g)` is zero. -/
theorem square_mulRight {O : TraceWord q H} (hO : ∀ r, O.label r ≠ s) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) :
    specializeBy w ((LinearMap.mulRight ℂ c).lTensor _ (withCoefficients (localDifferential hd hG hq g)
      (localDifferential hd hG hq g (O.operator G.odd)))) = 0 := by
  have h3 := smear_square hd hG hq he hs' hs hf hg hfs hw h0 hO h1 h2
  have hO' : O.operator G.odd ∈ operatorsIn q H G.odd (· ≠ s) :=
    Submodule.subset_span ⟨O.len, O.label, O.next, O.jet, O.closed, hO, rfl⟩
  obtain ⟨y, hy⟩ := withCoefficients_mem_range hd hG hq hf hg hfs (localDifferential_mem_range hd hG hq hf hg hfs hO')
  rw [specialize_smear] at h3
  refine Eq.trans ?_ (smear_eq_zero he hs' ⟨specializeBy w ((LinearMap.mulRight ℂ c).lTensor _ y), ?_⟩ h3)
  · rw [LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply]
  · rw [← hy, lTensor_rTensor, lTensor_rTensor]

/-- The local operators in some of the letters are local operators. -/
theorem operatorsIn_le (S : ι → Prop) : operatorsIn q H G.odd S ≤ localOperators q H G.odd := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, i, π, u, h, -, rfl⟩
  exact traces_mem_localOperators h _

/-- All local operators are operators in the letters of the theory. -/
theorem localOperators_le : localOperators q H G.odd ≤ operatorsIn q H G.odd fun _ => True := by
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | ⟨O, rfl⟩)
  · exact Submodule.subset_span ⟨0, Fin.elim0, 1, Fin.elim0, fun j => j.elim0, fun _ => trivial,
      (traces_empty _ _ _).symm⟩
  · exact Submodule.subset_span ⟨O.len, O.label, O.next, O.jet, O.closed, fun _ => trivial, rfl⟩

/-- **The operator `Q` maps local operators to local operators** with coefficients: the values are combinations of
products of closed words. -/
theorem localDifferential_mem_localOperators {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    localDifferential hd hG hq g x ∈
      LinearMap.range ((localOperators q H G.odd).subtype.rTensor (Coeff A R)) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨y, hy⟩ := localDifferential_mem_range hd hG hq hf hg (S := fun _ => True) (fun _ _ => trivial)
    (localOperators_le hx)
  refine ⟨(Submodule.inclusion (operatorsIn_le _)).rTensor _ y, ?_⟩
  rw [← hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

include he hs' hs hf hg hfs hw h0 in
/-- **The square of `Q` at a zero of the image of the vector field.** Let there be an even field `s` without pairing
which does not occur in `g`. If the image of `η_∞(g)` under `w` is zero, the image of `Q(Q(x))` is zero for every
local operator `x` which does not contain `s`. -/
theorem specialize_square_letter {x : Words G.odd H} (hx : x ∈ operatorsIn q H G.odd (· ≠ s)) :
    specializeBy w (withCoefficients (localDifferential hd hG hq g) (localDifferential hd hG hq g x)) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | smul z x _ hx => rw [map_smul, map_smul, map_smul, hx, smul_zero]
  | mem x hx =>
    obtain ⟨k, i, π, u, h, hi, rfl⟩ := hx
    cases k with
    | zero => rw [traces_empty, localDifferential_one, map_zero, map_zero]
    | succ k =>
      let O : TraceWord q H := ⟨⟨k + 1, Nat.succ_pos k, i, u⟩, π, h⟩
      change specializeBy w (withCoefficients _ (localDifferential hd hG hq g (O.operator G.odd))) = 0
      rcases Nat.even_or_odd (O.degree G.odd + (H + T + 1)) with h1 | h1
      · -- the coefficient `1`
        have h2 := square_mulRight hd hG hq he hs' hs hf hg hfs hw h0 (O := O) hi (t := 0) (c := 1)
          (Strings.sign_congr (by simpa using h1)) (by rw [map_one, pow_zero, one_smul])
        rwa [LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply] at h2
      · -- the coefficient is a new odd parameter
        let β := OddExtension.base P.parity
        have hp (r : R) : P.extend.parity (β r) = β (P.parity r) := OddExtension.parity_base P.parity r
        have hi' (r : R) (hr : r ∈ P.ideal) : β r ∈ P.extend.ideal := by
          change OddExtension.body P.parity (β r) ∈ P.ideal
          rwa [OddExtension.body_base]
        have hf₁ := hf.map β hp hi'
        have hg₁ : (f.map (Coeff.mapAlg A β)).sum G.odd = (Coeff.mapAlg A β).toLinearMap.lTensor _ g.val := by
          rw [← hg]
          exact f.sum_map (Coeff.mapAlg A β).toLinearMap
        let g₁ : Space q G P.extend (H + T) := ⟨_, mem_couplings_iff.mpr ⟨_, hf₁, hg₁⟩⟩
        have h2 : specializeBy w (eta hd hG hq g₁).val = 0 := by
          rw [eta_change β hp hi' hd hG hq (g := g) (g' := g₁) rfl]
          exact (specializeBy_mapBy w β.toLinearMap _).trans ((congrArg _ h0).trans (map_zero _))
        have h3 := square_mulRight hd hG hq he hs' hs hf₁ hg₁ hfs hw h2 (O := O) hi (t := 1) (c := Coeff.theta A P)
          (Strings.sign_congr (by simpa [add_assoc, add_comm, add_left_comm] using h1.add_one))
          (by rw [Coeff.parity_theta, pow_one])
        have hO : O.operator G.odd ∈ operatorsIn q H G.odd (· ≠ s) :=
          Submodule.subset_span ⟨k + 1, i, π, u, h, hi, rfl⟩
        rw [localDifferential_change β hp hi' hd hG hq (g := g) (g' := g₁) rfl (operatorsIn_le _ hO)] at h3
        refine timesTheta_injective P (Eq.trans ((specializeBy_mapBy w (timesTheta P) _).symm.trans ?_) h3)
        refine congrArg (specializeBy w) ?_
        obtain ⟨y, hy⟩ := localDifferential_mem_range hd hG hq hf hg hfs hO
        rw [← hy]
        clear hy h3
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [map_add, hy, hy']
        | tmul y c =>
          rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, withCoefficients_tmul, withCoefficients_tmul,
            Submodule.subtype_apply,
            localDifferential_change β hp hi' hd hG hq (g := g) (g' := g₁) rfl (operatorsIn_le _ y.2)]
          generalize localDifferential hd hG hq g _ = m
          induction m using TensorProduct.inductionOn with
          | add m m' hm hm' => simp only [map_add, hm, hm']
          | tmul v e =>
            refine congrArg (v ⊗ₜ[ℂ] ·) ?_
            rw [LinearMap.mulRight_apply, Coeff.mapBy_timesTheta, map_mul]
            rfl

omit hw h0 in
include he hs' hs hf hg hfs in
/-- **The operator `Q` squares to zero at a zero of the vector field**, if there is an even field `s` without pairing
which does not occur in `g`. Then `Q(Q(x)) = 0` for every local operator `x` which does not contain `s`. Here
`Q(y c) = Q(y) c` for coefficients `c`. -/
theorem localDifferential_square_letter (h0 : eta hd hG hq g = 0) {x : Words G.odd H}
    (hx : x ∈ operatorsIn q H G.odd (· ≠ s)) :
    withCoefficients (localDifferential hd hG hq g) (localDifferential hd hG hq g x) = 0 := by
  have h := specialize_square_letter hd hG hq he hs' hs hf hg hfs (w := AlgHom.id ℂ _) (fun _ => rfl)
    (by rw [h0]; exact map_zero _) hx
  rwa [specializeBy_id] at h

end Square

end HTProof.Uniform
end
