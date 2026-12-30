module

public import HTProof.Strings.LetterDerivations
public import HTProof.Uniform.LastVertex

/-!
# The derivation for given words at the other vertices

Layer F, for statement M4 (c) of `SPEC.md`, section 8. The words at all vertices but the last one are fixed, and their
coefficients give a factor `C`. The part of genus zero of the sum over the matchings, with this factor and with the sign
which arises when `C` is moved to the right of the words at the last vertex, is `lastValue`. As a function of the words
at the last vertex it has the properties of an odd derivation.

* `lastValue_renumber`: it changes by the sign of Koszul if the letters are written in another order.
* `lastValue_parity`: it is odd, together with the coefficients. This follows from the numbers of the edges and vertices
  of a Laman graph (`odd_remaining`).
* `lastValue_sideBySide`: it satisfies the rule of Leibniz for two products of closed words.
* `lastValue_mem`: its coefficients are in the ideal of the parameters, if `C` is.

So there is a derivation of the algebra of cyclic words with these values (`exists_lastDerivation`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (appendOwner appendPolynomial)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-- The words along the cycles of a permutation have the parity of the letters. -/
theorem traces_hom {odd : ι → Bool} {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    Hom (letterOdd odd H) (oddPlaces odd i).card (traces odd H i π Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => rw [map_add]; exact h.add h'
  | monomial p c =>
    rw [traces_monomial]
    refine Hom.smul c ?_
    have h := cycleProduct_hom (letterOdd odd H) π fun s => [(i s, fun a => p (s, a))]
    rwa [show ∑ s, deg (letterOdd odd H) [(i s, fun a => p (s, a))] = (oddPlaces odd i).card by
      rw [card_oddPlaces]
      exact Finset.sum_congr rfl fun s _ => by simp [Point.par]] at h

/-- **The parity of the remaining letters** of a matching with a Laman graph. The letters at each vertex but the last
one have the parity of `H + T`, together with the numbers `t v`. -/
theorem odd_remaining {G : PairingData ι H T} (hd : 0 < H + T) {n l : ℕ} {w : Fin l → Fin (n + 1)} {a : Fin l → ι}
    {t : Fin n → ℕ} (ht : ∀ v, (-1 : ℂ) ^ (count (oddPlaces G.odd a) w v.castSucc + t v) = (-1) ^ (H + T))
    {p : Matching w} (hl : (graph p).Laman H T) (h : ∏ e ∈ p.val, G.fields.coeff a e ≠ 0) :
    (-1 : ℂ) ^ ((oddPlaces G.odd (a ∘ freeLabel p)).card + ∑ v, t v) =
      (-1) ^ (count (oddPlaces G.odd a) w (Fin.last n) + 1) := by
  let s := oddPlaces G.odd a
  have h1 := free_odd_pow p s (rank_parity s _ p (G.fields.pair_parity a) h)
  have h2 := field_pow Finset.univ s w
  have h3 := total_pow (f := fun v : Fin n => count s w v.castSucc) (t := t) (d := H + T) Finset.univ ht
  have h4 := laman_degree (graph p) hd hl
  rw [Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _, Fin.sum_univ_castSucc, pow_add] at h2
  have h5 : (H + T) * n = (H + T - 1) * p.val.card + 1 := by
    rw [mul_add] at h4
    omega
  rw [Finset.card_univ, Fintype.card_fin, h5, pow_add, pow_add, pow_one] at h3
  rw [show oddPlaces G.odd (a ∘ freeLabel p) = freeOdd p s from G.fields.free_odd a p, pow_add, pow_add, pow_one]
  have h6 := negOne_sq ((H + T - 1) * p.val.card)
  generalize (-1 : ℂ) ^ ((H + T - 1) * p.val.card) = x at *
  generalize (-1 : ℂ) ^ (freeOdd p s).card = f at *
  generalize (-1 : ℂ) ^ s.card = y at *
  generalize (-1 : ℂ) ^ ∑ v, t v = z at *
  generalize (-1 : ℂ) ^ count s w (Fin.last n) = c at *
  generalize (-1 : ℂ) ^ ∑ v : Fin n, count s w v.castSucc = u at *
  linear_combination -(f * z) * h6 - x * z * h1 + x * z * h2 + x * c * h3 - c * h6

/-! ## Coefficients -/

section Coefficients

variable (P₀ : Parameters R)

/-- The sign of the parity of the coefficients. -/
abbrev coeffSign : Boundary A R →ₗ[ℂ] Boundary A R := (Boundary.parity P₀).toLinearMap

theorem coeffSign_coeffSign (c : Boundary A R) : coeffSign P₀ (coeffSign P₀ c) = c := Boundary.parity_parity P₀ c

variable {odd : ι → Bool} {P₀}

/-- The multiplication from the right by an element with a parity. -/
theorem rightMul_eq_map {k : ℕ} {y : Words odd H} (hy : Hom (letterOdd odd H) k y)
    (m : Words odd H ⊗[ℂ] Boundary A R) :
    rightMul (coeffSign P₀) y m = (LinearMap.mulRight ℂ y).rTensor _ ((coeffSign P₀ ^ k).lTensor _ m) := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => simp only [map_add, h, h']
  | tmul x c => exact rightMul_tmul (coeffSign_coeffSign P₀) hy x c

theorem coeffSign_pow {d : ℕ} {m : Words odd H ⊗[ℂ] Boundary A R}
    (hm : (coeffSign P₀).lTensor _ m = (-1 : ℂ) ^ d • m) (k : ℕ) :
    (coeffSign P₀ ^ k).lTensor _ m = (-1 : ℂ) ^ (d * k) • m := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero, pow_zero, one_smul]
    exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) m
  | succ k ih => rw [pow_succ, LinearMap.lTensor_mul, mul_apply_eq_comp, hm, map_smul, ih, smul_smul, ← pow_add,
      Nat.mul_succ, add_comm d]

theorem coeffSign_mulRight {d : ℕ} {C : Boundary A R} (hC : Boundary.parity P₀ C = (-1 : ℂ) ^ d • C)
    (m : Words odd H ⊗[ℂ] Boundary A R) : (coeffSign P₀).lTensor _ ((LinearMap.mulRight ℂ C).lTensor _ m) =
      (-1 : ℂ) ^ d • (LinearMap.mulRight ℂ C).lTensor _ ((coeffSign P₀).lTensor _ m) := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => simp only [map_add, h, h', smul_add]
  | tmul x c =>
    change x ⊗ₜ[ℂ] Boundary.parity P₀ (c * C) = _ • x ⊗ₜ[ℂ] (Boundary.parity P₀ c * C)
    rw [map_mul, hC, mul_smul_comm, tmul_smul]

/-- The parity of a word of the parity `k` with an even coefficient, times a coefficient of the parity `d`. -/
theorem totalTwist_coefficient {k d : ℕ} {x : Words odd H} (hx : Hom (letterOdd odd H) k x) {c C : Boundary A R}
    (hc : Boundary.parity P₀ c = c) (hC : Boundary.parity P₀ C = (-1 : ℂ) ^ d • C) :
    totalTwist (coeffSign P₀) ((LinearMap.mulRight ℂ C).lTensor _ (x ⊗ₜ[ℂ] c)) =
      (-1 : ℂ) ^ (k + d) • (LinearMap.mulRight ℂ C).lTensor _ (x ⊗ₜ[ℂ] c) := by
  have h1 := hx 1
  rw [one_mul] at h1
  change Strings.twist _ 1 x ⊗ₜ[ℂ] Boundary.parity P₀ (c * C) = _ • x ⊗ₜ[ℂ] (c * C)
  rw [h1, map_mul, hc, hC, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul, ← pow_add, add_comm]

end Coefficients

/-! ## The words at the last vertex -/

section Last

variable {P₀ : Parameters R} {G : PairingData ι H T} (ε : ℂ) {n N : ℕ} (w : Fin N → Fin n) (a : Fin N → ι)
  (τ : Perm (Fin N)) (P : Jets (Fin N) H) (d : ℕ) (C : Boundary A R)

variable (q G) in
/-- **The value for the letters `φ_(i 1), …, φ_(i k)` at the last vertex**, in genus zero. The coefficients at the other
vertices give the factor `C`, whose parity is `d`. The sign arises because `C` is moved to the right of the words at the
last vertex. -/
def lastValue {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) : Jets (Fin k) H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R :=
  (-1 : ℂ) ^ (d * (oddPlaces G.odd i).card) •
    ((LinearMap.mulRight ℂ C).lTensor _ ∘ₗ planarPart _ ∘ₗ lastSum q R G ε w a τ P i π)

theorem lastValue_apply {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    lastValue q G ε w a τ P d C i π Q = (-1 : ℂ) ^ (d * (oddPlaces G.odd i).card) •
      (LinearMap.mulRight ℂ C).lTensor _ (planarPart _ (lastSum q R G ε w a τ P i π Q)) := by
  rw [lastValue, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]

/-- The weights of the surfaces are even. -/
theorem planarPart_even {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    (coeffSign P₀).lTensor _ (planarPart _ (lastSum q R G ε w a τ P i π Q)) =
      planarPart _ (lastSum q R G ε w a τ P i π Q) := by
  rw [lastSum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gluedWords_apply, planarPart_tmul]
  exact congrArg (_ ⊗ₜ[ℂ] ·) ((Coeff.planar_parity P₀ _).trans (congrArg _ (parity_surface _ _ _ _ _ P₀)))

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) {a τ} (hτ : q.Closed a τ) {d} {C}
  (hC : Boundary.parity P₀ C = (-1 : ℂ) ^ d • C)

include hC in
/-- The factor of the coefficients in the multiplication from the right. -/
theorem rightMul_lastValue {k l : ℕ} {y : Words G.odd H} (hy : Hom (letterOdd G.odd H) l y) (i : Fin k → ι)
    (π : Perm (Fin k)) (Q : Jets (Fin k) H) : rightMul (coeffSign P₀) y (lastValue q G ε w a τ P d C i π Q) =
      (-1 : ℂ) ^ (d * l) • (LinearMap.mulRight ℂ y).rTensor _ (lastValue q G ε w a τ P d C i π Q) := by
  have h1 : (coeffSign P₀).lTensor _ (lastValue q G ε w a τ P d C i π Q) =
      (-1 : ℂ) ^ d • lastValue q G ε w a τ P d C i π Q := by
    rw [lastValue_apply, map_smul, coeffSign_mulRight hC, planarPart_even, smul_comm]
  rw [rightMul_eq_map hy, coeffSign_pow h1, map_smul]

/-- **The coefficients are in the ideal of the parameters**, if this holds for the factor `C`. -/
theorem lastValue_mem {C : Boundary A R} (h : C ∈ Boundary.ideal A P₀) {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k))
    (Q : Jets (Fin k) H) :
    lastValue q G ε w a τ P d C i π Q ∈ (Boundary.ideal A P₀).baseChange (Words G.odd H) := by
  rw [lastValue_apply]
  refine Submodule.smul_of_tower_mem _ _ ?_
  induction planarPart (Words G.odd H) (lastSum q R G ε w a τ P i π Q) using TensorProduct.inductionOn with
  | add m m' hm hm' => rw [map_add]; exact add_mem hm hm'
  | tmul x c => exact Submodule.tmul_mem_baseChange_of_mem _ (Boundary.mul_mem_ideal c h)

include hd hG hq hτ in
/-- **The words at the last vertex in another order.** -/
theorem lastValue_renumber {k k' : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (ρ : Fin k ≃ Fin k')
    (Q : Jets (Fin k) H) : lastValue q G ε w a τ P d C (i ∘ ρ.symm) (ρ.permCongr π)
      (MvPolynomial.rename (Prod.map ρ id) Q) =
        letterSign (oddPlaces G.odd i) ρ • lastValue q G ε w a τ P d C i π Q := by
  have h1 : (oddPlaces G.odd (i ∘ ρ.symm)).card = (oddPlaces G.odd i).card := by
    rw [card_oddPlaces, card_oddPlaces]
    exact ρ.symm.sum_comp fun s => (G.odd (i s)).toNat
  rw [lastValue_apply, lastValue_apply, lastSum_renumber ε w P hd hG hq hτ h, h1, map_smul, map_smul, smul_comm]

omit [Ring R] [Algebra ℂ R] in
/-- The number of odd letters at a vertex which is not the last one. -/
theorem count_append_left {k : ℕ} (i : Fin k → ι) (v : Fin n) :
    count (oddPlaces G.odd (Fin.append a i)) (appendOwner w k) v.castSucc = count (oddPlaces G.odd a) w v := by
  refine (Finset.card_bij (fun s _ => Fin.castAdd k s) (fun s hs => ?_) (fun s _ s' _ h => Fin.castAdd_injective _ _ h)
    fun s hs => ?_).symm
  · have h := (mem_oddPlaces_filter a w v s).mp hs
    exact (mem_oddPlaces_filter _ _ _ _).mpr (by simpa [appendOwner] using h)
  · have h := (mem_oddPlaces_filter _ _ _ _).mp hs
    induction s using Fin.addCases with
    | left s => exact ⟨s, (mem_oddPlaces_filter _ _ _ _).mpr (by simpa [appendOwner] using h), rfl⟩
    | right s => exact absurd ((Fin.append_right _ _ s).symm.trans h.2) (Fin.castSucc_lt_last v).ne'

omit [Ring R] [Algebra ℂ R] in
/-- The number of odd letters at the last vertex. -/
theorem count_append_right {k : ℕ} (i : Fin k → ι) :
    count (oddPlaces G.odd (Fin.append a i)) (appendOwner w k) (Fin.last n) = (oddPlaces G.odd i).card := by
  refine (Finset.card_bij (fun s _ => Fin.natAdd N s) (fun s hs => ?_) (fun s _ s' _ h => Fin.natAdd_injective _ _ h)
    fun s hs => ?_).symm
  · exact (mem_oddPlaces_filter _ _ _ _).mpr (by simpa [appendOwner, oddPlaces] using hs)
  · have h := (mem_oddPlaces_filter _ _ _ _).mp hs
    induction s using Fin.addCases with
    | right s => exact ⟨s, by simpa [appendOwner, oddPlaces] using h, rfl⟩
    | left s => exact absurd ((Fin.append_left _ _ s).symm.trans h.2) (Fin.castSucc_lt_last (w s)).ne

variable {t : Fin n → ℕ} (ht : ∀ v, (-1 : ℂ) ^ (count (oddPlaces G.odd a) w v + t v) = (-1) ^ (H + T))
  (hC' : Boundary.parity P₀ C = (-1 : ℂ) ^ (∑ v, t v) • C)

include hd ht hC' in
/-- **The parity**: the value is odd, together with its coefficients, relative to the letters at the last vertex. -/
theorem lastValue_parity {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    totalTwist (coeffSign P₀) (lastValue q G ε w a τ P (∑ v, t v) C i π Q) =
      (-1 : ℂ) ^ ((oddPlaces G.odd i).card + 1) • lastValue q G ε w a τ P (∑ v, t v) C i π Q := by
  rw [lastValue_apply, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  rw [lastSum_apply, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let b := Fin.append a i
  by_cases h0 : gluedWords q R G ε b (sideBySide τ π) p (appendPolynomial P k Q) = 0
  · rw [h0]
    simp only [map_zero, smul_zero]
  have h1 := (gluedWords_support q R ε _ h0).2
  have h2 : ∏ e ∈ p.val, G.fields.coeff b e ≠ 0 := fun h => h0 (by
    rw [gluedWords_apply, operatorJet_eq_zero ε h, LinearMap.zero_apply, map_zero, zero_tmul])
  have h3 := odd_remaining hd (t := t) (fun v => by rw [count_append_left]; exact ht v) h1 h2
  rw [count_append_right] at h3
  rw [gluedWords_apply, planarPart_tmul, ← h3]
  exact totalTwist_coefficient (traces_hom _ _ _)
    ((Coeff.planar_parity P₀ _).trans (congrArg _ (parity_surface _ _ _ _ _ P₀))) hC'

include hd hG hq hτ ht hC' in
/-- **The rule of Leibniz** for two products of closed words at the last vertex. -/
theorem lastValue_sideBySide (hn : 0 < n) (hw : ∀ s, w (τ s) = w s) {k₁ k₂ : ℕ} {i : Fin k₁ → ι} {j : Fin k₂ → ι}
    {σ : Perm (Fin k₁)} {π : Perm (Fin k₂)} (hσ : q.Closed i σ) (hπ : q.Closed j π) (Q₁ : Jets (Fin k₁) H)
    (Q₂ : Jets (Fin k₂) H) :
    lastValue q G ε w a τ P (∑ v, t v) C (Fin.append i j) (sideBySide σ π) (besideJets H Q₁ Q₂) =
      rightMul (coeffSign P₀) (traces G.odd H j π Q₂) (lastValue q G ε w a τ P (∑ v, t v) C i σ Q₁) +
        Strings.twist _ 1 (traces G.odd H i σ Q₁) • lastValue q G ε w a τ P (∑ v, t v) C j π Q₂ := by
  have h1 : Hom (letterOdd G.odd H) (oddPlaces G.odd i).card (traces G.odd H i σ Q₁) := traces_hom i σ Q₁
  have h2 : Hom (letterOdd G.odd H) (oddPlaces G.odd j).card (traces G.odd H j π Q₂) := traces_hom j π Q₂
  have h3 : (oddPlaces G.odd (Fin.append i j)).card = (oddPlaces G.odd i).card + (oddPlaces G.odd j).card := by
    rw [card_oddPlaces, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← card_oddPlaces, ← card_oddPlaces]
  -- the second product passes the first one and the coefficients
  have h5 := rightMul_eq (coeffSign_coeffSign P₀) h1 (lastValue_parity (q := q) ε w (τ := τ) P hd ht hC' j π Q₂)
  rw [rightMul_lastValue ε w P hC' h1] at h5
  have h6 := h1 1
  rw [one_mul] at h6
  rw [rightMul_lastValue ε w P hC' h2, h6, smul_assoc]
  rw [lastValue_apply] at h5 ⊢
  rw [lastValue_apply, lastValue_apply, planar_sideBySide ε w P hd hG hq hτ hσ hπ Q₁ Q₂ hn hw, map_add, smul_add, h3,
    map_smul, lTensor_rTensor, lTensor_rTensor, map_smul]
  rw [map_smul] at h5
  generalize (LinearMap.mulRight ℂ (traces G.odd H i σ Q₁)).rTensor _ ((LinearMap.mulRight ℂ C).lTensor _
    (planarPart _ (lastSum q R G ε w a τ P j π Q₂))) = x at *
  have h7 := congrArg ((-1 : ℂ) ^ ((oddPlaces G.odd i).card * ((oddPlaces G.odd j).card + 1)) • ·) h5
  simp only [smul_smul, ← pow_add] at h7
  rw [Even.neg_one_pow ⟨_, rfl⟩, one_smul] at h7
  rw [← h7]
  simp only [smul_smul, ← pow_add]
  generalize ∑ v, t v = e, (oddPlaces G.odd i).card = p₁, (oddPlaces G.odd j).card = p₂
  congr 2
  · rw [mul_add, add_comm]
  · exact Strings.sign_congr ⟨e * (p₁ + p₂) + p₁ * p₂ + p₁, by ring⟩

end Last

/-! ## Letters with derivatives -/

section Monomials

variable {k k₁ k₂ : ℕ}

/-- The monomial for the derivatives of some letters. -/
def letterMonomial (j : Fin k → Jet ι H) : Jets (Fin k) H :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x => (j x.1).2 x.2) 1

/-- The monomial for the letters in another order. -/
theorem letterMonomial_renumber {k' : ℕ} (j : Fin k → Jet ι H) (ρ : Fin k ≃ Fin k') :
    letterMonomial (j ∘ ρ.symm) = MvPolynomial.rename (Prod.map ρ id) (letterMonomial j) := by
  rw [letterMonomial, letterMonomial, MvPolynomial.rename_monomial]
  refine congrArg (fun p => MvPolynomial.monomial p 1) (Finsupp.ext fun x => ?_)
  obtain ⟨s, a⟩ := x
  obtain ⟨s, rfl⟩ := ρ.surjective s
  have hi : Function.Injective (Prod.map ρ (id : Fin H → Fin H)) := ρ.injective.prodMap Function.injective_id
  refine Eq.trans ?_ (Finsupp.mapDomain_apply_of_injective hi _ (s, a)).symm
  simp

/-- The monomial for two lists of letters side by side. -/
theorem letterMonomial_append (j₁ : Fin k₁ → Jet ι H) (j₂ : Fin k₂ → Jet ι H) :
    letterMonomial (Fin.append j₁ j₂) = besideJets H (letterMonomial j₁) (letterMonomial j₂) := by
  have h1 : Function.Injective (Prod.map (Fin.castAdd k₂ : Fin k₁ → _) (id : Fin H → Fin H)) :=
    (Fin.castAdd_injective k₁ k₂).prodMap Function.injective_id
  have h2 : Function.Injective (Prod.map (Fin.natAdd k₁ : Fin k₂ → _) (id : Fin H → Fin H)) :=
    (Fin.natAdd_injective k₂ k₁).prodMap Function.injective_id
  have h3 (s : Fin k₁) (t : Fin k₂) : Fin.castAdd k₂ s ≠ Fin.natAdd k₁ t := (castAdd_lt_natAdd s t).ne
  rw [besideJets, letterMonomial, letterMonomial, letterMonomial, MvPolynomial.rename_monomial,
    MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun p => MvPolynomial.monomial p 1) (Finsupp.ext fun x => ?_)
  obtain ⟨s, a⟩ := x
  rw [Finsupp.add_apply]
  induction s using Fin.addCases with
  | left s =>
    refine Eq.trans ?_ (congrArg₂ (· + ·) (Finsupp.mapDomain_apply_of_injective h1 _ (s, a)).symm
      (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm)
    · simp
    · rintro ⟨⟨t, b⟩, h⟩
      exact h3 s t (congrArg Prod.fst h).symm
  | right s =>
    refine Eq.trans ?_ (congrArg₂ (· + ·) (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm
      (Finsupp.mapDomain_apply_of_injective h2 _ (s, a)).symm)
    · simp
    · rintro ⟨⟨t, b⟩, h⟩
      exact h3 t s (congrArg Prod.fst h)

/-- The words along the cycles of a permutation in letters with derivatives. -/
theorem traces_letterMonomial {odd : ι → Bool} (j : Fin k → Jet ι H) (π : Perm (Fin k)) :
    traces odd H (fun s => (j s).1) π (letterMonomial j) = cycleProduct (letterOdd odd H) π fun s => [j s] := by
  rw [letterMonomial, traces_monomial, one_smul]
  rfl

end Monomials

/-! ## The derivation for given words at the other vertices -/

section Derivation

variable {P₀ : Parameters R} {G : PairingData ι H T} (ε : ℂ) {n N : ℕ} (w : Fin N → Fin n) {a : Fin N → ι}
  {τ : Perm (Fin N)} (P : Jets (Fin N) H) {C : Boundary A R} (hd : 0 < H + T) (hG : G.fields.Compatible)
  (hq : Opposite q G) (hτ : q.Closed a τ) {t : Fin n → ℕ}
  (ht : ∀ v, (-1 : ℂ) ^ (count (oddPlaces G.odd a) w v + t v) = (-1) ^ (H + T))
  (hC : Boundary.parity P₀ C = (-1 : ℂ) ^ (∑ v, t v) • C) (hn : 0 < n) (hw : ∀ s, w (τ s) = w s)

include hd hG hq hτ ht hC hn hw in
/-- **The value for the words at the last vertex is an odd derivation**, if the words at the other vertices are fixed.
Its coefficients are in the ideal of the parameters, if this holds for the factor `C`. -/
theorem exists_lastDerivation : ∃ D : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R,
    IsDerivation (coeffSign P₀) 1 D ∧
      (∀ {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)), q.Closed i π → ∀ Q,
        D (traces G.odd H i π Q) = lastValue q G ε w a τ P (∑ v, t v) C i π Q) ∧
        (C ∈ Boundary.ideal A P₀ → ∀ x, D x ∈ (Boundary.ideal A P₀).baseChange (Words G.odd H)) := by
  let F (k : ℕ) (j : Fin k → Jet ι H) (π : Perm (Fin k)) : Words G.odd H ⊗[ℂ] Boundary A R :=
    lastValue q G ε w a τ P (∑ v, t v) C (fun s => (j s).1) π (letterMonomial j)
  obtain ⟨D, h1, h2, h2'⟩ := exists_derivation (I := Jet ι H) (q := letterTypes q H) (odd := letterOdd G.odd H)
    (coeffSign_coeffSign P₀) 1 (F := F)
    (fun {k k'} j π ρ h => by
      refine Eq.trans ?_ (lastValue_renumber ε w P hd hG hq hτ (i := fun s => (j s).1) h ρ (letterMonomial j))
      rw [← letterMonomial_renumber]
      rfl)
    (fun {k} j π _ => by
      rw [← card_oddLetters]
      exact lastValue_parity ε w P hd ht hC _ π _)
    (fun {k₁ k₂} j₁ j₂ σ π hσ hπ => by
      have h := lastValue_sideBySide ε w P hd hG hq hτ ht hC hn hw (i := fun s => (j₁ s).1)
        (j := fun s => (j₂ s).1) hσ hπ (letterMonomial j₁) (letterMonomial j₂)
      rw [traces_letterMonomial, traces_letterMonomial, ← letterMonomial_append] at h
      refine Eq.trans ?_ h
      refine congrArg (fun i => lastValue q G ε w a τ P (∑ v, t v) C i (sideBySide σ π) _) (funext fun s => ?_)
      induction s using Fin.addCases with
      | left s => rw [Fin.append_left, Fin.append_left]
      | right s => rw [Fin.append_right, Fin.append_right])
  refine ⟨D, h1, fun {k} i π h Q => ?_, fun hC x => h2' (Boundary.ideal A P₀)
    (fun c => Boundary.parity_mem_ideal) (fun _ _ _ => lastValue_mem ε w P hC _ _ _) x⟩
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, map_add, hQ, hQ']
  | monomial p c =>
    let j (s : Fin k) : Jet ι H := (i s, fun a => p (s, a))
    have h3 : MvPolynomial.monomial p c = c • letterMonomial j := by
      rw [letterMonomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      exact congrArg (fun p => MvPolynomial.monomial p c) (Finsupp.ext fun x => rfl)
    rw [h3, map_smul, map_smul, map_smul]
    refine congrArg (c • ·) ?_
    exact (congrArg D (traces_letterMonomial (odd := G.odd) j π)).trans (h2 j π h)

end Derivation

end HTProof.Uniform
end
