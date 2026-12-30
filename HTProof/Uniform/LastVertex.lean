module

public import HTProof.Uniform.AddedLetters
public import HTProof.Uniform.GenusParts
public import HTProof.Uniform.Spectators
public import HTProof.Uniform.VertexSlots

/-!
# The rule of Leibniz in genus zero

Layer F, for statement M4 (c) of `SPEC.md`, section 8. The letters at all vertices but the last one are fixed. The sum
over the matchings is a function of the words at the last vertex (`lastSum`). Only its part of genus zero is considered
here, the value at `ħ² = 0` (`planarPart`).

Let the words at the last vertex be a product of two products `X` and `Y` of closed words. In genus zero at most one
word of each vertex has letters in pairs, by M4 (b). The graph is connected, so the last vertex has letters in pairs. So
each matching which contributes contains letters of `X` or letters of `Y`, but not both (`unpaired_cases`). The
matchings without letters of `Y` give the sum for `X`, times `Y` (`sum_first`). The others give the sum for `Y`, times
`X`, with a sign (`sum_second`). This is the rule of Leibniz (`planar_sideBySide`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Subword (extend extend_injective extend_surjective extend_unused_new)
open Pairing.Operator.JetWord (appendOwner appendPolynomial)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## The coefficients at `ħ² = 0` -/

/-- **The value at `ħ² = 0`** of the polynomials in `ħ²` and the `ν_a`. -/
def Coeff.planar : Coeff A R →ₐ[ℂ] Boundary A R :=
  Algebra.TensorProduct.map (MvPolynomial.aeval fun o : Option A => o.elim 0 MvPolynomial.X) (AlgHom.id ℂ R)

/-- The value at `ħ² = 0` of `(ħ²)^k f(ν) r`. -/
theorem Coeff.planar_tmul (k : ℕ) (f : MvPolynomial A ℂ) (r : R) : Coeff.planar
    ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r : Coeff A R) = (0 ^ k * f) ⊗ₜ[ℂ] r := by
  rw [Coeff.planar, Algebra.TensorProduct.map_tmul, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
  refine congrArg (fun g : MvPolynomial A ℂ => (0 ^ k * g) ⊗ₜ[ℂ] r) ?_
  change MvPolynomial.aeval (MvPolynomial.X : A → MvPolynomial A ℂ) f = f
  exact MvPolynomial.aeval_X_left_apply f

/-- The coefficient of `(ħ²)^0` is the value at `ħ² = 0`. -/
theorem Coeff.genusParts_zero (c : Coeff A R) : Coeff.genusParts c 0 = Coeff.planar c := by
  refine LinearMap.congr_fun (f := (Finsupp.lapply 0).comp Coeff.genusParts.toLinearMap) (g := Coeff.planar.toLinearMap)
    (Coeff.ext_genus fun k f r => ?_) c
  let x : Coeff A R := (MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r
  change Coeff.genusParts x 0 = Coeff.planar x
  rw [Coeff.genusParts_tmul, Coeff.planar_tmul, Finsupp.single_apply]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [zero_pow h, zero_mul, zero_tmul]

/-- The value at `ħ² = 0` of an element with coefficients. -/
def planarPart (V : Type) [AddCommGroup V] [Module ℂ V] : V ⊗[ℂ] Coeff A R →ₗ[ℂ] V ⊗[ℂ] Boundary A R :=
  Coeff.planar.toLinearMap.lTensor V

theorem planarPart_tmul {V : Type} [AddCommGroup V] [Module ℂ V] (v : V) (c : Coeff A R) :
    planarPart V (v ⊗ₜ[ℂ] c) = v ⊗ₜ[ℂ] Coeff.planar c := rfl

theorem planarPart_rTensor {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (f : V →ₗ[ℂ] V') (z : V ⊗[ℂ] Coeff A R) : planarPart V' (f.rTensor _ z) = f.rTensor _ (planarPart V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c => rfl

/-- The coefficient of `(ħ²)^0` is the value at `ħ² = 0`, for elements with coefficients. -/
theorem genusExpansion_zero {V : Type} [AddCommGroup V] [Module ℂ V] (z : V ⊗[ℂ] Coeff A R) :
    genusExpansion z 0 = planarPart V z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add]
  | tmul v c => rw [genusExpansion_apply, Coeff.genusParts_zero, planarPart_tmul]

/-- **The parity** of the polynomials in the `ν_a`. The variables are even. -/
def Boundary.parity (P : Parameters R) : Boundary A R →ₐ[ℂ] Boundary A R :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) P.parity

theorem Coeff.planar_parity (P : Parameters R) (c : Coeff A R) :
    Boundary.parity P (Coeff.planar c) = Coeff.planar (Coeff.parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul f r => rfl

theorem Boundary.parity_parity (P : Parameters R) (c : Boundary A R) :
    Boundary.parity P (Boundary.parity P c) = c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul f r => exact congrArg (f ⊗ₜ[ℂ] ·) (P.invol r)

/-! ### The ideal of the parameters -/

section Ideal

variable (P : Parameters R)

variable (A) in
/-- **The polynomials in the `ν_a` whose coefficients are in the ideal** of the parameters. -/
def Boundary.ideal : Submodule ℂ (Boundary A R) :=
  LinearMap.range ((P.ideal.restrictScalars ℂ).subtype.lTensor (MvPolynomial A ℂ))

variable {P}

theorem Boundary.parity_mem_ideal {c : Boundary A R} (hc : c ∈ Boundary.ideal A P) :
    Boundary.parity P c ∈ Boundary.ideal A P := by
  obtain ⟨c, rfl⟩ := hc
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r => exact ⟨f ⊗ₜ ⟨P.parity r, P.stable _ r.2⟩, rfl⟩

theorem Boundary.mul_mem_ideal (c : Boundary A R) {b : Boundary A R} (hb : b ∈ Boundary.ideal A P) :
    c * b ∈ Boundary.ideal A P := by
  obtain ⟨b, rfl⟩ := hb
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | tmul g r =>
    induction c using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul]; exact add_mem hx hy
    | tmul f s =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact ⟨(f * g) ⊗ₜ ⟨s * r.1, P.ideal.mul_mem_left s r.2⟩, LinearMap.lTensor_tmul _ _ _ _⟩

theorem Coeff.planar_mem_ideal {c : Coeff A R} (hc : c ∈ Coeff.ideal A P) :
    Coeff.planar c ∈ Boundary.ideal A P := by
  obtain ⟨c, rfl⟩ := hc
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r => exact ⟨_ ⊗ₜ r, rfl⟩

end Ideal

/-! ## The matchings of genus zero -/

section Matching

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) (a : Fin l → ι)

theorem planar_surface (h : genus p σ ≠ 0) : Coeff.planar (surface p σ q a R) = 0 := by
  rw [surface, Coeff.planar, Algebra.TensorProduct.map_tmul, map_mul, map_pow, MvPolynomial.aeval_X]
  change (0 ^ genus p σ * _) ⊗ₜ[ℂ] _ = _
  rw [zero_pow h, zero_mul, zero_tmul]

variable {p σ a}

/-- The term of a matching is zero at `ħ² = 0` unless it has a Laman graph and the genus zero. -/
theorem planarPart_support {G : PairingData ι H T} {ε : ℂ} {P : Jets (Fin l) H}
    (h : planarPart _ (gluedWords q R G ε a σ p P) ≠ 0) :
    p.val.Nonempty ∧ (graph p).Laman H T ∧ genus p σ = 0 := by
  have h1 := gluedWords_support q R ε σ (P := P) fun h1 => h (by rw [h1, map_zero])
  refine ⟨h1.1, h1.2, ?_⟩
  by_contra h2
  exact h (by rw [gluedWords_apply, planarPart_tmul, planar_surface p σ a h2, tmul_zero])

/-- **In genus zero at most one word of the last vertex takes part.** Let `S` be the set of the letters of some of the
words. If the graph is a Laman graph and the genus is zero, either the letters in `S` at the last vertex or the other
letters at the last vertex have no partners, but not both. -/
theorem unpaired_cases (hn : 0 < n) (hd : 0 < H + T) (hσ : ∀ s, w (σ s) = w s) (hl : (graph p).Laman H T)
    (hp : p.val.Nonempty) (hg : genus p σ = 0) {S : Fin l → Prop} (hS : ∀ s, S (σ s) ↔ S s) :
    Xor (∀ s, S s → w s = Fin.last n → s ∈ unused p) (∀ s, ¬S s → w s = Fin.last n → s ∈ unused p) := by
  have h1 {s : Fin l} (h : s ∉ unused p) : ∃ e ∈ p.val, s ∈ ends e := by
    simpa [unused] using h
  -- the last vertex has an edge
  obtain ⟨e, he, i, hi, hw⟩ := exists_paired p (hl.connected hd (Finset.card_pos.mpr hp))
    (z := Fin.last n) (v := 0) (fun h => hn.ne' (congrArg Fin.val h))
  have h2 : i ∉ unused p := fun h => (Finset.mem_filter.mp h).2 e he hi
  -- the letters with partners are in one word
  have h3 : (∀ s, S s → w s = Fin.last n → s ∈ unused p) ∨ ∀ s, ¬S s → w s = Fin.last n → s ∈ unused p := by
    by_contra h
    push Not at h
    obtain ⟨⟨s, hs, hsw, hsu⟩, t, ht, htw, htu⟩ := h
    have h4 : activeWords p σ (Fin.last n) ≤ 1 := by
      have h5 := activeWords_le hσ hl (Fin.last n)
      rwa [hg] at h5
    have h5 := Finite.card_le_one_iff_subsingleton.mp h4
    have h6 := congrArg Subtype.val (h5.elim ⟨Quot.mk _ s, s, rfl, hsw, h1 hsu⟩ ⟨Quot.mk _ t, t, rfl, htw, h1 htu⟩)
    have h7 := congrArg (Quot.lift S fun x y hxy => by rw [hxy]; exact propext (hS x).symm) h6
    exact ht (h7.mp hs)
  refine h3.imp (fun h => ⟨h, fun h' => ?_⟩) fun h => ⟨h, fun h' => ?_⟩
  · by_cases hs : S i
    · exact h2 (h i hs hw)
    · exact h2 (h' i hs hw)
  · by_cases hs : S i
    · exact h2 (h' i hs hw)
    · exact h2 (h i hs hw)

end Matching

/-! ## The sum over the matchings as a function of the last vertex -/

section Sum

variable (G : PairingData ι H T) (ε : ℂ) {n N : ℕ} (w : Fin N → Fin n) (a : Fin N → ι) (τ : Perm (Fin N))
  (P : Jets (Fin N) H)

variable (q R) in
/-- The sum over the matchings as a function of the letters `φ_(i 1), …, φ_(i k)` at the last vertex, of the permutation
`π` which maps each of them to the next one of its word, and of their derivatives. The letters `φ_(a 1), …, φ_(a N)` at
the other vertices `w` are fixed. -/
def lastSum {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) : Jets (Fin k) H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  slotSum q R G ε (Fin.last n) (Fin.castSucc ∘ w) a τ P i π

theorem lastSum_apply {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (Q : Jets (Fin k) H) :
    lastSum q R G ε w a τ P i π Q = ∑ p : Matching (appendOwner w k),
      gluedWords q R G ε (Fin.append a i) (sideBySide τ π) p (appendPolynomial P k Q) := by
  rw [lastSum, slotSum, LinearMap.comp_apply, gluedSum, LinearMap.sum_apply]
  rfl

variable {G τ a} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hτ : q.Closed a τ)

/-- The sign of Koszul for another order of the letters at the last vertex. -/
theorem sign_last {k k' : ℕ} (i : Fin k → ι) (ρ : Fin k ≃ Fin k') :
    ∏ v, letterSign ((oddPlaces G.odd (Fin.append a i)).filter fun s => appendOwner w k s = v) (renumberSecond N ρ) =
      letterSign (oddPlaces G.odd i) ρ := sign_slot (v := Fin.last n) (w := Fin.castSucc ∘ w) i ρ

include hd hG hq hτ in
/-- **The words at the last vertex in another order.** -/
theorem lastSum_renumber {k k' : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (ρ : Fin k ≃ Fin k')
    (Q : Jets (Fin k) H) : lastSum q R G ε w a τ P (i ∘ ρ.symm) (ρ.permCongr π)
      (MvPolynomial.rename (Prod.map ρ id) Q) = letterSign (oddPlaces G.odd i) ρ • lastSum q R G ε w a τ P i π Q :=
  slotSum_renumber ε P hd hG hq hτ h ρ Q

/-! ### Two products of words at the last vertex -/

variable {k₁ k₂ : ℕ} {i : Fin k₁ → ι} {j : Fin k₂ → ι} {σ : Perm (Fin k₁)} {π : Perm (Fin k₂)} (hσ : q.Closed i σ)
  (hπ : q.Closed j π) (Q₁ : Jets (Fin k₁) H) (Q₂ : Jets (Fin k₂) H)

variable (H) in
/-- The polynomials in the derivatives for two lists of letters. -/
def besideJets {k₁ k₂ : ℕ} (Q₁ : Jets (Fin k₁) H) (Q₂ : Jets (Fin k₂) H) : Jets (Fin (k₁ + k₂)) H :=
  MvPolynomial.rename (Prod.map (Fin.castAdd k₂) id) Q₁ * MvPolynomial.rename (Prod.map (Fin.natAdd k₁) id) Q₂

include hq hτ hσ in
/-- **The matchings which do not contain letters of the second product** give the sum for the first product, times the
second one. -/
theorem sum_first : ∑ p : Matching (appendOwner w (k₁ + k₂)),
    (if ∀ t : Fin k₂, Fin.natAdd N (Fin.natAdd k₁ t) ∈ unused p then
      gluedWords q R G ε (Fin.append a (Fin.append i j)) (sideBySide τ (sideBySide σ π)) p
        (appendPolynomial P (k₁ + k₂) (besideJets H Q₁ Q₂)) else 0) =
      (LinearMap.mulRight ℂ (traces G.odd H j π Q₂)).rTensor _ (lastSum q R G ε w a τ P i σ Q₁) := by
  let W := appendOwner w (k₁ + k₂)
  let e : Fin (N + k₁) ↪o Fin (N + (k₁ + k₂)) := Fin.castLEOrderEmb (by omega)
  let r : Fin k₂ ↪o Fin (N + (k₁ + k₂)) := (Fin.natAddOrderEmb k₁).trans (Fin.natAddOrderEmb N)
  have he1 (s : Fin N) : e (Fin.castAdd k₁ s) = Fin.castAdd (k₁ + k₂) s := Fin.ext rfl
  have he2 (s : Fin k₁) : e (Fin.natAdd N s) = Fin.natAdd N (Fin.castAdd k₂ s) := Fin.ext rfl
  have hr (t : Fin k₂) : r t = Fin.natAdd N (Fin.natAdd k₁ t) := rfl
  have hA : Added W e r := by
    refine ⟨fun x y => ?_, fun s => ?_, fun y => ?_⟩
    · exact Fin.lt_def.mpr (by simp [e, r]; omega)
    · induction s using Fin.addCases with
      | left s => exact .inl ⟨_, he1 s⟩
      | right s =>
        induction s using Fin.addCases with
        | left s => exact .inl ⟨_, he2 s⟩
        | right s => exact .inr ⟨s, rfl⟩
    · rw [hr]
      exact Fin.append_right _ _ _
  have hW : W ∘ e = appendOwner w k₁ := funext fun s => by
    induction s using Fin.addCases with
    | left s => rw [Function.comp_apply, he1]; simp [W, appendOwner]
    | right s => rw [Function.comp_apply, he2]; simp [W, appendOwner]
  have ha1 : Fin.append a (Fin.append i j) ∘ e = Fin.append a i := funext fun s => by
    induction s using Fin.addCases with
    | left s => rw [Function.comp_apply, he1]; simp
    | right s => rw [Function.comp_apply, he2]; simp
  have ha2 : Fin.append a (Fin.append i j) ∘ r = j := funext fun s => by
    rw [Function.comp_apply, hr]
    simp
  have h1 (s) : sideBySide τ (sideBySide σ π) (e s) = e (sideBySide τ σ s) := by
    induction s using Fin.addCases with
    | left s => rw [he1, sideBySide_left, sideBySide_left, he1]
    | right s => rw [he2, sideBySide_right, sideBySide_right, sideBySide_left, he2]
  have h2 (s) : sideBySide τ (sideBySide σ π) (r s) = r (π s) := by
    rw [hr, sideBySide_right, sideBySide_right, hr]
  have hP : appendPolynomial P (k₁ + k₂) (besideJets H Q₁ Q₂) =
      MvPolynomial.rename (Prod.map e id) (appendPolynomial P k₁ Q₁) * MvPolynomial.rename (Prod.map r id) Q₂ := by
    change MvPolynomial.rename _ P * MvPolynomial.rename _ (MvPolynomial.rename _ Q₁ * MvPolynomial.rename _ Q₂) =
      MvPolynomial.rename _ (MvPolynomial.rename _ P * MvPolynomial.rename _ Q₁) * _
    simp only [map_mul, MvPolynomial.rename_rename, mul_assoc]
    have h4 : ((Prod.map (Fin.castAdd (k₁ + k₂)) id : Fin N × Fin H → _)) =
        Prod.map e id ∘ Prod.map (Fin.castAdd k₁) id := funext fun x => Prod.ext (he1 x.1).symm rfl
    have h5 : (Prod.map (Fin.natAdd N) id ∘ Prod.map (Fin.castAdd k₂) id : Fin k₁ × Fin H → _) =
        Prod.map e id ∘ Prod.map (Fin.natAdd N) id := funext fun x => Prod.ext (he2 x.1).symm rfl
    rw [← h4, ← h5]
    rfl
  have h3 : q.Closed (Fin.append a (Fin.append i j) ∘ e) (sideBySide τ σ) := by
    rw [ha1]
    exact closed_append hτ hσ
  refine (Fintype.sum_of_injective (extend e) (extend_injective e)
    (fun p => (LinearMap.mulRight ℂ (traces G.odd H j π Q₂)).rTensor _
      (gluedWords q R G ε (Fin.append a (Fin.append i j) ∘ e) (sideBySide τ σ) p (appendPolynomial P k₁ Q₁))) _
        (fun p hp => ite_eq_right fun h => hp ?_) fun p => ?_).symm.trans ?_
  · refine extend_surjective e p fun f hf s hs => (hA.cover s).resolve_right ?_
    rintro ⟨t, rfl⟩
    exact (Finset.mem_filter.mp (h t)).2 f hf hs
  · refine Eq.trans ?_ (ite_eq_left fun t => hA.mem_unused p t).symm
    rw [hP, hA.gluedWords_extend p h1 h2 hq ε h3, ha2]
  · rw [← map_sum, lastSum_apply, ← hW, ← ha1]

/-- The sign of Koszul for the exchange of two lists of letters. -/
theorem letterSign_exchange (i : Fin k₁ → ι) (j : Fin k₂ → ι) :
    letterSign (oddPlaces G.odd (Fin.append i j)) (finAddFlip : Fin (k₁ + k₂) ≃ Fin (k₂ + k₁)) =
      (-1) ^ ((oddPlaces G.odd i).card * (oddPlaces G.odd j).card) := by
  rw [letterSign_flip]
  refine congrArg₂ (fun x y => (-1 : ℂ) ^ (x * y)) (congrArg Finset.card (Finset.ext fun s => ?_))
    (congrArg Finset.card (Finset.ext fun s => ?_))
  · rw [Finset.mem_filter, oddPlaces, oddPlaces, Finset.mem_filter, Finset.mem_filter, Fin.append_left]
    simp
  · rw [Finset.mem_filter, oddPlaces, oddPlaces, Finset.mem_filter, Finset.mem_filter, Fin.append_right]
    simp

include hd hG hq hτ hσ hπ in
/-- **The matchings which do not contain letters of the first product** give the sum for the second product, times the
first one, with the sign of Koszul for the exchange of the two. -/
theorem sum_second : ∑ p : Matching (appendOwner w (k₁ + k₂)),
    (if ∀ t : Fin k₁, Fin.natAdd N (Fin.castAdd k₂ t) ∈ unused p then
      gluedWords q R G ε (Fin.append a (Fin.append i j)) (sideBySide τ (sideBySide σ π)) p
        (appendPolynomial P (k₁ + k₂) (besideJets H Q₁ Q₂)) else 0) =
      (-1 : ℂ) ^ ((oddPlaces G.odd i).card * (oddPlaces G.odd j).card) •
        (LinearMap.mulRight ℂ (traces G.odd H i σ Q₁)).rTensor _ (lastSum q R G ε w a τ P j π Q₂) := by
  let ρ : Fin (k₁ + k₂) ≃ Fin (k₂ + k₁) := finAddFlip
  obtain ⟨M, h1, h2⟩ := exists_matchings (q := q) R (renumberSecond N ρ) (w := appendOwner w (k₁ + k₂))
    (w' := appendOwner w (k₂ + k₁)) (fun s => by
      induction s using Fin.addCases with
      | left s => rw [renumberSecond_left, appendOwner, appendOwner, Fin.append_left, Fin.append_left]
      | right s => rw [renumberSecond_right, appendOwner, appendOwner, Fin.append_right, Fin.append_right])
    ε hd hG hq (closed_append hτ (closed_append hσ hπ))
  have h3 : MvPolynomial.rename (Prod.map ρ id) (besideJets H Q₁ Q₂) = besideJets H Q₂ Q₁ := by
    rw [besideJets, besideJets, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename, mul_comm]
    refine congrArg₂ (· * ·) (congrArg (fun f => MvPolynomial.rename f Q₂) (funext fun x => Prod.ext ?_ rfl))
      (congrArg (fun f => MvPolynomial.rename f Q₁) (funext fun x => Prod.ext ?_ rfl))
    · exact finAddFlip_apply_natAdd _ _
    · exact finAddFlip_apply_castAdd _ _
  rw [← sum_first ε w P hq hτ hπ Q₂ Q₁ (π := σ), Finset.smul_sum, ← M.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h4 := h2 p (appendPolynomial P (k₁ + k₂) (besideJets H Q₁ Q₂))
  rw [sign_last w (a := a) (Fin.append i j) ρ, letterSign_exchange, append_renumberSecond, renumberSecond_sideBySide,
    rename_append, h3, append_flip, flip_sideBySide] at h4
  have h5 : (∀ t : Fin k₁, Fin.natAdd N (Fin.natAdd k₂ t) ∈ unused (M p)) ↔
      ∀ t : Fin k₁, Fin.natAdd N (Fin.castAdd k₂ t) ∈ unused p := forall_congr' fun t => by
    rw [← h1, renumberSecond_right, show ρ (Fin.castAdd k₂ t) = Fin.natAdd k₂ t from finAddFlip_apply_castAdd _ _]
  by_cases h6 : ∀ t : Fin k₁, Fin.natAdd N (Fin.castAdd k₂ t) ∈ unused p
  · rw [ite_eq_left h6, ite_eq_left (h5.mpr h6), h4, smul_smul, negOne_sq, one_smul]
  · rw [ite_eq_right h6, ite_eq_right (mt h5.mp h6), smul_zero]

include hd hG hq hτ hσ hπ in
/-- **The rule of Leibniz in genus zero.** The sum for a product of two products of closed words is the sum for the
first one, times the second one, plus the sum for the second one, times the first one, with the sign of Koszul. -/
theorem planar_sideBySide (hn : 0 < n) (hw : ∀ s, w (τ s) = w s) :
    planarPart _ (lastSum q R G ε w a τ P (Fin.append i j) (sideBySide σ π) (besideJets H Q₁ Q₂)) =
      (LinearMap.mulRight ℂ (traces G.odd H j π Q₂)).rTensor _ (planarPart _ (lastSum q R G ε w a τ P i σ Q₁)) +
        (-1 : ℂ) ^ ((oddPlaces G.odd i).card * (oddPlaces G.odd j).card) •
          (LinearMap.mulRight ℂ (traces G.odd H i σ Q₁)).rTensor _
            (planarPart _ (lastSum q R G ε w a τ P j π Q₂)) := by
  rw [← planarPart_rTensor, ← planarPart_rTensor, ← map_smul, ← sum_first ε w P hq hτ hσ Q₁ Q₂,
    ← sum_second ε w P hd hG hq hτ hσ hπ Q₁ Q₂, lastSum_apply, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  let X := gluedWords q R G ε (Fin.append a (Fin.append i j)) (sideBySide τ (sideBySide σ π)) p
    (appendPolynomial P (k₁ + k₂) (besideJets H Q₁ Q₂))
  by_cases h0 : planarPart _ X = 0
  · change planarPart _ X = planarPart _ (if _ then X else 0) + planarPart _ (if _ then X else 0)
    split_ifs <;> simp only [h0, map_zero, add_zero]
  obtain ⟨h1, h1', h2⟩ := planarPart_support h0
  let S (s : Fin (N + (k₁ + k₂))) : Prop := ∃ t : Fin k₂, Fin.natAdd N (Fin.natAdd k₁ t) = s
  have h3 (s : Fin N) : ¬S (Fin.castAdd _ s) := fun ⟨t, ht⟩ => (castAdd_lt_natAdd s (Fin.natAdd k₁ t)).ne' ht
  have h4 (s : Fin k₁) : ¬S (Fin.natAdd N (Fin.castAdd _ s)) := fun ⟨t, ht⟩ =>
    (natAdd_lt_natAdd.mpr (castAdd_lt_natAdd s t)).ne' ht
  have h5 (s : Fin k₂) : S (Fin.natAdd N (Fin.natAdd _ s)) := ⟨s, rfl⟩
  have h6 (s) : S (sideBySide τ (sideBySide σ π) s) ↔ S s := by
    induction s using Fin.addCases with
    | left s => rw [sideBySide_left]; exact iff_of_false (h3 _) (h3 _)
    | right s =>
      induction s using Fin.addCases with
      | left s => rw [sideBySide_right, sideBySide_left]; exact iff_of_false (h4 _) (h4 _)
      | right s => rw [sideBySide_right, sideBySide_right]; exact iff_of_true (h5 _) (h5 _)
  have h7 (s) : appendOwner w (k₁ + k₂) (sideBySide τ (sideBySide σ π) s) = appendOwner w (k₁ + k₂) s := by
    induction s using Fin.addCases with
    | left s => rw [sideBySide_left, appendOwner, Fin.append_left, Fin.append_left, Function.comp_apply, hw]; rfl
    | right s => rw [sideBySide_right, appendOwner, Fin.append_right, Fin.append_right]
  have h8 (s : Fin (k₁ + k₂)) : appendOwner w (k₁ + k₂) (Fin.natAdd N s) = Fin.last n := Fin.append_right _ _ _
  have h9 : (∀ s, S s → appendOwner w (k₁ + k₂) s = Fin.last n → s ∈ unused p) ↔
      ∀ t : Fin k₂, Fin.natAdd N (Fin.natAdd k₁ t) ∈ unused p :=
    ⟨fun h t => h _ (h5 t) (h8 _), fun h s ⟨t, ht⟩ _ => ht ▸ h t⟩
  have h10 : (∀ s, ¬S s → appendOwner w (k₁ + k₂) s = Fin.last n → s ∈ unused p) ↔
      ∀ t : Fin k₁, Fin.natAdd N (Fin.castAdd k₂ t) ∈ unused p := by
    refine ⟨fun h t => h _ (h4 t) (h8 _), fun h s hs hs' => ?_⟩
    induction s using Fin.addCases with
    | left s =>
      rw [appendOwner, Fin.append_left] at hs'
      exact absurd hs' (Fin.castSucc_lt_last _).ne
    | right s =>
      induction s using Fin.addCases with
      | left s => exact h s
      | right s => exact absurd (h5 s) hs
  have h11 := unpaired_cases hn hd h7 h1' h1 h2 h6
  rw [h9, h10] at h11
  rcases h11 with ⟨h12, h13⟩ | ⟨h12, h13⟩
  · rw [ite_eq_left h12, ite_eq_right h13, map_zero, add_zero]
  · rw [ite_eq_right h13, ite_eq_left h12, map_zero, zero_add]

end Sum

end HTProof.Uniform
end
