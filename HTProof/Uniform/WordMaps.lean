module

public import HTProof.Uniform.Faithful

/-!
# Linear maps on the interactions in words

Layer F, for statement M4 (c) of `SPEC.md`, section 8. Products of closed words are given by letters
`φ_(i 1), …, φ_(i k)`, a permutation `π` and a polynomial in the derivatives of the letters. Let `F i π` be a linear
function of the polynomial, with values in a vector space `M`. By `exists_classMap` this is a linear map on the
interactions in words, if `F` changes by the sign of Koszul when the letters are written in another order, and vanishes
on total derivatives.

For the proof one has to show that a linear relation between products of words holds also for the values of `F`. By
`TraceWord.exists_coefficient` the coefficient of given letters with a permutation is a linear function of the
interaction. So all coefficients in the relation are zero, and they determine the sum of the values of `F`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {H k : ℕ}

/-- **The coefficient of given letters** with a permutation is a linear function of the interaction. -/
theorem TraceWord.exists_coefficient {a : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed a π) :
    ∃ c : Classes odd H →ₗ[ℂ] JetClass k H, ∀ X : TraceWord q H, c (X.class' odd) = X.coefficient odd a π := by
  -- the entries of matrices with one index for each letter
  let G : PairingData ι H 0 := ⟨odd, fun _ _ => 0, fun _ _ h => absurd rfl h⟩
  let τ : Fin k → A := q.src ∘ a
  let F := G.matrices q τ
  let e : Names q τ odd F.odd := Names.self G
  let r : Typed τ (q.src ∘ a) := ⟨id, fun _ => rfl⟩
  let b := e.name ∘ entries h r
  refine ⟨(TensorProduct.rid ℂ _).toLinearMap ∘ₗ (Uniform.coefficient b F).rTensor ℂ ∘ₗ classValue F e (1 : ℂ),
    fun X => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TraceWord.class', classValue_traces F e _ X.closed, map_sum, map_sum,
    ← sum_coefficient F e X h r Function.injective_id]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_pow]
  exact one_smul ℂ _

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  (F : ∀ k : ℕ, (Fin k → ι) → Perm (Fin k) → Jets (Fin k) H →ₗ[ℂ] M)
  (h1 : ∀ {k k' : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (ρ : Fin k ≃ Fin k') (P : Jets (Fin k) H), q.Closed i π →
    F k' (i ∘ ρ.symm) (ρ.permCongr π) (MvPolynomial.rename (Prod.map ρ id) P) =
      letterSign (oddPlaces odd i) ρ • F k i π P)
  (h2 : ∀ {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (a : Fin H) (P : Jets (Fin k) H), q.Closed i π →
    F k i π (total a * P) = 0)

include h2 in
/-- The function of the class of a polynomial modulo total derivatives. -/
theorem exists_class {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) :
    ∃ c : JetClass k H →ₗ[ℂ] M, ∀ P, c (jetClass k H P) = F k i π P := by
  refine ⟨((totals (Fin k) H).restrictScalars ℂ).liftQ (F k i π) fun P hP => ?_, fun P => rfl⟩
  suffices h3 : ∀ Q, F k i π (P * Q) = 0 by simpa using h3 1
  change P ∈ Submodule.span (Jets (Fin k) H) (Set.range total) at hP
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨a, rfl⟩ := h
    exact fun Q => h2 i π a Q ‹_›
  | zero => intro Q; rw [zero_mul, map_zero]
  | add x y _ _ hx hy => intro Q; rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ hx => intro Q; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact hx _

include h1 h2 in
/-- **The coefficients determine the sum of the values of `F`.** -/
theorem sum_eq_zero_of_coefficients {B : Type} [Fintype B] (X : B → TraceWord q H) (z : B → ℂ)
    (h : ∀ (k : ℕ) (a : Fin k → ι) (π : Perm (Fin k)), q.Closed a π → ∑ b, z b • (X b).coefficient odd a π = 0) :
    ∑ b, z b • F (X b).len (X b).label (X b).next (tensorJets (X b).jet) = 0 := by
  let V (b : B) : M := F (X b).len (X b).label (X b).next (tensorJets (X b).jet)
  -- the letters of all words with all numberings by `Fin k`
  let D (k : ℕ) := Σ b, (Fin (X b).len ≃ Fin k)
  let key (k : ℕ) (x : D k) : (Fin k → ι) × Perm (Fin k) := ((X x.1).label ∘ x.2.symm, x.2.permCongr (X x.1).next)
  have hc (k : ℕ) (x : D k) : q.Closed (key k x).1 (key k x).2 := fun s => by
    change q.tgt ((X x.1).label (x.2.symm s)) = q.src ((X x.1).label (x.2.symm (x.2.permCongr _ s)))
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (X x.1).closed _
  have h3 (k : ℕ) : ∑ x : D k, z x.1 • V x.1 = 0 := by
    let K := Finset.univ.image (key k)
    rw [← Finset.sum_fiberwise_of_maps_to (t := K) (g := key k) fun x _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ x)]
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp hy
    have hy' : q.Closed y.1 y.2 := hx₀ ▸ hc k x₀
    obtain ⟨c, hF⟩ := exists_class F h2 hy'
    let v (x : D k) : JetClass k H :=
      letterSign (oddPlaces odd (X x.1).label) x.2 • renumber x.2 (tensorJets (X x.1).jet)
    have h4 : ∀ x ∈ Finset.univ.filter fun x => key k x = y, z x.1 • V x.1 = c (z x.1 • v x) := by
      intro x hx
      have h5 := h1 (X x.1).label (X x.1).next x.2 (tensorJets (X x.1).jet) (X x.1).closed
      rw [map_smul, map_smul, show c (renumber x.2 (tensorJets (X x.1).jet)) = _ from hF _]
      rw [show y = key k x from (Finset.mem_filter.mp hx).2.symm]
      refine congrArg (z x.1 • ·) (Eq.trans ?_ (congrArg (_ • ·) h5).symm)
      rw [smul_smul, letterSign_sq, one_smul]
    rw [Finset.sum_congr rfl h4, ← map_sum, Finset.sum_filter, Fintype.sum_sigma]
    refine Eq.trans (congrArg c ?_) (map_zero c)
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (h k y.1 y.2 hy')
    rw [TraceWord.coefficient, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h5 : key k ⟨b, ρ⟩ = y ↔ (X b).label = y.1 ∘ ρ ∧ ρ.permCongr (X b).next = y.2 := by
      rw [Prod.ext_iff]
      refine and_congr_left fun _ => ⟨fun h6 => ?_, fun h6 => ?_⟩
      · rw [← h6]
        funext s
        exact (congrArg (X b).label (ρ.symm_apply_apply s)).symm
      · change (X b).label ∘ ρ.symm = _
        rw [h6]
        funext s
        exact congrArg y.1 (ρ.apply_symm_apply s)
    by_cases h6 : key k ⟨b, ρ⟩ = y
    · rw [ite_eq_left h6, ite_eq_left (h5.mp h6)]
    · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.mpr h7), smul_zero]
  -- every product of words with `k` letters occurs `k!` times
  let K := Finset.univ.image fun b => (X b).len
  have h4 : ∑ b, z b • V b = ∑ k ∈ K, ((Nat.factorial k : ℂ)⁻¹) • ∑ x : D k, z x.1 • V x.1 := by
    simp only [D, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))]
    · rw [Fintype.card_equiv (Equiv.refl _), Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    · intro k _ hk
      have h5 : IsEmpty (Fin (X b).len ≃ Fin k) := ⟨fun ρ => hk (Fin.equiv_iff_eq.mp ⟨ρ⟩).symm⟩
      rw [Fintype.card_eq_zero, zero_smul, smul_zero]
  refine h4.trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [h3, smul_zero]

include h1 h2 in
/-- **A linear map on the interactions in words** from its values on letters with a permutation. Let `F i π` be a linear
function of the polynomial in the derivatives of the letters, which changes by the sign of Koszul if the letters are
written in another order, and vanishes on total derivatives. All this is needed for closed words only. Then the value of
`F` for a product of closed words depends linearly on the interaction. -/
theorem exists_classMap : ∃ L : Classes odd H →ₗ[ℂ] M, ∀ X : TraceWord q H,
    L (X.class' odd) = F X.len X.label X.next (tensorJets X.jet) := by
  let Φ : (TraceWord q H →₀ ℂ) →ₗ[ℂ] Classes odd H := Finsupp.linearCombination ℂ fun X => X.class' odd
  let Ψ : (TraceWord q H →₀ ℂ) →ₗ[ℂ] M := Finsupp.linearCombination ℂ fun X => F X.len X.label X.next (tensorJets X.jet)
  have h3 : LinearMap.ker Φ ≤ LinearMap.ker Ψ := fun z hz => by
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at hz ⊢
    refine sum_eq_zero_of_coefficients F h1 h2 (fun X : z.support => X.1) (fun X => z X.1) fun k a π h => ?_
    obtain ⟨c, hc⟩ := TraceWord.exists_coefficient (odd := odd) h
    have h4 := congrArg c hz
    rw [map_sum, map_zero] at h4
    simpa only [map_smul, hc] using h4
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((LinearMap.ker Φ).liftQ Ψ h3 ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap)
  refine ⟨L, fun X => ?_⟩
  have h4 (z) : L (Φ z) = Ψ z := by
    have h5 := LinearMap.congr_fun hL (Φ.rangeRestrict z)
    refine h5.trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine (congrArg _ ((LinearEquiv.symm_apply_eq _).mpr ?_)).trans ((LinearMap.ker Φ).liftQ_apply Ψ z)
    rfl
  have h5 := h4 (Finsupp.single X 1)
  rwa [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h5

end HTProof.Uniform
end
