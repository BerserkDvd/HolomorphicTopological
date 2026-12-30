module

public import HTProof.Uniform.Couplings
public import HTProof.Uniform.LetterCoefficients

/-!
# The values determine an interaction in words

Layer F, for statement M5 of `SPEC.md`, section 8. If the values of a sum of products of closed words with
coefficients in the polynomials in `ħ²` and the `ν_a` are zero, for all finite sets of indices and all complex
`ħ ≠ 0`, the sum is zero modulo total derivatives (`TraceFamily.sum_eq_zero`, `eq_zero_of_values`).

For the proof let `φ_(a 1), …, φ_(a k)` be letters and `π` a permutation of them. Take `k` different indices
`r 1, …, r k` and more indices of any types. In the value of a product of words the coefficient of the entries
`(φ_(a s))_(r s, r (π s))` is the sum over the ways to identify the letters of the words with these letters such that
the next letter is the one given by `π` (`sum_coefficient`), because the indices `r s` are different. So all these
coefficients in the interaction are zero, and they determine it (`TraceFamily.sum_eq_zero_of_coefficients`). The
numbers of indices are arbitrary, if they are large enough, so the powers of `ħ²` and the `ν_a` are separated as well.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν R : Type} [Ring R] [Algebra ℂ R] {odd : ι → Bool} {q : Types ι A} {H T k : ℕ}

variable (odd) in
/-- The coefficient of the letters `φ_(a 1), …, φ_(a k)` with the next letters given by `π` in a product of words. -/
def TraceWord.coefficient (X : TraceWord q H) (a : Fin k → ι) (π : Perm (Fin k)) : JetClass k H :=
  ∑ ρ : Fin X.len ≃ Fin k, if X.label = a ∘ ρ ∧ ρ.permCongr X.next = π then
    letterSign (oddPlaces odd X.label) ρ • renumber ρ (tensorJets X.jet) else 0

/-- **The coefficient of entries** with given indices `r` for the letters. It is enough that the indices determine the
next letter: if the letters of the word are identified with the given ones and the indices of the next letters are
equal, the next letters are the same. -/
theorem sum_coefficient_of {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (X : TraceWord q H) {a : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed a π) (r : Typed τ (q.src ∘ a))
    (hr : ∀ ρ : Fin X.len ≃ Fin k, X.label = a ∘ ρ → (∀ t, r.1 (ρ (X.next (ρ.symm t))) = r.1 (π t)) →
      ∀ t, ρ (X.next (ρ.symm t)) = π t) :
    ∑ p : Typed τ (q.src ∘ X.label), coefficient (e.name ∘ entries h r) F (F.wordClass (X.entry e p)) =
      X.coefficient odd a π := by
  have h0 (p : Typed τ (q.src ∘ X.label)) : coefficient (e.name ∘ entries h r) F (F.wordClass (X.entry e p)) =
      ∑ ρ : Fin X.len ≃ Fin k, if (X.entry e p).label = (e.name ∘ entries h r) ∘ ρ then
        letterSign (oddPlaces F.odd (X.entry e p).label) ρ • renumber ρ (tensorJets X.jet) else 0 :=
    (coefficient_word _ _ _).trans (Finset.sum_congr rfl fun ρ _ => if_congr Iff.rfl rfl rfl)
  rw [Finset.sum_congr rfl fun p _ => h0 p, Finset.sum_comm, TraceWord.coefficient]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 (p : Typed τ (q.src ∘ X.label)) : (X.entry e p).label = (e.name ∘ entries h r) ∘ ρ ↔
      (X.label = a ∘ ρ ∧ ρ.permCongr X.next = π) ∧ p.1 = r.1 ∘ ρ := by
    constructor
    · intro h2
      have h3 (s : Fin X.len) : (X.label s, p.1 s, p.1 (X.next s)) = (a (ρ s), r.1 (ρ s), r.1 (π (ρ s))) :=
        congrArg Subtype.val (e.injective (congrFun h2 s))
      have h4 : p.1 = r.1 ∘ ρ := funext fun s => congrArg (fun x : ι × I × I => x.2.1) (h3 s)
      have h6 : X.label = a ∘ ρ := funext fun s => congrArg Prod.fst (h3 s)
      refine ⟨⟨h6, Equiv.ext (hr ρ h6 fun t => ?_)⟩, h4⟩
      have h5 := congrArg (fun x : ι × I × I => x.2.2) (h3 (ρ.symm t))
      dsimp only at h5
      rw [h4, Equiv.apply_symm_apply] at h5
      exact h5
    · rintro ⟨⟨h2, h3⟩, h4⟩
      funext s
      refine congrArg e.name (Subtype.ext (Prod.ext (congrFun h2 s) (Prod.ext (congrFun h4 s) ?_)))
      refine (congrFun h4 (X.next s)).trans (congrArg r.1 ?_)
      rw [← h3]
      exact (congrArg ρ (congrArg X.next (ρ.symm_apply_apply s))).symm
  have h2 (p : Typed τ (q.src ∘ X.label)) : oddPlaces F.odd (X.entry e p).label = oddPlaces odd X.label :=
    Finset.filter_congr fun s _ => by
      rw [show F.odd ((X.entry e p).label s) = odd (X.label s) from e.odd_eq _]
  by_cases h3 : X.label = a ∘ ρ ∧ ρ.permCongr X.next = π
  · rw [ite_eq_left h3, Finset.sum_eq_single ⟨r.1 ∘ ρ, fun s => (r.2 (ρ s)).trans
    (congrArg q.src (congrFun h3.1 s)).symm⟩]
    · exact (ite_eq_left ((h1 _).mpr ⟨h3, rfl⟩)).trans
        (congrArg (fun s => letterSign s ρ • renumber ρ (tensorJets X.jet)) (h2 _))
    · intro p _ hp
      exact ite_eq_right fun h4 => hp (Subtype.ext ((h1 p).mp h4).2)
    · exact fun h4 => absurd (Finset.mem_univ _) h4
  · rw [ite_eq_right h3]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h4 => h3 ((h1 p).mp h4).1

/-- **The coefficient of the entries with different indices.** -/
theorem sum_coefficient {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd) (X : TraceWord q H)
    {a : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed a π) (r : Typed τ (q.src ∘ a)) (hr : Function.Injective r.1) :
    ∑ p : Typed τ (q.src ∘ X.label), coefficient (e.name ∘ entries h r) F (F.wordClass (X.entry e p)) =
      X.coefficient odd a π := sum_coefficient_of F e X h r fun _ _ h1 t => hr (h1 t)

/-- A product of words with a coefficient which is not zero has as many words as the permutation has cycles. -/
theorem TraceWord.words_of_coefficient {X : TraceWord q H} {a : Fin k → ι} {π : Perm (Fin k)}
    (h : X.coefficient odd a π ≠ 0) : X.words = cycleCount π := by
  obtain ⟨ρ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 : X.label = a ∘ ρ ∧ ρ.permCongr X.next = π := by
    by_contra h3
    exact h1 (ite_eq_right h3)
  rw [← h2.2, cycleCount_conj]
  rfl

/-! ## The coefficients determine the interaction -/

/-- **An interaction in words is determined by the coefficients** of all letters with a permutation. -/
theorem TraceFamily.sum_eq_zero_of_coefficients {S : Type} [AddCommGroup S] [Module ℂ S] (f : TraceFamily q H S)
    (h : ∀ (k : ℕ) (a : Fin k → ι) (π : Perm (Fin k)), q.Closed a π →
      ∑ i, (f.word i).coefficient odd a π ⊗ₜ[ℂ] f.coeff i = 0) : f.sum odd = 0 := by
  -- the letters of all words with all numberings by `Fin k`
  let D (k : ℕ) := Σ i, (Fin (f.word i).len ≃ Fin k)
  let key (k : ℕ) (x : D k) : (Fin k → ι) × Perm (Fin k) :=
    ((f.word x.1).label ∘ x.2.symm, x.2.permCongr (f.word x.1).next)
  let v (k : ℕ) (x : D k) : JetClass k H :=
    letterSign (oddPlaces odd (f.word x.1).label) x.2 • renumber x.2 (tensorJets (f.word x.1).jet)
  have h1 (k : ℕ) (x : D k) : traceClass odd H (key k x).1 (key k x).2 (v k x) = (f.word x.1).class' odd := by
    have h2 := traceClass_renumber (odd := odd) (f.word x.1).label (f.word x.1).next x.2 (tensorJets (f.word x.1).jet)
    have h3 : traceClass odd H (key k x).1 (key k x).2 (v k x) = letterSign (oddPlaces odd (f.word x.1).label) x.2 •
        traceClass odd H ((f.word x.1).label ∘ x.2.symm) (x.2.permCongr (f.word x.1).next)
          (jetClass k H (MvPolynomial.rename (Prod.map x.2 id) (tensorJets (f.word x.1).jet))) := map_smul _ _ _
    rw [h3, h2, smul_smul, letterSign_sq, one_smul]
    rfl
  have h2 (k : ℕ) : ∑ x : D k, (f.word x.1).class' odd ⊗ₜ[ℂ] f.coeff x.1 = 0 := by
    let K := Finset.univ.image (key k)
    rw [← Finset.sum_fiberwise_of_maps_to (t := K) (g := key k) fun x _ => Finset.mem_image_of_mem _
      (Finset.mem_univ x)]
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp hy
    have h3 : ∀ x ∈ Finset.univ.filter fun x => key k x = y, (f.word x.1).class' odd ⊗ₜ[ℂ] f.coeff x.1 =
        (traceClass odd H y.1 y.2).rTensor S (v k x ⊗ₜ[ℂ] f.coeff x.1) := by
      intro x hx
      rw [LinearMap.rTensor_tmul, ← (Finset.mem_filter.mp hx).2, h1]
    have hc : q.Closed y.1 y.2 := by
      rw [← hx₀]
      intro s
      change q.tgt ((f.word x₀.1).label (x₀.2.symm s)) = q.src ((f.word x₀.1).label (x₀.2.symm (x₀.2.permCongr _ s)))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact (f.word x₀.1).closed _
    rw [Finset.sum_congr rfl h3, ← map_sum, Finset.sum_filter, Fintype.sum_sigma]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h k y.1 y.2 hc)
    rw [TraceWord.coefficient, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h4 : key k ⟨i, ρ⟩ = y ↔ (f.word i).label = y.1 ∘ ρ ∧ ρ.permCongr (f.word i).next = y.2 := by
      rw [Prod.ext_iff]
      refine and_congr_left fun _ => ⟨fun h5 => ?_, fun h5 => ?_⟩
      · rw [← h5]
        funext s
        exact (congrArg (f.word i).label (ρ.symm_apply_apply s)).symm
      · change (f.word i).label ∘ ρ.symm = _
        rw [h5]
        funext s
        exact congrArg y.1 (ρ.apply_symm_apply s)
    by_cases h5 : key k ⟨i, ρ⟩ = y
    · rw [ite_eq_left h5, ite_eq_left (h4.mp h5)]
    · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 (h4.mpr h6), zero_tmul]
  -- every product of words with `k` letters occurs `k!` times
  let K := Finset.univ.image fun i => (f.word i).len
  have h3 : f.sum odd = ∑ k ∈ K, ((Nat.factorial k : ℂ)⁻¹) • ∑ x : D k, (f.word x.1).class' odd ⊗ₜ[ℂ] f.coeff x.1 := by
    simp only [D, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Finset.smul_sum]
    rw [Finset.sum_comm, TraceFamily.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    · rw [Fintype.card_equiv (Equiv.refl _), Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    · intro k _ hk
      have h4 : IsEmpty (Fin (f.word i).len ≃ Fin k) := ⟨fun ρ => hk (Fin.equiv_iff_eq.mp ⟨ρ⟩).symm⟩
      rw [Fintype.card_eq_zero, zero_smul, smul_zero]
  rw [h3]
  exact Finset.sum_eq_zero fun k _ => by rw [h2, smul_zero]

/-! ## Faithfulness -/

/-- For every function with finitely many changes there are indices with given numbers for every type, which contain
given ones. -/
theorem exists_indices (c : Fin k → A) (N : A → ℕ) (h : ∀ a, Nat.card {s // c s = a} ≤ N a)
    (hN : {a | N a ≠ Nat.card {s // c s = a}}.Finite) : ∃ (I : Type) (_ : Fintype I) (τ : I → A) (r : Fin k → I),
      Function.Injective r ∧ (∀ s, τ (r s) = c s) ∧ sizes τ = N := by
  let m (a : A) : ℕ := N a - Nat.card {s // c s = a}
  let B := hN.toFinset
  refine ⟨Fin k ⊕ Σ a : B, Fin (m a), inferInstance, Sum.elim c fun x => x.1, Sum.inl, Sum.inl_injective, fun _ => rfl,
    funext fun a => ?_⟩
  rw [sizes, Nat.card_congr (Equiv.subtypeSum), Nat.card_sum]
  have h1 : Nat.card {x : Σ a : B, Fin (m a) // (x.1 : A) = a} = m a := by
    by_cases ha : a ∈ B
    · have e : {x : Σ a : B, Fin (m a) // (x.1 : A) = a} ≃ Fin (m a) :=
        (Equiv.subtypeEquivRight fun x => Subtype.ext_iff.symm).trans
          (Equiv.sigmaSubtype (α := B) (β := fun a => Fin (m a)) ⟨a, ha⟩)
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have h2 : IsEmpty {x : Σ a : B, Fin (m a) // (x.1 : A) = a} := ⟨fun x => ha (x.2 ▸ x.1.1.2)⟩
      have h3 : N a = Nat.card {s // c s = a} := by
        by_contra h4
        exact ha (hN.mem_toFinset.mpr h4)
      rw [Nat.card_of_isEmpty, show m a = N a - _ from rfl, h3, Nat.sub_self]
  exact (congrArg (_ + ·) h1).trans (Nat.add_sub_of_le (h a))

/-- **M5 for sums of words.** If the value is zero for all finite sets of indices and all complex `ħ ≠ 0`, the sum of
products of closed words is zero modulo total derivatives. The entries can have any names. -/
theorem TraceFamily.sum_eq_zero (f : TraceFamily q H (Coeff A R)) (P : Parameters R)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T) (e : Names q τ odd F.odd),
      ∀ ħ : ℂ, ħ ≠ 0 → value F e (P.atNumber ħ) (f.sum odd) = 0) : f.sum odd = 0 := by
  refine f.sum_eq_zero_of_coefficients fun k a π hc => ?_
  refine Coeff.eq_zero_of_values P (fun t => Nat.card {s // (q.src ∘ a) s = t}) _ fun ħ N h0 h1 h2 => ?_
  obtain ⟨I, _, τ, r, hr, hr', rfl⟩ := exists_indices (q.src ∘ a) N h1 h2
  obtain ⟨ν, T, F, e, hF⟩ := h I τ
  let b : Fin k → ν := e.name ∘ entries hc ⟨r, hr'⟩
  have h3 := congrArg ((coefficient b F).rTensor R) (hF ħ h0)
  rw [map_zero, TraceFamily.sum, map_sum, map_sum] at h3
  have h4 (i : f.Index) : (coefficient b F).rTensor R (value F e (P.atNumber ħ)
    ((f.word i).class' odd ⊗ₜ[ℂ] f.coeff i)) =
      ħ ^ (cycleCount π - 1) • ((f.word i).coefficient odd a π ⊗ₜ[ℂ] Coeff.value (P.atNumber ħ) (sizes τ)
        (f.coeff i)) := by
    rw [TraceWord.value_class, map_sum]
    simp only [LinearMap.rTensor_tmul]
    rw [← TensorProduct.sum_tmul, sum_coefficient F e (f.word i) hc ⟨r, hr'⟩ hr]
    by_cases h5 : (f.word i).coefficient odd a π = 0
    · rw [h5, zero_tmul, zero_tmul, smul_zero]
    · rw [TraceWord.words_of_coefficient h5, ← tmul_smul]
      refine congrArg _ ?_
      change algebraMap ℂ R ħ ^ _ * _ = _
      rw [← map_pow, ← Algebra.smul_def]
  rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.smul_sum] at h3
  have h5 := (smul_eq_zero.mp h3).resolve_left (pow_ne_zero _ h0)
  rw [map_sum]
  simpa only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply] using h5

/-- **M5.** A uniform coupling is zero if its values are zero for all finite sets of indices and all complex `ħ ≠ 0`. -/
theorem eq_zero_of_values {P : Parameters R} {free : ι → Prop} {d : ℕ} {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ couplings odd q H P free d)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T) (e : Names q τ odd F.odd),
      ∀ ħ : ℂ, ħ ≠ 0 → value F e (P.atNumber ħ) y = 0) : y = 0 := by
  obtain ⟨f, -, rfl⟩ := mem_couplings_iff.mp hy
  exact f.sum_eq_zero P h

end HTProof.Uniform
end
