module

public import HTProof.Strings.WordLetters
public import HTProof.Uniform.MesonValues
public import HTProof.Uniform.SingletCouplings

/-!
# Uniform couplings with mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. The uniform
couplings with mesons (`mesonCouplings`) are the combinations of products of closed words in which every word has at
most one letter with rows of the type `f`. The words with one such letter are the mesons. The coefficients are
polynomials in the variable `ħ` and the `ν_a`, `a ≠ f`.

* `mem_mesonCouplings_iff`: they are the sums of families of letters with a permutation (`TraceFamily.Mesonic`).
* `toMesons_words`: the map `Φ` on a product of mesons and closed words without the type `f`.
* `toMesons_mem`, `exists_lift`: the map `Φ` maps the uniform couplings of M2 onto the uniform couplings with mesons.
* `mesonValue_mem`: the values are couplings.
* `meson_eq_zero_of_values`: a uniform coupling with mesons is zero if its values are zero for all finite sets of
  indices with one index of the type `f` and for all complex `ħ ≠ 0`. -/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν R : Type} [Ring R] [Algebra ℂ R]

/-- **The uniform couplings with mesons**, of the parity `d`: the combinations of products of closed words `w ∈ L`, with
`L ≠ []`, in which every word has at most one letter with rows of the type `f`, with coefficients `c` such that the
parities of the words and of `c` add up to `d`. The coefficient `c` is a polynomial in the variable `ħ` and in the `ν_a`
without `ν_f`. It is in the ideal of the parameters, or all letters of the words are free. -/
def mesonCouplings (odd : ι → Bool) (q : Types ι A) (f : A) (H : ℕ) (P : Parameters R) (free : ι → Prop) (d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Coeff A R) :=
  Submodule.span ℂ {y | ∃ (L : List (List (Jet ι H))) (t : ℕ) (c : Coeff A R),
    L ≠ [] ∧ (∀ w ∈ L, (letterTypes q H).IsClosed w) ∧ (∀ w ∈ L, w.countP (fun j => q.src j.1 = f) ≤ 1) ∧
    Coeff.atOne f c = c ∧ (c ∈ Coeff.ideal A P ∨ ∀ w ∈ L, ∀ j ∈ w, free j.1) ∧
    Coeff.parity A P c = (-1 : ℂ) ^ t • c ∧
    (-1 : ℂ) ^ ((L.map (deg (letterOdd odd H))).sum + t) = (-1 : ℂ) ^ d ∧
    y = wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c}

variable {odd : ι → Bool} {q : Types ι A} {f : A} {H : ℕ} {P : Parameters R} {free : ι → Prop} {d : ℕ}

theorem mesonCouplings_le : mesonCouplings odd q f H P free d ≤ couplings odd q H P free d :=
  Submodule.span_mono fun _ ⟨L, t, c, h0, h1, _, _, h2, h3, h4, h5⟩ => ⟨L, t, c, h0, h1, h2, h3, h4, h5⟩

/-! ## Families of letters -/

/-- A product of mesons and closed words without the type `f` as letters with a permutation. -/
theorem exists_mesonWord (L : List (List (Jet ι H))) (h0 : L ≠ []) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (hf : ∀ w ∈ L, w.countP (fun j => q.src j.1 = f) ≤ 1) :
    ∃ (X : TraceWord q H) (n : ℕ), X.Mesonic f ∧ X.words = L.length ∧
      stops (rowsOf q f X.label) = (L.map fun w => w.countP fun j => q.src j.1 = f).sum ∧
        X.degree odd = (L.map (deg (letterOdd odd H))).sum ∧ (∀ s, ∃ w ∈ L, ∃ m, (X.label s, m) ∈ w) ∧
          wordClass odd H (wordProduct _ L) = (-1 : ℂ) ^ n • X.class' odd := by
  obtain ⟨k, j, π, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_permutation_stops (letterOdd odd H) (letterTypes q H)
    (fun j => q.src j.1 = f) L hL hf
  have hk : 0 < k := by
    by_contra h8
    obtain rfl : k = 0 := by omega
    exact absurd h2.symm (by rw [cycleCount]; exact fun h9 => h0 (List.length_eq_zero_iff.mp h9))
  let p : Fin k × Fin H →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => (j x.1).2 x.2
  refine ⟨⟨⟨k, hk, fun s => (j s).1, separate p⟩, π, h1⟩, n, h6, h2, h7, ?_, fun s => ?_, ?_⟩
  · rw [← h3]
    exact card_oddPlaces _
  · obtain ⟨w, hw, hs⟩ := h4 s
    exact ⟨w, hw, (j s).2, hs⟩
  · rw [h5, map_smul]
    refine congrArg (_ • ·) ?_
    change _ = traceClass odd H (fun s => (j s).1) π (jetClass k H (tensorJets (separate p)))
    rw [traceClass_apply, tensor_separate, traces_monomial, one_smul]
    rfl

/-- **The map `Φ` on a product of mesons** and closed words without the type `f`. The words do not change. If `n ≥ 1` of
them are mesons, there is the factor `ħ^(n-1)`. -/
theorem toMesons_words (L : List (List (Jet ι H))) (h0 : L ≠ []) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (hf : ∀ w ∈ L, w.countP (fun j => q.src j.1 = f) ≤ 1) (c : Coeff A R) :
    toMesons q f (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) = wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ]
      (Coeff.loop ((L.map fun w => w.countP fun j => q.src j.1 = f).sum - 1) * Coeff.fold f c) := by
  obtain ⟨X, n, h1, -, h2, -, -, h3⟩ := exists_mesonWord (odd := odd) L h0 hL hf
  rw [h3, ← smul_tmul', map_smul, TraceWord.class', toMesons_traceClass X.pos X.closed, OneStop.cut_eq h1,
    h1.withStop_eq, h2, smul_tmul']

/-- The products of mesons and closed words along a permutation are uniform couplings with mesons. -/
theorem meson_traces_mem {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (hi : OneStop (rowsOf q f i) π) (K : JetClass k H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ ((oddPlaces odd i).card + t) = (-1 : ℂ) ^ d) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    (h3 : c ∈ Coeff.ideal A P ∨ ∀ s, free (i s)) (h4 : Coeff.atOne f c = c) :
    traceClass odd H i π K ⊗ₜ[ℂ] c ∈ mesonCouplings odd q f H P free d := by
  obtain ⟨Q, rfl⟩ : ∃ Q, jetClass k H Q = K := Submodule.mkQ_surjective _ K
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial p z =>
    rw [traceClass_apply, traces_monomial, map_smul, ← smul_tmul']
    refine Submodule.smul_mem _ z ?_
    let j (s : Fin k) : Jet ι H := (i s, fun a => p (s, a))
    obtain ⟨L, n, h6, h7, h8, h9, h10, h11⟩ := closed_words_stops (letterOdd odd H) (letterTypes q H)
      (fun j => q.src j.1 = f) j π h hi
    rw [show traceMonomial i π p = cycleProduct (letterOdd odd H) π fun s => [j s] from rfl, h10, map_smul,
      ← smul_tmul']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, t, c, ?_, h6, h11, h4,
      h3.imp id fun h12 w hw j' hj' => ?_, h2, ?_, rfl⟩)
    · rintro rfl
      exact absurd h7.symm (cycleCount_pos hk π).ne'
    · obtain ⟨s, rfl⟩ := h9 w hw j' hj'
      exact h12 s
    · rw [h8, ← h1, card_oddPlaces]

/-- **The uniform couplings with mesons are the sums of families** of letters with a permutation. -/
theorem mem_mesonCouplings_iff {y : Classes odd H ⊗[ℂ] Coeff A R} : y ∈ mesonCouplings odd q f H P free d ↔
    ∃ g : TraceFamily q H (Coeff A R), g.Good odd P free d ∧ g.Mesonic f ∧ g.sum odd = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, t, c, h0, h1, h2, h3, h5, h6, h7, rfl⟩ := hy
      obtain ⟨X, n, hX, -, -, h9, h10, h11⟩ := exists_mesonWord (odd := odd) L h0 h1 h2
      refine ⟨.single X t ((-1 : ℂ) ^ n • c), fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨hX, ?_⟩, ?_⟩
      · change (-1 : ℂ) ^ (X.degree odd + t) = _
        rw [h9, h7]
      · change Coeff.parity A P ((-1 : ℂ) ^ n • c) = (-1 : ℂ) ^ t • (-1 : ℂ) ^ n • c
        rw [map_smul, h6, smul_comm]
      · refine h5.imp (fun h => Submodule.smul_mem _ _ h) fun h s => ?_
        obtain ⟨w, hw, m, hm⟩ := h10 s
        exact h w hw _ hm
      · change Coeff.atOne f ((-1 : ℂ) ^ n • c) = (-1 : ℂ) ^ n • c
        rw [map_smul, h3]
      · rw [TraceFamily.sum_single, h11, tmul_smul, smul_tmul']
    | zero => exact ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩, fun i => i.elim, fun i => i.elim,
      by simp [TraceFamily.sum]⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, h1, h2, rfl⟩ := hx
      obtain ⟨g', h4, h5, rfl⟩ := hy
      exact ⟨g.add g', h1.add h4, Sum.forall.mpr ⟨h2, h5⟩, TraceFamily.sum_add g g'⟩
    | smul z x _ hx =>
      obtain ⟨g, h1, h2, rfl⟩ := hx
      refine ⟨g.map (z • ·), h1.smul z, fun i => ⟨(h2 i).1, ?_⟩, ?_⟩
      · exact (map_smul _ _ _).trans (congrArg (z • ·) (h2 i).2)
      · rw [TraceFamily.sum, TraceFamily.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => tmul_smul z _ _
  · rintro ⟨g, h1, h2, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨h4, h5, h6⟩ := h1 i
    exact meson_traces_mem (g.word i).pos (g.word i).closed (h2 i).1 _ h4 h5 h6 (h2 i).2

/-! ## The map `Φ` -/

/-- Joining the mesons does not change the parities and the ideal. -/
theorem TraceFamily.Good.join {g : TraceFamily q H (Coeff A R)} (hg : g.Good odd P free d) :
    (g.join f).Good odd P free d := fun i => by
  obtain ⟨h1, h2, h3⟩ := hg i
  refine ⟨h1, ?_, h3.imp_left (Coeff.specialize_mem_ideal _ P)⟩
  change Coeff.parity A P (Coeff.unfold f (g.coeff i)) = _ • Coeff.unfold f (g.coeff i)
  rw [Coeff.parity_specialize, h2, map_smul]
  rfl

/-- Cutting the words into mesons does not change the parities and the ideal. -/
theorem TraceFamily.Good.cut {g : TraceFamily q H (Coeff A R)} (hg : g.Good odd P free d) :
    (g.cut f).Good odd P free d := fun i => by
  obtain ⟨h1, h2, h3⟩ := hg i
  refine ⟨h1, ?_, h3.imp_left fun h => Coeff.mul_mem_ideal P _ (Coeff.specialize_mem_ideal _ P h)⟩
  change Coeff.parity A P (Coeff.loop _ * Coeff.fold f (g.coeff i)) = _ • (Coeff.loop _ * Coeff.fold f (g.coeff i))
  rw [map_mul, Coeff.parity_loop, Coeff.parity_specialize, h2, map_smul, mul_smul_comm]
  rfl

/-- **The map `Φ` maps uniform couplings to uniform couplings with mesons.** -/
theorem toMesons_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P free d) :
    toMesons q f y ∈ mesonCouplings odd q f H P free d := by
  obtain ⟨g, hg, rfl⟩ := mem_couplings_iff.mp hy
  exact mem_mesonCouplings_iff.mpr ⟨g.cut f, hg.cut, g.cut_mesonic, g.toMesons_sum.symm⟩

/-- **The map `Φ` is surjective**: every uniform coupling with mesons is the image of a uniform coupling as in M2. -/
theorem exists_lift {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ mesonCouplings odd q f H P free d) :
    ∃ x ∈ couplings odd q H P free d, toMesons q f x = y := by
  obtain ⟨g, h1, h2, rfl⟩ := mem_mesonCouplings_iff.mp hy
  exact ⟨_, mem_couplings_iff.mpr ⟨g.join f, h1.join, rfl⟩, h2.toMesons_join⟩

/-! ## Values -/

section Values

variable {τ : I → A} {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I]

/-- **The parities and the coefficients of the value.** -/
theorem TraceFamily.Good.expand_meson {g : TraceFamily q H (Coeff A R)} (hg : g.Good odd P free d) (N : A → ℕ) :
    (g.expandWith e (g.mesonCoeff f P N)).Homogeneous F P d ∧
      ∀ i, (g.expandWith e (g.mesonCoeff f P N)).coeff i ∈ P.ideal ∨
        ∀ s, ∃ x : Entry q τ, free x.1.1 ∧ ((g.expandWith e (g.mesonCoeff f P N)).word i).label s = e.name x := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => (hg i.1).2.2.imp (fun h => mesonWeight_mem P N _ _ h) fun h s => ⟨_, h s, rfl⟩⟩
  · rw [← (hg i.1).1]
    exact congrArg (fun k => (-1 : ℂ) ^ (k + g.parity i.1)) ((g.word i.1).degree_entry e i.2)
  · refine (mesonWeight_parity P N _ _ _).trans ?_
    rw [(hg i.1).2.1, map_smul]
    rfl

/-- The value of a uniform coupling without free letters is a coupling. -/
theorem mesonValue_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P (fun _ => False) d)
    (N : A → ℕ) : mesonValue f F e P N y ∈ Operator.couplings P.parity F.odd H P.ideal d := by
  obtain ⟨g, hg, rfl⟩ := mem_couplings_iff.mp hy
  obtain ⟨h1, h2⟩ := hg.expand_meson (f := f) F e N
  rw [g.mesonValue_sum]
  refine Family.value_mem h1 fun i => (h2 i).resolve_right fun h => ?_
  obtain ⟨x, hx, -⟩ := h ⟨0, ((g.expandWith e _).word i).pos⟩
  exact hx

end Values

/-! ## Faithfulness -/

section Faithful

/-- **M5 with mesons, for sums of words.** If the value is zero for all finite sets of indices with one index of the
type `f` and for all complex `ħ ≠ 0`, the sum of products of mesons and closed words is zero modulo total derivatives.
The entries can have any names. -/
theorem TraceFamily.Mesonic.sum_eq_zero {g : TraceFamily q H (Coeff A R)} (hg : g.Mesonic f) (P : Parameters R)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ f = 1 → ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T)
      (e : Names q τ odd F.odd), ∀ ħ : ℂ, ħ ≠ 0 → mesonValue f F e (P.atNumber ħ) (sizes τ) (g.sum odd) = 0) :
    g.sum odd = 0 := by
  refine g.sum_eq_zero_of_coefficients fun k a π hc => ?_
  let S := rowsOf q f a
  -- if the coefficient is not zero, every word of the permutation has at most one letter with rows of the type `f`
  have h0 {i : g.Index} (h1 : (g.word i).coefficient odd a π ≠ 0) :
      OneStop S π ∧ cycleCount π = (g.word i).words ∧ stops S = stops (rowsOf q f (g.word i).label) := by
    obtain ⟨ρ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h3 : (g.word i).label = a ∘ ρ ∧ ρ.permCongr (g.word i).next = π := by
      by_contra h3
      exact h2 (ite_eq_right h3)
    have h4 : rowsOf q f (g.word i).label ∘ ρ.symm = S := by
      funext s
      change (q.src ((g.word i).label (ρ.symm s)) = f) = (q.src (a s) = f)
      rw [h3.1, Function.comp_apply, Equiv.apply_symm_apply]
    refine ⟨?_, (TraceWord.words_of_coefficient h1).symm, ?_⟩
    · rw [← h4, ← h3.2]
      exact (hg i).1.permCongr ρ
    · rw [← h4, stops_permCongr]
  by_cases h1 : OneStop S π
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [not_not.mp fun h2 => h1 (h0 h2).1, zero_tmul]
  refine Coeff.eq_zero_of_loopValues P (f := f) (fun t => Nat.card {s // (q.src ∘ a) s = t}) _ ?_
    fun ħ N hħ h2 h3 hN => ?_
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul]
    exact congrArg (_ ⊗ₜ[ℂ] ·) (hg i).2
  obtain ⟨I, _, τ, r, hr, hr', rfl⟩ := exists_singletIndices (o := f) (q.src ∘ a) N hN h2 h3
  obtain ⟨ν, T, F, e, hF⟩ := h I τ hN
  let b : Fin k → ν := e.name ∘ entries hc ⟨r, hr'⟩
  have h4 := congrArg ((coefficient b F).rTensor R) (hF ħ hħ)
  rw [map_zero, TraceFamily.sum, map_sum, map_sum] at h4
  have h5 (i : g.Index) : (coefficient b F).rTensor R (mesonValue f F e (P.atNumber ħ) (sizes τ)
      ((g.word i).class' odd ⊗ₜ[ℂ] g.coeff i)) = ħ ^ mesonExponent (cycleCount π) (stops S) •
        ((g.word i).coefficient odd a π ⊗ₜ[ℂ] Coeff.loopValue f (P.atNumber ħ) (sizes τ) (g.coeff i)) := by
    rw [TraceWord.class', mesonValue_traceClass F e _ _ (g.word i).closed, traceSum_closed (g.word i).closed,
      map_sum]
    simp only [LinearMap.rTensor_tmul]
    rw [← TensorProduct.sum_tmul]
    have h6 : ∑ p : Typed τ (q.src ∘ (g.word i).label), coefficient b F
        (F.realizeClass (e.name ∘ entries (g.word i).closed p) (jetClass _ _ (tensorJets (g.word i).jet))) =
          (g.word i).coefficient odd a π := by
      refine sum_coefficient_of F e (g.word i) hc ⟨r, hr'⟩ fun ρ hρ h7 t => ?_
      -- both permutations are the same up to the letters with rows of the type `f`
      have h8 : rowsOf q f (g.word i).label ∘ ρ.symm = S := by
        funext s
        change (q.src ((g.word i).label (ρ.symm s)) = f) = (q.src (a s) = f)
        rw [hρ, Function.comp_apply, Equiv.apply_symm_apply]
      have h9 : OneStop S (ρ.permCongr (g.word i).next) := by
        rw [← h8]
        exact (hg i).1.permCongr ρ
      have h10 : SameUpToStops S π (ρ.permCongr (g.word i).next) := fun s hs =>
        (hr (π s) _ hs (h7 s).symm).symm
      exact congrArg (fun σ : Perm (Fin k) => σ t) (h10.eq h1 h9)
    rw [h6]
    by_cases h7 : (g.word i).coefficient odd a π = 0
    · rw [h7, zero_tmul, zero_tmul, smul_zero]
    · obtain ⟨-, h8, h9⟩ := h0 h7
      rw [← tmul_smul, h8, h9]
      refine congrArg _ ?_
      change algebraMap ℂ R ħ ^ _ * _ = _
      rw [← map_pow, ← Algebra.smul_def]
      rfl
  rw [Finset.sum_congr rfl fun i _ => h5 i, ← Finset.smul_sum] at h4
  have h6 := (smul_eq_zero.mp h4).resolve_left (pow_ne_zero _ hħ)
  rw [map_sum]
  simpa only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply] using h6

/-- **M5 with mesons.** A uniform coupling with mesons is zero if its values are zero for all finite sets of indices
with one index of the type `f` and for all complex `ħ ≠ 0`. -/
theorem meson_eq_zero_of_values {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ mesonCouplings odd q f H P free d)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ f = 1 → ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T)
      (e : Names q τ odd F.odd), ∀ ħ : ℂ, ħ ≠ 0 → mesonValue f F e (P.atNumber ħ) (sizes τ) y = 0) : y = 0 := by
  obtain ⟨g, -, h1, rfl⟩ := mem_mesonCouplings_iff.mp hy
  exact h1.sum_eq_zero P h

end Faithful

end HTProof.Uniform
end
