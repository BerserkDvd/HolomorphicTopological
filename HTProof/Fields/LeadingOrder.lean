module

public import HTProof.Fields.AwayTests
public import HTProof.Fields.MarkedOrder
public import HTProof.Fields.UnpairedWords
public import HTProof.Fields.VertexCount
public import HTProof.Fields.WordFamilySums

/-!
# The sums over graphs in the leading order of a direction

Layer F, for statement D12 of `SPEC.md`. Let `I` be the ideal of the parameters, and add an odd
parameter `θ`. Let couplings be given by families of words whose coefficients have the coefficient
of `θ` in `I^m`, for example `f + θ z` where `z` has coefficients in `I^m`. This file computes the
coefficient of `θ` in the sums over graphs modulo `I^(m+1)`. A graph does not contribute if the
coefficients of two of its vertices have the constant part in `I` (`leading_weight`).

**Graphs with one kind of vertices.** Let every word have a coefficient with the constant part in
`I` or only unpaired letters. Then only the graphs without edges contribute, so the sum is the
integral of the coupling (`weightedExpansion_leading`). In the theory on a defect the letters of the
bulk fields are unpaired.

**Graphs with both kinds of vertices.** Let the coefficients of the bulk coupling have the constant
part in `I`. The coupling on the defect is arbitrary. Only graphs with a single vertex in the bulk
contribute (`Finite.single_bulk`). If the bulk coupling is of higher order (`Deep`), there is no
contribution (`Finite.mixed_deep`). Otherwise let its words have at most `n` letters, up to words of
higher order. Take a probe with `n` letters which is zero near the defect. If a letter at a vertex
on the defect is free, that is, not joined to another letter, the graph gives zero. If there is no
such letter, a letter at the bulk vertex is joined to another one, because the graph is connected.
So fewer than `n` letters are free, and the probe does not see the graph (`Finite.mixed_probe`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator JetWord TensorProduct Koszul OddExtension Operator.PairingData
open IntegralSum (value)
open scoped Classical

variable {ι κ σ J R M : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] {P : Parameters R} {m n : ℕ}

namespace Operator.PairingData

variable (hm : 0 < m) {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) {H T : ℕ}
  (F : PairingData ι H T) (φ : TestField F.odd H T σ J) {f : Family ι H (Ext P.parity)}
  (ho : ∀ i, coeff P.parity (f.coeff i) ∈ P.ideal^m)
  (hf : ∀ i, f.coeff i ∈ P.extend.ideal ∨ ∀ j, Unpaired F ((f.word i).label j))

include hm hp ho hf

/-- A graph with more than one vertex does not contribute in the leading order. -/
theorem connectedTerm_leading (e : Fin (n+2) → f.Index) (t : Fin (n+2) → ℕ)
    (q : Matching (JetWord.owner (f.word ∘ e))) (I : TestIntegral H T → ℂ) :
    (p ∘ₗ coeff P.parity).lTensor _ (value I
      (F.connectedTerm φ P.extend.hbar (f.word ∘ e) t (f.coeff ∘ e) q)) = 0 := by
  by_cases h0 : (p ∘ₗ coeff P.parity)
      (F.matchWeight (f.word ∘ e) t (f.coeff ∘ e) P.extend.hbar q) = 0
  · unfold connectedTerm
    split
    · rw [map_smul, map_smul, TestField.edgePolynomial_map, h0, TestField.edgePolynomial_zero,
        map_zero, smul_zero]
    · rw [map_zero, map_zero]
  have h1 := (leading_weight P hp hm (fun i => ho (e i)) h0).2
  obtain ⟨v, hv⟩ : ∃ v, f.coeff (e v) ∉ P.extend.ideal := by
    by_contra! hn
    exact absurd (h1 0 1 (hn 0) (hn 1)) (by simp)
  rw [F.connectedTerm_unpaired (v := v) ((hf (e v)).resolve_left hv) _ _ _ _ n.succ_pos, map_zero,
    map_zero]

/-- **The leading order of the sum over the graphs with one kind of vertices** is the integral of
the coupling, if every word has a coefficient with the constant part in the ideal or only unpaired
letters. -/
theorem weightedExpansion_leading (s : ℕ → ℂ) (h0 : s 0 = 1) (N : ℕ) (L : ℝ) :
    parameterCoeff (p ∘ₗ coeff P.parity) (value (TestIntegral.effective L)
      (F.weightedExpansion φ P.extend.hbar f.word f.parity f.coeff s N)) =
      parameterCoeff (p ∘ₗ coeff P.parity) ((F.integratedClass φ).rTensor _ (f.value F)) := by
  have h1 : value (TestIntegral.effective L) (∑ i, φ.vertexTerm (f.coeff i) (f.word i)) =
      (F.integratedClass φ).rTensor _ (f.value F) := by
    rw [Family.value, F.interaction_present]
    simpa [effectiveW, expansion, connectedExpansion] using
      F.effectiveW_split φ f.word f.parity f.coeff 0 0 L
  refine congrArg (TensorProduct.rid ℂ _) ?_
  simp only [weightedExpansion, map_add, h0, one_smul, h1, map_sum, map_smul,
    F.connectedTerm_leading hm hp φ ho hf, smul_zero, Finset.sum_const_zero, add_zero]

end Operator.PairingData

namespace Defect.Intrinsic

open Graph
open Graph.Defect.Intrinsic (Series Diagram)

variable {h t r s k l : ℕ} (Ψ : Response σ R →ₗ[ℂ] M)

/-- A functional is zero on the value of a graph if for each choice of components of the test field
it is zero on the coefficient, or a component at a vertex on the defect is zero near the defect. -/
theorem edgeWord_effective_zero {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) l) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin l)) (he : E ⊆ B.edgeSet D) (q : List (Fin l × Fin (h+r)))
    (q' : List (Fin k × Fin (h+r))) (L : ℝ)
    (h0 : ∀ j : Fin k → J, Ψ (φ.coefficient a j ⊗ₜ[ℂ] b) = 0 ∨
      ∃ i, w i ∈ D ∧ Away h t r s (φ.fn (a i) (j i))) :
    Ψ ((edgeWord φ D hd hu a w b B hg hk E he q q').effective L) = 0 := by
  cases l with
  | zero => simp [edgeWord, Series.effective]
  | succ l =>
    simp only [edgeWord, Series.effective, map_sum, Series.eval, Finsupp.lsum_single,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    refine Finset.sum_eq_zero fun j _ => (h0 j).elim (fun h1 => by rw [h1, smul_zero]) ?_
    rintro ⟨i, hi, h1⟩
    refine smul_eq_zero_of_left ?_ _
    have h2 (z : Graph.Defect.Points D h t r s (l+1)) :
        φ.remainderForm a j w q' (Graph.Defect.ambient D z).1 = 0 :=
      partialJet_separated_zero _ _ _ _ _ i
        (h1 _ (Graph.Defect.on_ambient D z _ hi).1 (Graph.Defect.on_ambient D z _ hi).2)
    simp only [Graph.Defect.value, Graph.Defect.integratePos, Diagram.density,
      Graph.Defect.Intrinsic.density, h2, map_zero, zero_mul, mul_zero, MeasureTheory.integral_zero]

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The same criterion for the term of a matching. -/
theorem term_effective_zero (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (q : Matching (JetWord.owner x)) (L : ℝ)
    (h0 : (graph q).Connected → ∀ j : Fin (unused q).card → J,
      Ψ (F.coefficient (JetWord.labels x ∘ freeLabel q) j ⊗ₜ[ℂ] (ℏ ^ loops (n+1) q.val.card *
        collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)) = 0 ∨
      ∃ i, freeOwner q i ∈ D ∧ Away h t r s (F.fn (JetWord.labels x (freeLabel q i)) (j i))) :
    Ψ ((term D hd hu G A F χ ℏ x u c q).effective L) = 0 := by
  unfold term
  split
  · rename_i hq
    simp only [polynomial, Series.effective, map_smul, map_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun q' _ => smul_eq_zero_of_right _ ?_)
    exact edgeWord_effective_zero Ψ F D hd hu _ _ _ _ hq.1 hq.2 _ _ _ _ L (h0 hq.1)
  · simp [Series.effective]

/-- A functional is zero on the sum over the graphs with both kinds of vertices if it is zero on the
term of every matching. -/
theorem Finite.mixedSum_effective_zero (φ : TestField G.odd (h+r) (t+s) σ J)
    (ψ : TestField A.odd h t σ J) (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R)
    (χ : Orientation) (N : ℕ) (L : ℝ)
    (h0 : ∀ (k : ℕ) (e : Fin (k+2) → b.Index ⊕ y.Index) (hd : (marked e).Nonempty)
      (hu : (marked e)ᶜ.Nonempty) (q), Ψ ((term (marked e) hd hu G A (ambientTest G A φ ψ) χ ℏ
        (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
        (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) q).effective L) = 0) :
    Ψ ((Finite.mixedSum φ ψ ℏ b y χ N).effective L) = 0 := by
  simp only [Series.effective, Finite.mixedSum, Finite.mixedOrder, map_sum, map_smul] at h0 ⊢
  refine Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
  unfold Finite.mixedTuple
  split
  · rename_i hd
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun q _ => h0 k e hd.1 hd.2 q
  · rw [map_zero, map_zero]

namespace Finite

variable (hm : 0 < m) {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0)
  {b : Family ι (h+r) (Ext P.parity)} {y : Family (Label ι κ r) h (Ext P.parity)}
  (hb : b.Small P.extend) (hbo : ∀ i, coeff P.parity (b.coeff i) ∈ P.ideal^m)
  (hyo : ∀ i, coeff P.parity (y.coeff i) ∈ P.ideal^m)

include hm hp hb hbo hyo

/-- **The graphs with both kinds of vertices in the leading order** have a single vertex in the
bulk, and its coefficient is not of higher order. -/
theorem single_bulk (e : Fin (n+1) → b.Index ⊕ y.Index) (hu : (marked e)ᶜ.Nonempty)
    {f v : Fin (n+1) → ℕ} (h0 : (p ∘ₗ coeff P.parity) (P.extend.hbar ^ l * collect f v
      (Sum.elim b.coeff y.coeff ∘ e) Finset.univ) ≠ 0) :
    ∃ i j, i ∉ marked e ∧ (∀ i' ∉ marked e, i' = i) ∧ e i = .inl j ∧ ¬ Deep P m (b.coeff j) := by
  have hc : ∀ i, coeff P.parity (Sum.elim b.coeff y.coeff i) ∈ P.ideal^m := Sum.rec hbo hyo
  obtain ⟨h1, h2⟩ := leading_weight P hp hm (fun i => hc (e i)) h0
  have h3 (i) (hi : i ∉ marked e) : ∃ j, e i = .inl j := by
    rcases h4 : e i with j | j
    · exact ⟨j, rfl⟩
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h4]; rfl⟩)).elim
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := h3 i (Finset.mem_compl.mp hi)
  refine ⟨i, j, Finset.mem_compl.mp hi, fun i' hi' => ?_, hj, fun h => h1 i (by rwa [hj])⟩
  obtain ⟨j', hj'⟩ := h3 i' hi'
  exact h2 i' i (by rw [hj']; exact hb j') (by rw [hj]; exact hb j)

/-- If the bulk coupling is of higher order, then so are the graphs with both kinds of vertices. -/
theorem mixed_deep (h1 : ∀ i, Deep P m (b.coeff i)) (φ : TestField G.odd (h+r) (t+s) σ J)
    (ψ : TestField A.odd h t σ J) (χ : Orientation) (N : ℕ) (L : ℝ) :
    parameterCoeff (p ∘ₗ coeff P.parity)
      ((mixedSum φ ψ P.extend.hbar b y χ N).effective L) = 0 := by
  let Ψ := parameterCoeff (M := Grassmann σ) (p ∘ₗ coeff P.parity)
  refine mixedSum_effective_zero Ψ φ ψ _ _ _ χ N L fun k e hd hu q => ?_
  refine term_effective_zero Ψ _ hd hu _ _ _ _ _ _ q L fun _ j => .inl ?_
  refine (parameterCoeff_tmul _ _ _).trans (smul_eq_zero_of_left (by_contra fun h0 => ?_) _)
  obtain ⟨_, j, _, _, _, h2⟩ := single_bulk hm hp hb hbo hyo e hu h0
  exact h2 (h1 j)

/-- **A probe for the longest words.** Let the words of the bulk coupling have at most `n+1`
letters, up to words of higher order. A probe with `n+1` letters which is zero near the defect, with
the zero field on the defect, gives zero on the graphs with both kinds of vertices, in the
coefficient of `θ` modulo `I^(m+1)`. -/
theorem mixed_probe (hc : 0 < r+s) (hn : ∀ i, (b.word i).len ≤ n+1 ∨ Deep P m (b.coeff i))
    (a : Fin (n+1) → ι) (q : Fin (n+1) × Fin (h+r) → ℂ) (χ : Orientation) (N : ℕ) (L : ℝ) :
    Grassmann.coeff (Probe.detector G.odd a (h+r) (t+s)).K (parameterCoeff (p ∘ₗ coeff P.parity)
      ((mixedSum (farProbe G.odd a (t+s) q) (.zero A.odd) P.extend.hbar b y χ N).effective
        L)) = 0 := by
  let D := Probe.detector G.odd a (h+r) (t+s)
  let Ψ := Grassmann.coeff D.K ∘ₗ parameterCoeff (M := Grassmann (Probe.Tags (n+1)))
    (p ∘ₗ coeff P.parity)
  refine mixedSum_effective_zero Ψ _ _ _ _ _ χ N L fun k e hd hu q' => ?_
  refine term_effective_zero Ψ _ hd hu _ _ _ _ _ _ q' L fun hq j => ?_
  -- a free letter on the defect gives zero
  by_cases hf : ∃ i, freeOwner q' i ∈ marked e
  · obtain ⟨i, hi⟩ := hf
    exact .inr ⟨i, hi, ambientTest_away _ (farProbe_away hc G.odd a q) _ _⟩
  push Not at hf
  left
  rw [LinearMap.comp_apply, parameterCoeff_tmul, map_smul]
  by_cases hj : Function.Bijective j
  · -- there are `n+1` free letters, more than the vertex in the bulk can have
    refine smul_eq_zero_of_left (by_contra fun h0 => ?_) _
    obtain ⟨i, l, hi, h1, h2, h3⟩ := single_bulk hm hp hb hbo hyo e hu h0
    obtain ⟨u, hu'⟩ := hd
    have h4 := unused_lt_len _ q' hq (fun he => hi (he ▸ hu') : i ≠ u) fun l' => h1 _ (hf l')
    have h5 : (unused q').card = n+1 := by simpa using Fintype.card_congr (Equiv.ofBijective j hj)
    rw [Function.comp_apply, h2] at h4
    exact absurd ((h5.symm.trans_lt h4).trans_le ((hn l).resolve_right h3)) (lt_irrefl _)
  · -- the detector is zero, because all free letters are letters of the bulk fields
    have h1 (x : JetWord (ι ⊕ κ) (h+r)) (hx : ∃ l, x = bulkWord κ l) (i) :
        ∃ c, x.label i = Sum.inl c := hx.elim fun l hl => by subst hl; exact ⟨_, rfl⟩
    have h2 (i) : ∃ c, JetWord.labels _ (freeLabel q' i) = Sum.inl c := by
      refine h1 _ ?_ _
      rcases h3 : e (freeOwner q' i) with l | l
      · exact ⟨_, congrArg (Sum.elim _ _) h3⟩
      · exact (hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h3]; rfl⟩)).elim
    choose c hc using h2
    rw [show JetWord.labels _ ∘ freeLabel q' = Sum.inl ∘ c from funext hc]
    exact smul_eq_zero_of_right _ (D.vanish q c j hj)

end Finite
end Defect.Intrinsic
end HTProof.Pairing
end
