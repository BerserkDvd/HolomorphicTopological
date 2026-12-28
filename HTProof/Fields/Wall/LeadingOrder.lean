module

public import HTProof.Fields.LeadingOrder
public import HTProof.Fields.Wall.Separation
public import HTProof.Fields.Wall.SmallScales

/-!
# The sums over graphs for a wall in the leading order of a direction

Layer F, for statement D13 of `SPEC.md`. The results of `Fields/LeadingOrder.lean`, which are for
statement D12, are proved here for the values of graphs with step functions. Let `I` be the ideal of
the parameters, and add an odd parameter `θ`. Let the couplings below, above and on the wall be
given by families of words whose coefficients have the coefficient of `θ` in `I^m`. Consider the
coefficient of `θ` in the sums over graphs modulo `I^(m+1)`.

* Of the graphs with vertices in the bulk only, those with a single vertex contribute. They give the
  integrals of the two bulk couplings over their half spaces (`graphSum_leading`).
* A graph with vertices of both kinds contributes only if it has a single vertex in the bulk. If the
  bulk couplings are of higher order, it does not contribute (`mixed_deep`).
* Let the words of the bulk couplings have at most `n` letters, up to words of higher order. Take a
  probe with `n` letters which is zero near the wall and has its support on one side of it. If a
  letter at a vertex on the wall is free, that is, not joined to another letter, the graph gives
  zero. If there is no such letter, fewer than `n` letters are free, and the probe does not see the
  graph (`mixed_probe`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul OddExtension Graph Operator.PairingData
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

/-! ### Graphs with vertices of both kinds which give zero -/

section Zero

variable {ι κ σ J R M : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] {h t n k m : ℕ} (Ψ : Response σ R →ₗ[ℂ] M)

/-- If the test form of a graph is zero at all positions for which the vertices in `D` lie on the
wall, then the value of the graph with step functions is zero. -/
theorem valueWith_zero {d : Diagram h t 0 1}
    (hd : ∀ z : Graph.Defect.Points d.D h t 0 1 (d.m+1), d.a (Graph.Defect.ambient d.D z).1 = 0)
    (s : Steps) (L : ℝ) : d.valueWith (stepMap s) L = 0 := by
  have h1 (z : Graph.Defect.Points d.D h t 0 1 (d.m+1)) :
      stepMap s _ d.a (Graph.Defect.ambient d.D z).1 = 0 := by
    rw [stepMap, weightMap, hd, smul_zero]
  simp only [Diagram.valueWith, Diagram.densityWith, Graph.Defect.value, Graph.Defect.integratePos,
    Graph.Defect.Intrinsic.density, h1, map_zero, zero_mul, mul_zero, MeasureTheory.integral_zero]

/-- A functional is zero on the value of a graph if for each choice of components of the test field
it is zero on the coefficient, or a component at a vertex on the wall is zero near the wall. -/
theorem edgeWord_zero {odd : ι → Bool} (φ : TestField odd (h+0) (t+1) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (q : List (Fin m × Fin (h+0)))
    (q' : List (Fin k × Fin (h+0))) (s : Steps) (L : ℝ)
    (h0 : ∀ j : Fin k → J, Ψ (φ.coefficient a j ⊗ₜ[ℂ] b) = 0 ∨
      ∃ i, w i ∈ D ∧ Away h t 0 1 (φ.fn (a i) (j i))) :
    Ψ (Series.eval (fun d => d.valueWith (stepMap s) L)
      (edgeWord φ D hd hu a w b B hg hk E he q q')) = 0 := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    simp only [edgeWord, map_sum, Series.eval, Finsupp.lsum_single, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
    refine Finset.sum_eq_zero fun j _ => (h0 j).elim (fun h1 => by rw [h1, smul_zero]) ?_
    rintro ⟨i, hi, h1⟩
    refine smul_eq_zero_of_left (valueWith_zero (fun z => ?_) s L) _
    exact partialJet_separated_zero _ _ _ _ _ i
      (h1 _ (Graph.Defect.on_ambient D z _ hi).1 (Graph.Defect.on_ambient D z _ hi).2)

variable {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- The same criterion for the sum over the graphs with vertices of both kinds: it has to hold for
every tuple of words and every matching. -/
theorem mixedSum_zero (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
    (b : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) (χ : Orientation) (N : ℕ)
    (s : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Steps) (L : ℝ)
    (h0 : ∀ (k : ℕ) (e : Fin (k+1) → b.Index ⊕ y.Index), (marked e).Nonempty →
      (marked e)ᶜ.Nonempty → ∀ q : Matching (JetWord.owner
        (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)), (graph q).Connected →
      ∀ j : Fin (unused q).card → J, Ψ ((ambientTest G A φ ψ).coefficient
        (JetWord.labels _ ∘ freeLabel q) j ⊗ₜ[ℂ] (ℏ ^ loops (k+1) q.val.card *
          collect (JetWord.degree (Sum.elim G.odd A.odd) ∘ Sum.elim (bulkWord κ ∘ b.word)
            (defectWord ∘ y.word) ∘ e) (Sum.elim b.parity y.parity ∘ e)
              (Sum.elim b.coeff y.coeff ∘ e) Finset.univ)) = 0 ∨
        ∃ i, freeOwner q i ∈ marked e ∧ Away h t 0 1
          ((ambientTest G A φ ψ).fn (JetWord.labels _ (freeLabel q i)) (j i))) :
    Ψ (mixedSum φ ψ ℏ b y (fun n e d => d.valueWith (stepMap (s n e)) L) χ N) = 0 := by
  rw [mixedSum_eq, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
  unfold Finite.mixedTuple
  split
  swap
  · rw [map_zero, map_zero]
  rename_i hd
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  unfold term
  split
  swap
  · rw [map_zero, map_zero]
  rename_i hq
  simp only [polynomial, map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun q' _ => smul_eq_zero_of_right _ ?_)
  exact edgeWord_zero Ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h0 k e hd.1 hd.2 q hq.1)

end Zero

/-! ### The leading order of the sums over graphs -/

section Leading

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {P : Parameters R} {h t m n : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (hm : 0 < m) {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0)
  {b : Bool → Family ι (h+0) (Ext P.parity)} {y : Family (Label ι κ 0) h (Ext P.parity)}
  (hb : ∀ r, (b r).Small P.extend) (hbo : ∀ r i, coeff P.parity ((b r).coeff i) ∈ P.ideal^m)
  (hyo : ∀ i, coeff P.parity (y.coeff i) ∈ P.ideal^m)
  (s : ∀ n : ℕ, (Fin n → ((b false).add (b true)).Index ⊕ y.Index) → Steps) (χ : Orientation)
  (N : ℕ) (L : ℝ)

include hm hp hb hbo

/-- The graphs with vertices in the bulk only and with more than one vertex do not contribute in the
leading order. -/
theorem graphSum_leading (φ : TestField G.odd (h+0) (t+1) σ J) (d : ℕ) :
    parameterCoeff (p ∘ₗ coeff P.parity) (graphSum G φ P.extend.hbar ((b false).add (b true))
      (fun _ e => TestIntegral.valueWith (stepMap (tupleSteps (sides (b false) (b true)) e)) L)
        (wickOrder d) N) =
    parameterCoeff (p ∘ₗ coeff P.parity) ((G.sideIntegral φ false).rTensor _ ((b false).value G)) +
      parameterCoeff (p ∘ₗ coeff P.parity)
        ((G.sideIntegral φ true).rTensor _ ((b true).value G)) := by
  refine (congrArg (TensorProduct.rid ℂ _) ?_).trans (map_add (parameterCoeff _) _ _)
  rw [graphSum, wickOrder_zero, one_smul, vertex_sides φ (b false) (b true) (I := fun e =>
    TestIntegral.valueWith (stepMap (tupleSteps (sides (b false) (b true)) e)) L)
      fun _ _ _ => rfl, map_add]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun q _ => smul_eq_zero_of_right _ ?_)
  exact G.connectedTerm_leading hm hp φ (f := (b false).add (b true))
    (Sum.forall.mpr ⟨hbo false, hbo true⟩)
      (Sum.forall.mpr ⟨fun i => .inl (hb false i), fun i => .inl (hb true i)⟩) e _ q _

include hyo

/-- If the bulk couplings are of higher order, then so are the graphs with vertices of both
kinds. -/
theorem mixed_deep (h1 : ∀ r i, Deep P m ((b r).coeff i)) (φ : TestField G.odd (h+0) (t+1) σ J)
    (ψ : TestField A.odd h t σ J) : parameterCoeff (p ∘ₗ coeff P.parity) (mixedSum φ ψ
      P.extend.hbar ((b false).add (b true)) y (fun n e d => d.valueWith (stepMap (s n e)) L)
        χ N) = 0 := by
  refine mixedSum_zero (parameterCoeff (M := Grassmann σ) (p ∘ₗ coeff P.parity)) φ ψ _ _ _ χ N s L
    fun k e hd hu q _ j => .inl ?_
  refine (parameterCoeff_tmul _ _ _).trans (smul_eq_zero_of_left (by_contra fun h0 => ?_) _)
  obtain ⟨_, j, _, _, _, h2⟩ := Finite.single_bulk hm hp (b := (b false).add (b true))
    (Sum.forall.mpr ⟨hb false, hb true⟩) (Sum.forall.mpr ⟨hbo false, hbo true⟩) hyo e hu h0
  exact h2 (Sum.rec (h1 false) (h1 true) j)

/-- **A probe for the longest words.** Let the words of the bulk couplings have at most `n+1`
letters, up to words of higher order. A probe with `n+1` letters on one side of the wall, with the
zero field on the wall, gives zero on the graphs with vertices of both kinds. -/
theorem mixed_probe (hn : ∀ r i, ((b r).word i).len ≤ n+1 ∨ Deep P m ((b r).coeff i))
    (a : Fin (n+1) → ι) (q : Fin (n+1) × Fin (h+0) → ℂ) (above : Bool) :
    Grassmann.coeff (Probe.detector G.odd a (h+0) (t+1)).K (parameterCoeff (p ∘ₗ coeff P.parity)
      (mixedSum (sideProbe G.odd a q above) (.zero A.odd) P.extend.hbar ((b false).add (b true)) y
        (fun n e d => d.valueWith (stepMap (s n e)) L) χ N)) = 0 := by
  let D := Probe.detector G.odd a (h+0) (t+1)
  have hn' (i) : (((b false).add (b true)).word i).len ≤ n+1 ∨
      Deep P m (((b false).add (b true)).coeff i) := Sum.rec (hn false) (hn true) i
  refine mixedSum_zero (Grassmann.coeff D.K ∘ₗ parameterCoeff (M := Grassmann (Probe.Tags (n+1)))
    (p ∘ₗ coeff P.parity)) _ _ _ _ _ χ N s L fun k e hd hu q' hq j => ?_
  -- a free letter on the wall gives zero
  by_cases hf : ∃ i, freeOwner q' i ∈ marked e
  · obtain ⟨i, hi⟩ := hf
    exact .inr ⟨i, hi, ambientTest_away _ (sideProbe_away G.odd a q above) _ _⟩
  push Not at hf
  left
  rw [LinearMap.comp_apply, parameterCoeff_tmul, map_smul]
  by_cases hj : Function.Bijective j
  · -- there are `n+1` free letters, more than the vertex in the bulk can have
    refine smul_eq_zero_of_left (by_contra fun h0 => ?_) _
    obtain ⟨i, l, hi, h1, h2, h3⟩ := Finite.single_bulk hm hp (b := (b false).add (b true))
      (Sum.forall.mpr ⟨hb false, hb true⟩) (Sum.forall.mpr ⟨hbo false, hbo true⟩) hyo e hu h0
    obtain ⟨u, hu'⟩ := hd
    have h4 := unused_lt_len _ q' hq (fun he => hi (he ▸ hu') : i ≠ u) fun l' => h1 _ (hf l')
    have h5 : (unused q').card = n+1 := by simpa using Fintype.card_congr (Equiv.ofBijective j hj)
    rw [Function.comp_apply, h2] at h4
    exact absurd ((h5.symm.trans_lt h4).trans_le ((hn' l).resolve_right h3)) (lt_irrefl _)
  · -- the detector is zero, because all free letters are letters of the bulk fields
    have h1 (x : JetWord (ι ⊕ κ) (h+0)) (hx : ∃ l, x = bulkWord κ l) (i) :
        ∃ c, x.label i = Sum.inl c := hx.elim fun l hl => by subst hl; exact ⟨_, rfl⟩
    have h2 (i) : ∃ c, JetWord.labels _ (freeLabel q' i) = Sum.inl c := by
      refine h1 _ ?_ _
      rcases h3 : e (freeOwner q' i) with l | l
      · exact ⟨_, congrArg (Sum.elim _ _) h3⟩
      · exact (hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h3]; rfl⟩)).elim
    choose c hc using h2
    rw [show JetWord.labels _ ∘ freeLabel q' = Sum.inl ∘ c from funext hc]
    exact smul_eq_zero_of_right _ (D.vanish q c j hj)

end Leading

end HTProof.Pairing.Defect.Intrinsic.Wall
end
