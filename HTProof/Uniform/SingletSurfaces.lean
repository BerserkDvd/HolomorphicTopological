module

public import HTProof.Uniform.SingletSmallScale

/-!
# The effective action with fields without indices, by genus, words, singlets and closed index lines

Layer D, statement M3 of `SPEC.md`, section 8, for the uniform couplings with singlets of M8. For a uniform coupling
`g` with singlets and a test field `φ` for the entries of the matrices and the singlets, `g.actionPart φ L k b n h` is
the part `W^L_{k,b,n,h}(g)(φ)` of the effective action: the coefficient of `ħ^(2k) ∏ ν_a^(h_a)` in the sum over the
graphs with `n` remaining singlets and `b` new words in the other letters. The powers of `ħ²` and `ν_a` in the
coefficients of `g` are included. The parts of the left side of the master equation are `g.anomalyPart φ L k b n h`.

* `singletAction_ev_parts`, `singletAnomaly_ev_parts`: for every even `κ` the effective action of the theory of the
  matrix entries is the sum over `k`, `b`, `n` and `h` of `κ^(4k + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a)` times the parts. By
  `singletRegulated_ev_parts` this holds also with a cutoff. No exponent is negative: the parts for which `4k + 2b +
  2∑h_a + n` is less than two are zero (`SortedSinglets.singletPart_single`, `SortedSinglets.singletPart_empty`).
* `tendsto_actionPart`, `actionPart_small`: statement D2 for each part.
* `tendsto_anomalyPart`, `anomalyPart_variation`: statement D3 for each part.
* `singletEta_eq_zero_iff_parts`: statement D4. `η^o_∞(g) = 0` if and only if all parts of the left side of the master
  equation are zero, at one scale `L > 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R : Type} [Ring R]
  [Algebra ℂ R] {G : PairingData ι H T} {P : Parameters R} {o : A} {τ : I → A} [Fintype I]

/-! ## The numbers which occur -/

section Sorted

variable {ν : Type} {odd : ν → Bool} (e : Names q τ G.odd odd) (φ : TestField odd H T σ J)

/-- In the sums over the graphs the singlets are among the new words, and there is at least one word. -/
theorem singletExpansion_le {f : TraceFamily q H (Coeff A R)} (hf : ∀ i, (f.word i).Alone o) (s : ℕ → ℂ) (N : ℕ)
    {x : ℕ × ℕ} (hx : ¬(x.2 ≤ x.1 ∧ 0 < x.1)) : f.singletExpansion o e φ s N x = 0 := by
  have h1 {m n : ℕ} (h : n ≤ m ∧ 0 < m) (y : Expansion H T σ (Coeff A R)) : (Finsupp.single (m, n) y) x = 0 :=
    Finsupp.single_eq_of_ne fun h0 => hx (by rw [h0]; exact h)
  have h2 : ∑ i, (Finsupp.single ((f.word i).words, singlets o (q.src ∘ (f.word i).label))
      (vertexSum e φ (f.word i) (f.coeff i))) x = 0 :=
    Finset.sum_eq_zero fun i _ => h1 ⟨(hf i).le, cycleCount_pos (f.word i).pos (f.word i).next⟩ _
  unfold TraceFamily.singletExpansion
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, h2, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hk : 0 < (unused p).card
  · exact h1 ⟨(alone_newWords p _ (alone_nextAll fun v => hf (u v))).le, cycleCount_pos hk _⟩ _
  · rw [show surfaceTerm G e φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p = 0 from dite_eq_right fun h => hk h.2,
      smul_zero, Finsupp.single_zero]
    rfl

/-- For a single remaining singlet the coefficients have no constant term. So a term without handles and closed index
lines does not occur. -/
theorem singletExpansion_constant (hq : Opposite q G) (hs : SingletType q o) {f : TraceFamily q H (Coeff A R)}
    (hf : f.Singlet o) (s : ℕ → ℂ) (N : ℕ) : mapSum ((Coeff.constant (A := A) (R := R)).toLinearMap ∘ₗ
      (Coeff.atOne o).toLinearMap) (f.singletExpansion o e φ s N (1, 1)) = 0 := by
  let u : Coeff A R →ₗ[ℂ] R := (Coeff.constant (A := A) (R := R)).toLinearMap ∘ₗ (Coeff.atOne o).toLinearMap
  have h3 (K : ℕ × ℕ) (y : Expansion H T σ (Coeff A R)) (h : K = (1, 1) → mapSum u y = 0) :
      mapSum u ((Finsupp.single K y) (1, 1)) = 0 := by
    rw [Finsupp.single_apply]
    split_ifs with hK
    · exact h hK
    · exact map_zero _
  unfold TraceFamily.singletExpansion
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, map_add, map_smul, map_sum]
  rw [Finset.sum_eq_zero fun i _ => h3 _ _ fun hK => ?_, smul_zero, zero_add]
  · refine Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ =>
      Finset.sum_eq_zero fun p _ => h3 _ _ fun hK => ?_)
    rw [map_smul]
    refine smul_eq_zero_of_right _ ?_
    by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
    swap
    · rw [surfaceTerm, dite_eq_right hp, map_zero]
    let x := f.word ∘ w
    rw [mapSum_surfaceTerm e φ x _ _ p hp u]
    by_cases hz : wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p = 0
    · rw [hz, zero_smul]
    have ho : ∀ d ∈ p.val, q.src (labels (lists x) (ofLex d).1) = q.tgt (labels (lists x) (ofLex d).2) ∧
        q.tgt (labels (lists x) (ofLex d).1) = q.src (labels (lists x) (ofLex d).2) := fun d hd => by
      have h1 : G.fields.coeff (labels (lists x)) d ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) d hd
      have h2 : G.fields.coeff (labels (lists x)) d =
          G.pair (labels (lists x) (ofLex d).1) (labels (lists x) (ofLex d).2) :=
        ite_eq_right (p.prop.ordered d hd).ne
      exact hq _ _ (h2 ▸ h1)
    have h4 : exponent o (q.src ∘ labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) = 1 := by
      obtain ⟨h5, h6⟩ := Prod.mk_inj.mp hK
      change 2 * cycleCount (newWords p (nextAll x)) - singlets o (q.src ∘ labels (lists x) ∘ freeLabel p) = 1
      rw [h5, h6]
    have h5 : u (tupleSurface x p R * collect (degree G.odd ∘ lists x) (f.parity ∘ w) (f.coeff ∘ w) Finset.univ) = 0 :=
      constant_matching x p (fun v => (hf (w v)).1) (fun v => (hf (w v)).2) hs ho hp.1 _ _ h4
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_)
    rw [h5]
    exact TestField.edgePolynomial_zero _ _ _ _ _ _ _
  · have h4 : (f.word i).exponent o = 1 := by
      obtain ⟨h5, h6⟩ := Prod.mk_inj.mp hK
      change 2 * (f.word i).words - singlets o (q.src ∘ (f.word i).label) = 1
      rw [h5, h6]
    have h5 : u (f.coeff i) = 0 := (hf i).2.2 h4
    refine (traceSum_map _ _ (mapSum u).toAddMonoidHom _).trans (Finset.sum_eq_zero fun r _ => ?_)
    change mapSum u (φ.vertexTerm _ _) = 0
    rw [vertexTerm_coefficient, mapSum_coefficientMap, h5, map_zero]

/-- **The sums over the graphs have the properties of `SortedSinglets`**, for every function `v` of the graphs. -/
theorem TraceFamily.Singlet.sorted (hq : Opposite q G) (hs : SingletType q o) {f : TraceFamily q H (Coeff A R)}
    (hf : f.Singlet o) (s : ℕ → ℂ) (N : ℕ) (v : TestIntegral H T → ℂ) :
    SortedSinglets o (partsAtOne o (evaluateParts (IntegralSum.value v) (f.singletExpansion o e φ s N))) where
  le x hx := by
    by_contra h
    refine hx ?_
    rw [partsAtOne_evaluate, singletExpansion_le e φ (fun i => (hf i).1) s N h, map_zero, map_zero]
  constant := by
    rw [partsAtOne_evaluate, ← value_mapSum]
    have h1 (y : Expansion H T σ (Coeff A R)) : mapSum (Coeff.constant (A := A) (R := R)).toLinearMap
        (mapSum (Coeff.atOne o).toLinearMap y) = mapSum ((Coeff.constant (A := A) (R := R)).toLinearMap ∘ₗ
          (Coeff.atOne o).toLinearMap) y := by
      refine LinearMap.congr_fun (f := (mapSum (Coeff.constant (A := A) (R := R)).toLinearMap).comp
        (mapSum (Coeff.atOne o).toLinearMap)) (Finsupp.lhom_ext fun d r => ?_) y
      rw [LinearMap.comp_apply, mapSum_single, mapSum_single, mapSum_single, LinearMap.lTensor_comp]
      rfl
    rw [h1, singletExpansion_constant e φ hq hs hf, map_zero]
  atOne x := mapAtOne_mapAtOne o _

end Sorted

/-! ## The parts of the effective action -/

namespace SingletSpace

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (L : ℝ) (k b n : ℕ)
  (h : A →₀ ℕ)

/-- **The part `W^L_{k,b,n,h}(g)(φ)` of the effective action**: the coefficient of `ħ^(2k) ∏ ν_a^(h_a)`, for `n`
remaining singlets and `b` new words in the other letters. -/
def actionPart : Response σ R := singletPart k b n h (g.action φ L)

/-- **The part of the left side of the master equation**: the coefficient of `ħ^(2k) ∏ ν_a^(h_a)`, for `n` remaining
singlets and `b` new words in the other letters. -/
def anomalyPart : Response σ R := singletPart k b n h (g.anomaly φ L)

end SingletSpace

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hs : SingletType q o)

section Values

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)

include hq hs in
/-- **M3 with singlets and with a cutoff.** Let the family `f` present a uniform coupling with singlets. For every
function `v` of the graphs, for example the regulated integral, every finite set of indices with one index of the type
`o` and every even `κ` the sum over the graphs in the theory of the matrix entries, with the loop parameter `κ²`, is
the sum over the powers `k` of `ħ²` and `h_a` of the `ν_a` and the numbers `b` of new words and `n` of remaining
singlets of `κ^(4k + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a)` times the parts of the sum for the words without indices. -/
theorem singletRegulated_ev_parts {f : TraceFamily q H (Coeff A R)} (hf : f.Singlet o) (hτ : sizes τ o = 1)
    (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ) (κ : Subalgebra.center ℂ R) :
    IntegralSum.value v ((G.matrices q τ).weightedExpansion φ ((κ : R) ^ 2)
      (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).word
        (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).parity
          (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).coeff s N) =
      ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
        (singletFactor (κ : R) (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _ (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2
          (partsAtOne o (evaluateParts (IntegralSum.value v) (f.singletExpansion o (Names.self G) φ s N)))) := by
  rw [singletRegulated_ev hq hs hf hτ, singletTotal_eq_finsum (hf.sorted (Names.self G) φ hq hs s N v)]

include hd hG hq hs hL

/-- The effective action has the properties of `SortedSinglets`. -/
theorem singletAction_sorted : SortedSinglets o (g.action φ L) := by
  obtain ⟨f, h1, h2, -, hg⟩ := g.exists_family
  rw [singletAction_eq hd hG hq g φ hL h1 hg P.nil]
  exact h2.sorted (Names.self G) φ hq hs _ _ _

/-- The left side of the master equation has the properties of `SortedSinglets`. -/
theorem singletAnomaly_sorted : SortedSinglets o (g.anomaly φ L) := by
  obtain ⟨f, h1, h2, -, hg⟩ := g.exists_family
  rw [singletAnomaly_eq hd hG hq g φ hL h1 hg P.nil]
  exact h2.sorted (Names.self G) φ hq hs _ _ _

variable (hτ : sizes τ o = 1) (κ : R) (hκ : P.parity κ = κ)
include hτ

/-- **M3 with singlets: the values.** For every finite set of indices with one index of the type `o` and every even
`κ` the effective action of the theory of the matrix entries, with the loop parameter `κ²`, is the sum over the powers
`k` of `ħ²` and `h_a` of the `ν_a` and the numbers `b` of new words and `n` of remaining singlets of
`κ^(4k + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a) W^L_{k,b,n,h}(g)(φ)`. Only finitely many terms are not zero. -/
theorem singletAction_ev_parts : (G.matrices q τ).wickAction φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd L = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (singletFactor κ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (g.actionPart φ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [singletAction_ev hd hG hq hs g φ hL hτ κ hκ, singletTotal_eq_finsum (singletAction_sorted hd hG hq hs g φ hL)]
  rfl

/-- The values of the left side of the master equation. -/
theorem singletAnomaly_ev_parts : (G.matrices q τ).wickDefect φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd L = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (singletFactor κ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (g.anomalyPart φ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [singletAnomaly_ev hd hG hq hs g φ hL hτ κ hκ, singletTotal_eq_finsum (singletAnomaly_sorted hd hG hq hs g φ hL)]
  rfl

end Values

/-! ## Statements D2 to D4 for each part -/

/-- The parts commute with the coefficient of `θ`. -/
theorem singletPart_theta {V : Type} [AddCommGroup V] [Module ℂ V] (k b n : ℕ) (h : A →₀ ℕ)
    (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)) :
    singletPart k b n h (partsTheta P y) = (coeff P.parity).lTensor V (singletPart k b n h y) := by
  rw [singletPart_apply, singletPart_apply]
  change (Coeff.monomialPart _).lTensor _ ((Coeff.mapBy (coeff P.parity)).lTensor _ (y (b + n, n))) = _
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.monomials_mapBy (coeff P.parity) c _)) _

/-- A function of the numbers of words and singlets is zero if all its parts are zero. -/
theorem SortedSinglets.eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R}
    (hy : SortedSinglets o y) (h1 : ∀ k b n h, singletPart k b n h y = 0) : y = 0 := by
  refine Finsupp.ext fun x => ?_
  by_contra hx
  refine hx (monomialExpansion.map_eq_zero_iff.mp (Finsupp.ext fun d => ?_))
  have h2 := h1 (d none) (x.1 - x.2) x.2 d.some
  rwa [singletPart_apply, Finsupp.optionElim_some, Nat.sub_add_cancel (hy.le x hx).1, ← monomialExpansion_apply] at h2

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
  (k b n : ℕ) (h : A →₀ ℕ)

section Limits

variable {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  {N : ℕ} (hN : P.ideal ^ N = ⊥) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W)
include hd hG hq

section
include hL hf hg hN

/-- **D2 with singlets, for each part.** The parts of the regulated sums converge without counterterms. -/
theorem tendsto_actionPart : Tendsto (fun ε => p (singletPart k b n h (partsAtOne o (evaluateParts
    (IntegralSum.value (regulated ε L)) (f.singletExpansion o (Names.self G) φ (wickOrder (H + T)) N))))) (𝓝[>] 0)
      (𝓝 (p (g.actionPart φ L k b n h))) :=
  tendsto_singletAction hd hG hq g φ hL hf hg hN (b + n, n)
    (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

/-- The parts of the regulated left sides of the master equation converge. -/
theorem tendsto_anomalyPart : Tendsto (fun ε => p (singletPart k b n h (partsAtOne o (evaluateParts
    (IntegralSum.value (TestIntegral.defect ε L)) (f.singletExpansion o (Names.self G) φ (masterOrder (H + T)) N)))))
      (𝓝[>] 0) (𝓝 (p (g.anomalyPart φ L k b n h))) :=
  tendsto_singletAnomaly hd hG hq g φ hL hf hg hN (b + n, n)
    (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

end

/-- **D2 at small scales, for each part.** For `L → 0` the part `W^L_{k,b,n,h}(g)(φ)` tends to the integral of the terms
of `g` with `ħ^(2k) ∏ ν_a^(h_a)`, `b` words in the other letters and `n` letters of singlets. -/
theorem actionPart_small : Tendsto (fun L => p (g.actionPart φ L k b n h)) (𝓝[>] 0)
    (𝓝 (p (singletPart k b n h (singletIntegral o (G.matrices q τ) (Names.self G) φ g.val)))) :=
  singletAction_small hd hG hq g φ (b + n, n) (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

end Limits

include hL

/-- **D3 with singlets, for each part.** The part of the left side of the master equation is minus the coefficient of
`θ` on the right in the same part of the effective action at `g + θ η^o_∞(g)`. -/
theorem anomalyPart_variation : g.anomalyPart φ L k b n h = -(coeff P.parity).lTensor _
    (SingletSpace.actionPart (g.shift (singletEta hd hG hq hs g)) φ L k b n h) := by
  refine (congrArg (singletPart k b n h) (singletAnomaly_variation hd hG hq hs g hL φ)).trans ?_
  exact (map_neg (singletPart k b n h) _).trans (congrArg Neg.neg (singletPart_theta k b n h _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with singlets.** `η^o_∞(g) = 0` if and only if all parts of the left side of the master equation are zero,
for all finite sets of indices with one index of the type `o` and all test fields, at one scale `L > 0`. -/
theorem singletEta_eq_zero_iff_parts : singletEta hd hG hq hs g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J) (k b n : ℕ) (h : A →₀ ℕ), g.anomalyPart φ L k b n h = 0 := by
  refine (singletEta_eq_zero_iff hd hG hq hs g hL).trans (forall_congr' fun I =>
    ⟨fun h1 _ τ hτ σ J _ _ _ φ k b n h => ?_, fun h1 => ?_⟩)
  · rw [SingletSpace.anomalyPart, h1 τ hτ φ, map_zero]
  · intro _ τ hτ σ J _ _ _ φ
    exact (singletAnomaly_sorted hd hG hq hs g φ hL).eq_zero fun k b n h => h1 τ hτ φ k b n h

end HTProof.Uniform
end
