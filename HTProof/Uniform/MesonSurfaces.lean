module

public import HTProof.Uniform.MesonAction
public import HTProof.Uniform.MesonParts
public import HTProof.Uniform.SingletSurfaces

/-!
# The effective action with mesons, by powers of `ħ`, words and mesons

Layer D, statement M3 of `SPEC.md`, section 8, for the uniform couplings with mesons of M9. For such a coupling `g` and
a test field `φ` for the entries of the matrices `g.actionPart φ L k b n h` is the part `W^L_{k,b,n,h}(g)(φ)` of the
effective action: the coefficient of `ħ^k ∏ ν_a^(h_a)` in the sum over the graphs with `b` new words without the type
`f` and `n` mesons. The powers of `ħ` and `ν_a` in the coefficients of `g` are included. The parts of the left side of
the master equation are `g.anomalyPart φ L k b n h`.

* `mesonAction_ev_parts`, `mesonAnomaly_ev_parts`: for every finite set of indices with one index of the type `f` and
  every even `ħ` the effective action of the theory of the matrix entries is the sum over `k`, `b`, `n` and `h` of
  `ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(h_a)` times the parts.
* `mesonRegulated_ev_parts`: this holds also with a cutoff, for the sums which belong to a presentation of `g` by
  products of mesons and closed words.
* `tendsto_mesonActionPart`, `mesonActionPart_small`: statement D2 for each part.
* `tendsto_mesonAnomalyPart`, `mesonAnomalyPart_variation`: statement D3 for each part.
* `mesonEta_eq_zero_iff_parts`: statement D4. `η^f_∞(g) = 0` if and only if all parts of the left side of the master
  equation are zero, at one scale `L > 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι ν A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {f : A} {H T : ℕ} {R : Type}
  [Ring R] [Algebra ℂ R] {G : PairingData ι H T} {P : Parameters R} {τ : I → A} [Fintype I]

/-! ## Presentations by products of mesons -/

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The words in the entries of the matrices** for a family of products of mesons are those for the family in which
the mesons of each product are joined to one closed word, with the same coefficients. -/
theorem TraceFamily.Mesonic.join_expand {odd : ι → Bool} {o : ν → Bool} {F : TraceFamily q H (Coeff A R)}
    (hF : F.Mesonic f) (e : Names q τ odd o) (hτ : sizes τ f = 1) (P : Parameters R) :
    (F.join f).expand e P = F.expandWith e (F.mesonCoeff f P (sizes τ)) := by
  have h1 (i : F.Index) (p : Typed τ (q.src ∘ (F.word i).label)) :
      ((F.word i).join f).entry e p = (F.word i).entry e p := by
    have h := entries_same hτ (F.word i).closed
      (exists_join (rowsOf q f (F.word i).label) (F.word i).next).choose_spec.1 p
    exact congrArg (fun y => (⟨(F.word i).len, (F.word i).pos, e.name ∘ y, (F.word i).jet⟩ : JetWord ν H)) h
  have h2 (i : F.Index) : P.hbar ^ (((F.word i).join f).words - 1) * Coeff.value P (sizes τ)
      (Coeff.unfold f (F.coeff i)) = F.mesonCoeff f P (sizes τ) i := by
    have h3 : Function.update (sizes τ) f 1 = sizes τ := by rw [← hτ, Function.update_eq_self]
    rw [(F.word i).join_exponent (hF i).1, TraceFamily.mesonCoeff, mesonWeight_apply, Coeff.loopValue, h3]
    rfl
  unfold TraceFamily.expand TraceFamily.expandWith
  congr 1
  · exact funext fun x => h1 x.1 x.2
  · exact funext fun x => h2 x.1

/-! ## The parts of the effective action -/

namespace MesonSpace

variable (g : MesonSpace q f G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (L : ℝ) (k b n : ℕ)
  (h : A →₀ ℕ)

/-- **The part `W^L_{k,b,n,h}(g)(φ)` of the effective action**: the coefficient of `ħ^k ∏ ν_a^(h_a)`, for `b` new words
without the type `f` and `n` mesons. -/
def actionPart : Response σ R := singletPart k b n h (g.action φ L)

/-- **The part of the left side of the master equation**: the coefficient of `ħ^k ∏ ν_a^(h_a)`, for `b` new words
without the type `f` and `n` mesons. -/
def anomalyPart : Response σ R := singletPart k b n h (g.anomaly φ L)

end MesonSpace

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

section Values

variable (hτ : sizes τ f = 1) (φ : TestField (G.matrices q τ).odd H T σ J)
include hq hτ

/-- **M3 with mesons and with a cutoff.** Let `F` be a family of products of mesons and closed words without the type
`f`. For every function `v` of the graphs, for example the regulated integral, every finite set of indices with one
index of the type `f` and every even `ħ` the sum over the graphs in the theory of the matrix entries is the sum over the
powers `k` of `ħ` and `h_a` of the `ν_a` and the numbers `b` of new words without the type `f` and `n` of mesons of
`ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(h_a)` times the parts of the sum over the graphs for the words without indices, in
which the mesons at each vertex are joined to one closed word. -/
theorem mesonRegulated_ev_parts {F : TraceFamily q H (Coeff A R)} (hF : F.Mesonic f) (P : Parameters R)
    (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ) :
    IntegralSum.value v ((G.matrices q τ).weightedExpansion φ P.hbar
      (F.expandWith (Names.self G) (F.mesonCoeff f P (sizes τ))).word
        (F.expandWith (Names.self G) (F.mesonCoeff f P (sizes τ))).parity
          (F.expandWith (Names.self G) (F.mesonCoeff f P (sizes τ))).coeff s N) =
      ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
        (mesonFactor P.hbar (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _ (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2
          (evaluateParts (IntegralSum.value v) ((F.join f).mesonExpansion f (Names.self G) φ s N))) := by
  rw [← hF.join_expand (Names.self G) hτ P, mesonRegulated_ev hq (F.join f) hτ P φ v s N]
  exact mesonTotal_eq_finsum P (sizes τ) (TraceFamily.mesonExpansion_sorted _ _ _ _ _ _)

include hd hG

variable (g : MesonSpace q f G P (H + T)) {L : ℝ} (hL : 0 < L) (ħ : R) (he : P.parity ħ = ħ)
include hL

/-- **M3 with mesons: the values.** For every finite set of indices with one index of the type `f` and every even `ħ`
the effective action of the theory of the matrix entries is the sum over the powers `k` of `ħ` and `h_a` of the `ν_a`
and the numbers `b` of new words without the type `f` and `n` of mesons of
`ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(h_a) W^L_{k,b,n,h}(g)(φ)`. Only finitely many terms are not zero. -/
theorem mesonAction_ev_parts : (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he)
    (matrices_compatible q τ hG) hd L = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (mesonFactor ħ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (g.actionPart φ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [mesonAction_ev hd hG hq g hτ φ hL ħ he]
  exact mesonTotal_eq_finsum (P.atLoop ħ he) (sizes τ) (g.action_sorted φ L)

/-- The values of the left side of the master equation. -/
theorem mesonAnomaly_ev_parts : (G.matrices q τ).wickDefect φ (P.atLoop ħ he) (g.ev τ ħ he)
    (matrices_compatible q τ hG) hd L = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (mesonFactor ħ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (g.anomalyPart φ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [mesonAnomaly_ev hd hG hq g hτ φ hL ħ he]
  exact mesonTotal_eq_finsum (P.atLoop ħ he) (sizes τ) (g.anomaly_sorted φ L)

end Values

/-! ## Statements D2 to D4 for each part -/

section Limits

variable (g : MesonSpace q f G P (H + T)) (hτ : sizes τ f = 1) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ}
  (hL : 0 < L) (k b n : ℕ) (h : A →₀ ℕ) {F : TraceFamily q H (Coeff A R)}
  (hF : F.Good G.odd P (fun _ => False) (H + T)) (hg : toMesons q f (F.sum G.odd) = g.val) {N : ℕ}
  (hN : P.ideal ^ N = ⊥) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W)
include hd hG hq hτ hL hF hg hN

/-- **D2 with mesons, for each part.** The parts of the regulated sums converge without counterterms. -/
theorem tendsto_mesonActionPart : Tendsto (fun ε => p (singletPart k b n h (evaluateParts
    (IntegralSum.value (regulated ε L)) (F.mesonExpansion f (Names.self G) φ (wickOrder (H + T)) N)))) (𝓝[>] 0)
      (𝓝 (p (g.actionPart φ L k b n h))) :=
  tendsto_mesonAction hd hG hq g hτ φ hL hF hg hN (b + n, n)
    (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

/-- The parts of the regulated left sides of the master equation converge. -/
theorem tendsto_mesonAnomalyPart : Tendsto (fun ε => p (singletPart k b n h (evaluateParts
    (IntegralSum.value (TestIntegral.defect ε L))
      (F.mesonExpansion f (Names.self G) φ (masterOrder (H + T)) N)))) (𝓝[>] 0)
      (𝓝 (p (g.anomalyPart φ L k b n h))) :=
  tendsto_mesonAnomaly hd hG hq g hτ φ hL hF hg hN (b + n, n)
    (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

end Limits

/-! ### Small scales -/

section Small

variable {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (φ : TestField F.odd H T σ J) (hτ : sizes τ f = 1)
include hτ

/-- The term without edges for a product of mesons does not change if they are joined to one closed word. -/
theorem vertexSum_join (X : TraceWord q H) (c : Coeff A R) : vertexSum e φ (X.join f) c = vertexSum e φ X c :=
  traceSum_same hτ X.closed (exists_join (rowsOf q f X.label) X.next).choose_spec.1
    fun y => φ.vertexTerm c ⟨X.len, X.pos, e.name ∘ y, X.jet⟩

omit hτ in
/-- A linear map of the coefficients in the terms without edges. -/
theorem mapSum_vertexSum (u : Coeff A R →ₗ[ℂ] Coeff A R) (X : TraceWord q H) (c : Coeff A R) :
    mapSum u (vertexSum e φ X c) = vertexSum e φ X (u c) := by
  refine (traceSum_map _ _ (mapSum u).toAddMonoidHom _).trans (Finset.sum_congr rfl fun r _ => ?_)
  change mapSum u (φ.vertexTerm _ _) = φ.vertexTerm _ _
  rw [vertexTerm_coefficient, mapSum_coefficientMap, ← vertexTerm_coefficient]

/-- The integral of a family of products of mesons is the value of the terms without edges. -/
theorem value_bare_mesons {F' : TraceFamily q H (Coeff A R)} (hF : F'.Mesonic f) (s : ℕ → ℂ) (N : ℕ) :
    evaluateParts (IntegralSum.value bare) ((F'.join f).mesonExpansion f e φ s N) =
      s 0 • singletIntegral f F e φ (F'.sum G.odd) := by
  have h {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t c) (p : Matching (JetWord.owner (lists x))) :
      IntegralSum.value bare (surfaceTerm (R := R) G e φ x t c p) = 0 := by
    unfold surfaceTerm
    split_ifs with hp
    · rw [map_smul]
      refine smul_eq_zero_of_right _ ((traceSum_map _ _ (IntegralSum.value bare).toAddMonoidHom _).trans ?_)
      exact Finset.sum_eq_zero fun r _ => TestField.edgePolynomial_bare _ _ _ _ _ _ _ _
    · exact map_zero _
  unfold TraceFamily.mesonExpansion
  simp only [map_add, map_smul, map_sum, evaluateParts_single, value_mapSum, h, map_zero, smul_zero,
    Finsupp.single_zero, Finset.sum_const_zero, add_zero, TraceFamily.sum]
  refine congrArg (s 0 • ·) (Finset.sum_congr rfl fun i _ => ?_)
  let X := F'.word i
  rw [← value_vertexSinglets f e φ X (F'.coeff i), ← value_mapSum]
  have h1 : mesonKey q f (X.join f).label (X.join f).next = (X.words, singlets f (q.src ∘ X.label)) := by
    have h2 : cut (rowsOf q f X.label) (X.join f).next = X.next :=
      (SameUpToStops.symm (exists_join (rowsOf q f X.label) X.next).choose_spec.1).cut_eq (hF i).1
    refine Prod.ext (congrArg cycleCount h2) ?_
    rw [singlets_rowsOf]
    rfl
  refine congrArg₂ Finsupp.single h1 (congrArg _ ?_)
  change mapSum (foldAt f ((X.join f).flavourWords f - 1)) (vertexSum e φ (X.join f) (Coeff.unfold f (F'.coeff i))) = _
  rw [vertexSum_join e φ hτ, mapSum_vertexSum, foldAt_apply, X.join_flavourWords, Coeff.loop_zero, one_mul,
    Coeff.fold_unfold (hF i).2]

include hd hG hq

/-- **D2 at small scales, for `m` words and `n` mesons.** For `L → 0` the part of the effective action with `m` words,
among them `n` mesons, tends to the integral of the terms of `g` with these numbers. -/
theorem mesonAction_small (g : MesonSpace q f G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (x : ℕ × ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (p : Response σ (Coeff A R) →ₗ[ℂ] V) : Tendsto (fun L => p (g.action φ L x)) (𝓝[>] 0)
      (𝓝 (p (singletIntegral f (G.matrices q τ) (Names.self G) φ g.val x))) := by
  obtain ⟨F, hF, h1, h2⟩ := g.exists_family
  have h := value_bare_mesons (Names.self G) φ hτ h1 (wickOrder (H + T)) P.bound
  rw [wickOrder_zero, one_smul, h2] at h
  rw [← h]
  refine (IntegralSum.small ((F.join f).mesonExpansion f (Names.self G) φ (wickOrder (H + T)) P.bound x) p hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [mesonAction_eq hd hG hq g hτ φ hL hF.join (h1.toMesons_join.trans h2) P.nil]
  rfl

/-- **D2 at small scales, for each part.** For `L → 0` the part `W^L_{k,b,n,h}(g)(φ)` tends to the integral of the terms
of `g` with `ħ^k ∏ ν_a^(h_a)`, `b` words without the type `f` and `n` mesons. -/
theorem mesonActionPart_small (g : MesonSpace q f G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J)
    (k b n : ℕ) (h : A →₀ ℕ) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) : Tendsto (fun L => p (g.actionPart φ L k b n h)) (𝓝[>] 0)
      (𝓝 (p (singletPart k b n h (singletIntegral f (G.matrices q τ) (Names.self G) φ g.val)))) :=
  mesonAction_small hd hG hq hτ g φ (b + n, n) (p.comp ((Coeff.monomialPart (h.optionElim k)).lTensor _))

end Small

/-! ### The master equation -/

section Master

variable (g : MesonSpace q f G P (H + T)) {L : ℝ} (hL : 0 < L)
include hL

/-- **D3 with mesons, for each part.** The part of the left side of the master equation is minus the coefficient of `θ`
on the right in the same part of the effective action at `g + θ η^f_∞(g)`. -/
theorem mesonAnomalyPart_variation (hτ : sizes τ f = 1) (φ : TestField (G.matrices q τ).odd H T σ J) (k b n : ℕ)
    (h : A →₀ ℕ) : g.anomalyPart φ L k b n h = -(coeff P.parity).lTensor _
      (MesonSpace.actionPart (g.shift (mesonEta hd hG hq g)) φ L k b n h) := by
  refine (congrArg (singletPart k b n h) (mesonAnomaly_variation hd hG hq g hτ φ hL)).trans ?_
  exact (map_neg (singletPart k b n h) _).trans (congrArg Neg.neg (singletPart_theta k b n h _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with mesons.** `η^f_∞(g) = 0` if and only if all parts of the left side of the master equation are zero, for
all finite sets of indices with one index of the type `f` and all test fields, at one scale `L > 0`. -/
theorem mesonEta_eq_zero_iff_parts : mesonEta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ f = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J) (k b n : ℕ) (h : A →₀ ℕ), g.anomalyPart φ L k b n h = 0 := by
  refine (mesonEta_eq_zero_iff hd hG hq g hL).trans (forall_congr' fun I =>
    ⟨fun h1 _ τ hτ σ J _ _ _ φ k b n h => ?_, fun h1 => ?_⟩)
  · rw [MesonSpace.anomalyPart, h1 τ hτ φ, map_zero]
  · intro _ τ hτ σ J _ _ _ φ
    exact sortedMesons_eq_zero (g.anomaly_sorted φ L) fun k b n h => h1 τ hτ φ k b n h

end Master

end HTProof.Uniform
end
