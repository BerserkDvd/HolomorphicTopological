module

public import HTProof.Uniform.DefectMaster
public import HTProof.Uniform.MesonAction
public import HTProof.Uniform.MesonDefectEta
public import HTProof.Uniform.MesonDefectExpansion

/-!
# The effective action with a defect and mesons

Layer D, for statements M3, M6 and M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index,
for the fields of the bulk and of the defect. For uniform couplings with mesons `g` of the bulk and `δ` on the defect,
and for test fields `φ` and `ψ`, the effective action `mesonDefectAction g δ φ ψ L` and the left side
`mesonDefectAnomaly g δ φ ψ L` of the master equation are finitely supported functions of the number `m` of words and
the number `n` of mesons among them. They contain the graphs of the bulk, the graphs of the theory on the defect and the
graphs with vertices of both kinds.

* `mesonDefectAction_eq`, `mesonDefectAnomaly_eq`: they are the sums over the graphs for every presentation by products
  of closed words which the map `Φ` of `SPEC.md` maps to `g` and `δ`.
* `mesonDefectAction_ev`, `mesonDefectAnomaly_ev`: the values for all finite sets of indices with one index of the type
  `f` and all even `ħ`. By `mesonDefectRegulated_ev` this holds also with a cutoff.
* `tendsto_mesonDefectAction`: D2 for each number of words and mesons.
* `tendsto_mesonDefectAnomaly`, `mesonDefectAnomaly_variation`: D3. The left side of the master equation with a cutoff
  converges. The limit is the derivative of the effective action along `(η^f_∞, η^f_(Y,∞))`, in Lean minus the
  coefficient of `θ` on the right. See the remark in `Master.lean`.
* `mesonDefectEta_eq_zero_iff`: D4. Both vector fields are zero at `(g, δ)` if and only if the left side of the master
  equation is zero, for all finite sets of indices with one index of the type `f`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct Filter Topology
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι κ C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}
  {f : C} {τ : I → C} [Fintype I]

/-! ## Families of words -/

section Family

variable (f) (F : TraceFamily q (h+r) (Coeff C R)) (F' : TraceFamily (defectTypes q q' r) h (Coeff C R))
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) (N : ℕ)

/-- The regulated sum over the graphs, with the times of the edges in `[ε, L]`, by the numbers of words and mesons. -/
def TraceFamily.mesonRegulated (ε L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  F.mesonDefectSum f F' φ ψ (TestIntegral.regulated ε L) (fun d => Graph.Defect.regulated d.density L ε) wickOrder
    (wickOrientation h t r s) N

/-- The regulated left side of the master equation, by the numbers of words and mesons. -/
def TraceFamily.mesonRegulatedAnomaly (ε L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  F.mesonDefectSum f F' φ ψ (TestIntegral.defect ε L) (fun d => d.anomalyAt ε L) masterOrder
    (masterOrientation h t r s) N

/-- The sum over the graphs without the cutoff, by the numbers of words and mesons. -/
def TraceFamily.mesonDefectAction (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  F.mesonDefectSum f F' φ ψ (TestIntegral.effective L) (fun d => Graph.Defect.value d.density L) wickOrder
    (wickOrientation h t r s) N

/-- The left side of the master equation without the cutoff, by the numbers of words and mesons. -/
def TraceFamily.mesonDefectAnomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  F.mesonDefectSum f F' φ ψ (TestIntegral.insertion L) (fun d => d.anomaly L) masterOrder
    (masterOrientation h t r s) N

section Blocks

variable {K : Type} [Fintype K] (χ₀ : K → C) (j : ℕ) (c : ℂ) (hd : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
include hd hc hL

/-- On the test fields for block matrices the part of the action with `b` words without the type `f` and `n` mesons gets
the factor `(j + 1)^b c^n`. -/
theorem TraceFamily.mesonDefectAction_colour :
    F.mesonDefectAction f F' (colourField f χ₀ j c φ) (colourField f χ₀ j c ψ) N L =
      scaleMesons (j + 1) c (F.mesonDefectAction f F' φ ψ N L) :=
  TraceFamily.mesonDefectSum_colour φ ψ (TestIntegral.effective_linear (Defect.dim_pos hc) hL)
    (TestIntegral.effective_linear hd hL) (effective_zeroAtZero L) (effective_homogeneous L) c _ _ N

/-- The same factor for the left side of the master equation. -/
theorem TraceFamily.mesonDefectAnomaly_colour :
    F.mesonDefectAnomaly f F' (colourField f χ₀ j c φ) (colourField f χ₀ j c ψ) N L =
      scaleMesons (j + 1) c (F.mesonDefectAnomaly f F' φ ψ N L) :=
  TraceFamily.mesonDefectSum_colour φ ψ (TestIntegral.insertion_linear (Defect.dim_pos hc) hL)
    (TestIntegral.insertion_linear hd hL) (anomaly_zeroAtZero L) (anomaly_homogeneous L) c _ _ N

end Blocks

variable {f F F'} (hq : Opposite q G) (hq' : Opposite q' A) (hτ : sizes τ f = 1)
include hq hq' hτ

/-- **M3 with a cutoff, for a theory with a defect and with mesons.** The regulated sum for the words in the entries of
the matrices is the sum over the numbers of words and mesons of the values of the coefficients. -/
theorem mesonDefectRegulated_ev (P : Parameters R) (ε L : ℝ) :
    Finite.regulated φ ψ P.hbar (F.expand (Names.self G) P) (F'.expand (Names.defect G A) P) N ε L =
      mesonTotal f P (sizes τ) (F.mesonRegulated f F' φ ψ N ε L) :=
  (TraceFamily.mesonDefectSum_value φ ψ hq hq' hτ P _ _ _ _ N).symm

/-- The values of the regulated left side of the master equation. -/
theorem mesonDefectRegulatedAnomaly_ev (P : Parameters R) (ε L : ℝ) :
    Finite.regulatedAnomaly φ ψ P.hbar (F.expand (Names.self G) P) (F'.expand (Names.defect G A) P) N ε L =
      mesonTotal f P (sizes τ) (F.mesonRegulatedAnomaly f F' φ ψ N ε L) :=
  (TraceFamily.mesonDefectSum_value φ ψ hq hq' hτ P _ _ _ _ N).symm

variable {N} (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (hF : F.Good G.odd P (fun _ => False) (h+r+(t+s))) {g : MesonSpace q f G P (h+r+(t+s))}
  (hg : toMesons q f (F.sum G.odd) = g.val) (hF' : F'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  {δ : MesonDefectSpace q q' f G A P} (hδ : toMesons (defectTypes q q' r) f (F'.sum (theory G.odd A r).odd) = δ.val)
  (hN : F.vertexBound P ≤ N) {L : ℝ} (hL : 0 < L) (ħ : R) (he : P.parity ħ = ħ)
include hG hA hd hc hF hg hF' hδ hN hL

/-- The values of the sums over the graphs for presentations by words. -/
theorem TraceFamily.Good.mesonDefectAction_value :
    mesonTotal f (P.atLoop ħ he) (sizes τ) (F.mesonDefectAction f F' φ ψ N L) =
      FiniteCoupling.action φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L := by
  let g' : Space q G P (h+r+(t+s)) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let δ' : DefectSpace q q' G A P := ⟨F'.sum (theory G.odd A r).odd, mem_couplings_iff.mpr ⟨F', hF', rfl⟩⟩
  have h1 : g'.mesons f = g := Subtype.ext hg
  have h2 : δ'.mesons f = δ := Subtype.ext hδ
  rw [← h1, ← h2, Space.mesons_ev _ τ hτ, DefectSpace.mesons_ev τ hτ]
  refine Eq.trans ?_ (TraceFamily.Good.defectAction_value (P := P.atLoop ħ he) φ ψ hq hq' hG hA hd hc hF hF' hN hL
    (g'.ev τ ħ he) rfl (δ'.ev τ ħ he) rfl)
  exact (TraceFamily.mesonDefectSum_value φ ψ hq hq' hτ (P.atLoop ħ he) _ _ _ _ N).trans
    (TraceFamily.defectSum_value φ ψ hq hq' (P.atLoop ħ he) _ _ _ _ N).symm

theorem TraceFamily.Good.mesonDefectAnomaly_value :
    mesonTotal f (P.atLoop ħ he) (sizes τ) (F.mesonDefectAnomaly f F' φ ψ N L) =
      FiniteCoupling.anomaly φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L := by
  let g' : Space q G P (h+r+(t+s)) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let δ' : DefectSpace q q' G A P := ⟨F'.sum (theory G.odd A r).odd, mem_couplings_iff.mpr ⟨F', hF', rfl⟩⟩
  have h1 : g'.mesons f = g := Subtype.ext hg
  have h2 : δ'.mesons f = δ := Subtype.ext hδ
  rw [← h1, ← h2, Space.mesons_ev _ τ hτ, DefectSpace.mesons_ev τ hτ]
  refine Eq.trans ?_ (TraceFamily.Good.defectAnomaly_value (P := P.atLoop ħ he) φ ψ hq hq' hG hA hd hc hF hF' hN hL
    (g'.ev τ ħ he) rfl (δ'.ev τ ħ he) rfl)
  exact (TraceFamily.mesonDefectSum_value φ ψ hq hq' hτ (P.atLoop ħ he) _ _ _ _ N).trans
    (TraceFamily.defectSum_value φ ψ hq hq' (P.atLoop ħ he) _ _ _ _ N).symm

end Family

/-! ## The effective action -/

section Action

/-- The chosen presentation of a coupling on the defect. -/
theorem defectLift_family (δ : MesonDefectSpace q q' f G A P) :
    δ.lift.exists_family.choose.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t) ∧
      toMesons (defectTypes q q' r) f (δ.lift.exists_family.choose.sum (theory G.odd A r).odd) = δ.val := by
  obtain ⟨h1, h2⟩ := δ.lift.exists_family.choose_spec
  exact ⟨h1, by rw [h2]; exact congrArg Subtype.val δ.lift_mesons⟩

variable (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The effective action** of a theory with a defect and with mesons, as a function of the number of words and of the
number of mesons among them. The coefficients are polynomials in the variable `ħ` and the `ν_a`, `a ≠ f`. It is the sum
over the graphs for every presentation by words which `Φ` maps to `g` and `δ` (`mesonDefectAction_eq`). -/
def mesonDefectAction (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  g.lift.exists_family.choose.mesonDefectAction f δ.lift.exists_family.choose φ ψ
    (g.lift.exists_family.choose.vertexBound P) L

/-- **The left side of the master equation** of a theory with a defect and with mesons, as a function of the numbers of
words and mesons. -/
def mesonDefectAnomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  g.lift.exists_family.choose.mesonDefectAnomaly f δ.lift.exists_family.choose φ ψ
    (g.lift.exists_family.choose.vertexBound P) L

theorem mesonDefectAction_sorted (L : ℝ) : mesonDefectAction g δ φ ψ L ∈ sortedMesons f R (Grassmann σ) := by
  unfold mesonDefectAction TraceFamily.mesonDefectAction
  exact TraceFamily.mesonDefectSum_sorted φ ψ _ _ _ _ _

theorem mesonDefectAnomaly_sorted (L : ℝ) : mesonDefectAnomaly g δ φ ψ L ∈ sortedMesons f R (Grassmann σ) := by
  unfold mesonDefectAnomaly TraceFamily.mesonDefectAnomaly
  exact TraceFamily.mesonDefectSum_sorted φ ψ _ _ _ _ _

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (hτ : sizes τ f = 1) {L : ℝ} (hL : 0 < L)
include hd hc hL

theorem mesonDefectAction_colourField {K : Type} [Fintype K] (χ₀ : K → C) (j : ℕ) (c : ℂ) :
    mesonDefectAction g δ (colourField f χ₀ j c φ) (colourField f χ₀ j c ψ) L =
      scaleMesons (j + 1) c (mesonDefectAction g δ φ ψ L) :=
  TraceFamily.mesonDefectAction_colour f _ _ φ ψ _ χ₀ j c hd hc hL

theorem mesonDefectAnomaly_colourField {K : Type} [Fintype K] (χ₀ : K → C) (j : ℕ) (c : ℂ) :
    mesonDefectAnomaly g δ (colourField f χ₀ j c φ) (colourField f χ₀ j c ψ) L =
      scaleMesons (j + 1) c (mesonDefectAnomaly g δ φ ψ L) :=
  TraceFamily.mesonDefectAnomaly_colour f _ _ φ ψ _ χ₀ j c hd hc hL

include hG hA hq hq' hτ

/-- **M3 for pairs with mesons: the values.** For every finite set of indices with one index of the type `f` and every
even `ħ` the effective action of the theory of the matrix entries with its defect is the sum over the numbers of words
and mesons of the values of the coefficients. -/
theorem mesonDefectAction_ev (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.action φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      mesonTotal f (P.atLoop ħ he) (sizes τ) (mesonDefectAction g δ φ ψ L) :=
  ((lift_family g).1.mesonDefectAction_value φ ψ hq hq' hτ hG hA hd hc (lift_family g).2 (defectLift_family δ).1
    (defectLift_family δ).2 le_rfl hL ħ he).symm

/-- The values of the left side of the master equation. -/
theorem mesonDefectAnomaly_ev (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.anomaly φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      mesonTotal f (P.atLoop ħ he) (sizes τ) (mesonDefectAnomaly g δ φ ψ L) :=
  ((lift_family g).1.mesonDefectAnomaly_value φ ψ hq hq' hτ hG hA hd hc (lift_family g).2 (defectLift_family δ).1
    (defectLift_family δ).2 le_rfl hL ħ he).symm

section Presentation

variable {F : TraceFamily q (h+r) (Coeff C R)} (hF : F.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : toMesons q f (F.sum G.odd) = g.val) {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hF' : F'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : toMesons (defectTypes q q' r) f (F'.sum (theory G.odd A r).odd) = δ.val) {N : ℕ} (hN : F.vertexBound P ≤ N)
include hF hg hF' hδ hN

/-- **M3 for pairs with mesons: the sum over the graphs.** Every presentation by products of closed words which `Φ` maps
to `g` and `δ` gives the effective action. -/
theorem mesonDefectAction_eq : mesonDefectAction g δ φ ψ L = F.mesonDefectAction f F' φ ψ N L := by
  refine eq_of_colourFields P hτ (mesonDefectAction_sorted g δ φ ψ L) (TraceFamily.mesonDefectSum_sorted _ _ _ _ _ _ _)
    fun n c K _ χ₀ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ χ₀ n) f = 1 := sizes_flavour.trans hτ
  rw [← mesonDefectAction_colourField g δ φ ψ hd hc hL χ₀ n c,
    ← TraceFamily.mesonDefectAction_colour f F F' φ ψ N χ₀ n c hd hc hL]
  exact (mesonDefectAction_ev g δ _ _ hd hc hG hA hq hq' hτ' hL _ (P.parity.commutes ħ)).symm.trans
    (hF.mesonDefectAction_value _ _ hq hq' hτ' hG hA hd hc hg hF' hδ hN hL _ (P.parity.commutes ħ)).symm

/-- **M3 for pairs with mesons: the sum over the graphs for the left side of the master equation.** -/
theorem mesonDefectAnomaly_eq : mesonDefectAnomaly g δ φ ψ L = F.mesonDefectAnomaly f F' φ ψ N L := by
  refine eq_of_colourFields P hτ (mesonDefectAnomaly_sorted g δ φ ψ L)
    (TraceFamily.mesonDefectSum_sorted _ _ _ _ _ _ _) fun n c K _ χ₀ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ χ₀ n) f = 1 := sizes_flavour.trans hτ
  rw [← mesonDefectAnomaly_colourField g δ φ ψ hd hc hL χ₀ n c,
    ← TraceFamily.mesonDefectAnomaly_colour f F F' φ ψ N χ₀ n c hd hc hL]
  exact (mesonDefectAnomaly_ev g δ _ _ hd hc hG hA hq hq' hτ' hL _ (P.parity.commutes ħ)).symm.trans
    (hF.mesonDefectAnomaly_value _ _ hq hq' hτ' hG hA hd hc hg hF' hδ hN hL _ (P.parity.commutes ħ)).symm

/-! ### Limits -/

variable (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] (p : Response σ (Coeff C R) →ₗ[ℂ] V)

/-- **D2 with a defect and mesons.** For each number of words and mesons the regulated sums converge without
counterterms. -/
theorem tendsto_mesonDefectAction : Tendsto (fun ε => p (F.mesonRegulated f F' φ ψ N ε L x)) (𝓝[>] 0)
    (𝓝 (p (mesonDefectAction g δ φ ψ L x))) := by
  rw [mesonDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hτ hL hF hg hF' hδ hN]
  have h1 := IntegralSum.cutoff (F.mesonExpansion f (Names.self G) φ (wickOrder (h+r+(t+s))) N x) p
    (Defect.dim_pos hc) hL
  have h2 := IntegralSum.cutoff (F'.mesonExpansion (G := theory G.odd A r) f (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N x) p hd hL
  have h3 := Series.limit (F.mesonMixedExpansion f G A F' (ambientTest _ _ φ ψ) (wickOrientation h t r s) N x) p hc hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_mesonDefectAnomaly : Tendsto (fun ε => p (F.mesonRegulatedAnomaly f F' φ ψ N ε L x)) (𝓝[>] 0)
    (𝓝 (p (mesonDefectAnomaly g δ φ ψ L x))) := by
  rw [mesonDefectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hτ hL hF hg hF' hδ hN]
  have h1 := IntegralSum.ward (F.mesonExpansion f (Names.self G) φ (masterOrder (h+r+(t+s))) N x) p
    (Defect.dim_pos hc) hL
  have h2 := IntegralSum.ward (F'.mesonExpansion (G := theory G.odd A r) f (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (masterOrder (h+t)) N x) p hd hL
  have h3 := Series.anomaly_limit (F.mesonMixedExpansion f G A F' (ambientTest _ _ φ ψ) (masterOrientation h t r s) N x)
    p hc hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

end Presentation

end Action

/-! ## The master equation -/

section Master

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P)

/-- The lifts of the shifted couplings. -/
theorem shift_lifts : g.shift (mesonEta (Defect.dim_pos hc) hG hq g) =
    (g.lift.shift (eta (Defect.dim_pos hc) hG hq g.lift)).mesons f ∧ δ.shift (mesonDefectEta hd hc hA hq hq' g δ) =
      (δ.lift.shift (defectEta hd hc hA hq hq' g.lift δ.lift)).mesons f := by
  constructor
  · rw [Space.mesons_shift, g.lift_mesons]
    rfl
  · rw [DefectSpace.mesons_shift, δ.lift_mesons]
    rfl

variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) {L : ℝ}
  (hL : 0 < L)
include hL

/-- The value of the effective action at `(g + θ η^f_∞(g), δ + θ η^f_(Y,∞)(g, δ))`. -/
theorem mesonDefectAction_shift_value (hτ : sizes τ f = 1) (ħ : R) (he : P.parity ħ = ħ) : (coeff P.parity).lTensor _
    (FiniteCoupling.action (P := (P.atLoop ħ he).extend) φ ψ ((G.matrices q τ).shiftCoupling (P.atLoop ħ he)
      (g.ev τ ħ he) (bulkEta (matrices_compatible q τ hG) (Defect.dim_pos hc) (g.ev τ ħ he)))
        ((δ.ev τ ħ he).shift (FiniteCoupling.eta hd hc (g.ev τ ħ he) (δ.ev τ ħ he))) L) =
      mesonTotal f (P.atLoop ħ he) (sizes τ) (partsTheta P (mesonDefectAction
        (g.shift (mesonEta (Defect.dim_pos hc) hG hq g)) (δ.shift (mesonDefectEta hd hc hA hq hq' g δ)) φ ψ L)) := by
  have h1 : g.ev τ ħ he = g.lift.ev τ ħ he := by rw [← Space.mesons_ev (f := f) _ τ hτ, g.lift_mesons]
  have h2 : δ.ev τ ħ he = δ.lift.ev τ ħ he := by rw [← DefectSpace.mesons_ev (f := f) τ hτ, δ.lift_mesons]
  let Q := P.atLoop ħ he
  obtain ⟨h3, h4⟩ := shift_lifts hd hc hG hA hq hq' g δ
  let g' := g.lift.shift (eta (Defect.dim_pos hc) hG hq g.lift)
  let δ' := δ.lift.shift (defectEta hd hc hA hq hq' g.lift δ.lift)
  rw [h1, h2, defectAction_shift_value hd hc hG hA hq hq' g.lift δ.lift φ ψ hL ħ he, h3, h4]
  refine (boundaryTotal_mapWordsBy (P := Q.extend) (P' := Q) (coeff_hbar Q) (sizes τ)
    (defectAction g' δ' φ ψ L)).trans (Eq.trans ?_ (mesonTotal_mapBy (P := Q.extend) (P' := Q) (coeff_hbar Q) (sizes τ)
      (mesonDefectAction (g'.mesons f) (δ'.mesons f) φ ψ L)).symm)
  refine congrArg _ ?_
  have h5 := mesonDefectAction_ev (P := P.extend) (g'.mesons f) (δ'.mesons f) φ ψ hd hc hG hA hq hq' hτ hL
    (base P.parity ħ) Q.extend.even
  refine (defectAction_ev (P := P.extend) g' δ' φ ψ hd hc hG hA hq hq' hL (base P.parity ħ)
    Q.extend.even).symm.trans (Eq.trans ?_ h5)
  exact congrArg₂ (fun x y => FiniteCoupling.action (P := Q.extend) φ ψ x y L)
    (Space.mesons_ev (P := P.extend) (f := f) g' τ hτ (base P.parity ħ) Q.extend.even).symm
      (DefectSpace.mesons_ev (P := P.extend) (f := f) τ hτ (base P.parity ħ) Q.extend.even δ').symm

/-- **D3 with a defect and mesons.** For each number of words and mesons the left side of the master equation is minus
the coefficient of `θ` on the right in the effective action at `(g + θ η^f_∞(g), δ + θ η^f_(Y,∞)(g, δ))`. -/
theorem mesonDefectAnomaly_variation (hτ : sizes τ f = 1) : mesonDefectAnomaly g δ φ ψ L =
    -partsTheta P (mesonDefectAction (g.shift (mesonEta (Defect.dim_pos hc) hG hq g))
      (δ.shift (mesonDefectEta hd hc hA hq hq' g δ)) φ ψ L) := by
  refine eq_of_colourFields P hτ (mesonDefectAnomaly_sorted g δ φ ψ L)
    (sortedMesons_neg (sortedMesons_theta (mesonDefectAction_sorted _ _ φ ψ L))) fun n c K _ χ₀ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ χ₀ n) f = 1 := sizes_flavour.trans hτ
  rw [map_neg, map_neg, scaleMesons_map, ← mesonDefectAnomaly_colourField g δ φ ψ hd hc hL χ₀ n c,
    ← mesonDefectAction_colourField (P := P.extend) _ _ φ ψ hd hc hL χ₀ n c]
  let φ' := colourField f χ₀ n c φ
  let ψ' := colourField f χ₀ n c ψ
  have h1 := mesonDefectAnomaly_ev g δ φ' ψ' hd hc hG hA hq hq' hτ' hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  have h2 := mesonDefectAction_shift_value hd hc hG hA hq hq' g δ φ' ψ' hL hτ' (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  refine h1.symm.trans (Eq.trans ?_ (congrArg Neg.neg h2))
  exact (Defect.offShell (G.matrices q (colourTypes f τ χ₀ n)) (A.matrices q' (colourTypes f τ χ₀ n)) hd hc
    (matrices_compatible q _ hG) (matrices_compatible q' _ hA) (P.atLoop (algebraMap ℂ R ħ) (P.parity.commutes ħ))
      (g.ev _ _ (P.parity.commutes ħ)) (δ.ev _ _ (P.parity.commutes ħ))).ward φ' ψ' L hL

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with a defect and mesons.** Both vector fields are zero at `(g, δ)` if and only if the left side of the master
equation is zero for all numbers of words and mesons, for all finite sets of indices with one index of the type `f` and
all test fields, at one scale `L > 0`. -/
theorem mesonDefectEta_eq_zero_iff : mesonEta (Defect.dim_pos hc) hG hq g = 0 ∧
    mesonDefectEta hd hc hA hq hq' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C), sizes τ f = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J),
          mesonDefectAnomaly g δ φ ψ L = 0 := by
  refine (mesonDefectSolution_iff hd hc hA hq hq' hG g δ).trans
    ⟨fun h1 I _ τ hτ σ J _ _ _ φ ψ => ?_, fun h1 I _ τ ħ he hτ => ?_⟩
  · refine eq_of_colourFields P hτ (mesonDefectAnomaly_sorted g δ φ ψ L) (zero_mem _) fun n c K _ χ₀ ħ _ => ?_
    have hτ' : sizes (colourTypes f τ χ₀ n) f = 1 := sizes_flavour.trans hτ
    rw [map_zero, map_zero, ← mesonDefectAnomaly_colourField g δ φ ψ hd hc hL χ₀ n c]
    refine (mesonDefectAnomaly_ev g δ (colourField f χ₀ n c φ) (colourField f χ₀ n c ψ) hd hc hG hA hq hq' hτ' hL
      (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm.trans ?_
    exact (Defect.solution_iff _ _ hd hc (matrices_compatible q _ hG) (matrices_compatible q' _ hA) _ _ _ L hL).mp
      (h1 _ _ _ (P.parity.commutes ħ) hτ') _ _
  · refine (Defect.solution_iff _ _ hd hc (matrices_compatible q _ hG) (matrices_compatible q' _ hA) _ _ _ L hL).mpr ?_
    intro σ J _ _ _ φ ψ
    rw [mesonDefectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hτ hL ħ he, h1 I τ hτ φ ψ, map_zero]

end Master

end HTProof.Uniform
end
