module

public import HTProof.Uniform.Master
public import HTProof.Uniform.MesonEta
public import HTProof.Uniform.MesonExpansion
public import HTProof.Uniform.SingletAction

/-!
# The effective action of a uniform coupling with mesons

Layer D, for statements M3 and M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. Let
`g` be a uniform coupling with mesons, and let `φ` be a test field for the entries of the matrices, for a finite set of
indices with one index of the type `f`. The effective action `g.action φ L` is a finitely supported function of the
number `m` of words and the number `n` of mesons among them. The coefficients are polynomials in the variable `ħ` and
the `ν_a`. The left side `g.anomaly φ L` of the master equation has the same form.

* `mesonAction_eq`, `mesonAnomaly_eq`: they are the sums over the connected graphs for every presentation by products of
  closed words which the map `Φ` of `SPEC.md` maps to `g`, for example if the mesons of each term are joined to one
  closed word. The new words are cut into mesons.
* `mesonAction_ev`, `mesonAnomaly_ev`: for every even `ħ` they give the effective action and the left side of the master
  equation of the theory of the matrix entries. By `mesonRegulated_ev` this holds also with a cutoff.
* `tendsto_mesonAction`: D2 for each number of words and mesons.
* `tendsto_mesonAnomaly`, `mesonAnomaly_variation`: D3. The left side of the master equation with a cutoff converges.
  The limit is the derivative of the effective action along `η^f_∞`, in Lean minus the coefficient of `θ` on the right.
  See the remark in `Master.lean`.
* `mesonEta_eq_zero_iff`: D4. `η^f_∞(g) = 0` if and only if the left side of the master equation is zero, for all finite
  sets of indices with one index of the type `f`.

The statements for each number of words and mesons follow from those for the sums, because these numbers can be
separated by block matrices (`eq_zero_of_colours`). -/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {f : A} {H T : ℕ} {R S : Type}
  [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {G : PairingData ι H T} {P : Parameters R}

/-! ## Functions of the numbers of words and mesons -/

section Parts

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem mapParts_single (u : V →ₗ[ℂ] W) (x : ℕ × ℕ) (v : V) :
    mapParts u (Finsupp.single x v) = Finsupp.single x (u v) := Finsupp.mapRange_single (hf := map_zero u)

theorem scaleMesons_map (c : ℕ) (t : ℂ) (u : V →ₗ[ℂ] W) (y : ℕ × ℕ →₀ V) :
    scaleMesons c t (mapParts u y) = mapParts u (scaleMesons c t y) := by
  refine LinearMap.congr_fun (f := (scaleMesons c t).comp (mapParts u)) (g := (mapParts u).comp (scaleMesons c t))
    (Finsupp.lhom_ext fun x v => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scaleMesons_single, map_smul, mapParts_single, scaleMesons_single]

/-- The sums over the numbers of words and mesons and a linear map of the parameters. -/
theorem mesonTotal_mapBy {P : Parameters R} {P' : Parameters S} {u : R →ₗ[ℂ] S}
    (hu : ∀ r, u (P.hbar * r) = P'.hbar * u r) (N : A → ℕ) (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) :
    mesonTotal f P' N (mapParts ((Coeff.mapBy u).lTensor V) y) = u.lTensor V (mesonTotal f P N y) := by
  refine LinearMap.congr_fun (f := (mesonTotal f P' N).comp (mapParts ((Coeff.mapBy u).lTensor V)))
    (g := (u.lTensor V).comp (mesonTotal f P N)) (Finsupp.lhom_ext fun x v => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapParts_single, mesonTotal, mesonTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  refine LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => ?_)) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mesonWeight_apply, mesonWeight_apply, Coeff.loopValue_mapBy hu,
    map_hbar_pow hu]

/-- The coefficient of `θ` respects the conditions of `sortedMesons`. -/
theorem sortedMesons_theta {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)}
    (hy : y ∈ sortedMesons f (OddExtension.Ext P.parity) V) : partsTheta P y ∈ sortedMesons f R V := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · change (Coeff.mapBy (coeff P.parity)).lTensor V (y x) = 0
    rw [hy.1 x hx, map_zero]
  · change mapAtOne f ((Coeff.mapBy (coeff P.parity)).lTensor V (y x)) = (Coeff.mapBy (coeff P.parity)).lTensor V (y x)
    rw [mapAtOne_mapBy]
    exact congrArg _ (hy.2 x)

end Parts

variable {τ : I → A} [Fintype I]

/-! ## The effective action -/

namespace MesonSpace

variable (g : MesonSpace q f G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J)

/-- **The effective action** of a uniform coupling with mesons, as a function of the number of words and of the number
of mesons among them. The coefficients are polynomials in the variable `ħ` and the `ν_a`, `a ≠ f`. It is the sum over
the connected graphs for every presentation by words which `Φ` maps to `g` (`mesonAction_eq`). -/
def action (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff A R) := evaluateParts (IntegralSum.value (effective L))
  (g.lift.exists_family.choose.mesonExpansion f (Names.self G) φ (wickOrder (H + T)) P.bound)

/-- **The left side of the master equation**, as a function of the numbers of words and mesons. -/
def anomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff A R) := evaluateParts (IntegralSum.value (insertion L))
  (g.lift.exists_family.choose.mesonExpansion f (Names.self G) φ (masterOrder (H + T)) P.bound)

theorem action_sorted (L : ℝ) : g.action φ L ∈ sortedMesons f R (Grassmann σ) :=
  TraceFamily.mesonExpansion_sorted _ _ _ _ _ _

theorem anomaly_sorted (L : ℝ) : g.anomaly φ L ∈ sortedMesons f R (Grassmann σ) :=
  TraceFamily.mesonExpansion_sorted _ _ _ _ _ _

end MesonSpace

omit [LinearOrder σ] [Fintype σ] in
/-- **Functions of the numbers of words and mesons are equal** if they have the properties of `sortedMesons` and their
values are equal on all test fields for block matrices. -/
theorem eq_of_colourFields (P : Parameters R) (hτ : sizes τ f = 1) {y y' : ℕ × ℕ →₀ Response σ (Coeff A R)}
    (hy : y ∈ sortedMesons f R (Grassmann σ)) (hy' : y' ∈ sortedMesons f R (Grassmann σ))
    (h : ∀ (n : ℕ) (t : ℂ) (K : Type) [Fintype K] (κ : K → A) (ħ : ℂ), ħ ≠ 0 →
      mesonTotal f (P.atNumber ħ) (sizes (colourTypes f τ κ n)) (scaleMesons (n + 1) t y) =
        mesonTotal f (P.atNumber ħ) (sizes (colourTypes f τ κ n)) (scaleMesons (n + 1) t y')) : y = y' := by
  have h1 := sortedMesons_sub hy hy'
  refine sub_eq_zero.mp (eq_zero_of_colours P τ hτ _ h1.2 (fun x hx => (sortedMesons_le h1 x hx).1)
    fun n t K _ κ ħ h0 => ?_)
  rw [map_sub, map_sub, sub_eq_zero]
  exact h n t K κ ħ h0

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
include hq

/-- **M3 with mesons and with a cutoff: the values.** For every family of products of closed words, every function `v`
of the graphs, for example the regulated integral, every finite set of indices with one index of the type `f` and every
even `ħ`, the sum over the graphs in the theory of the matrix entries is the sum over the numbers of words and mesons of
the values of the coefficients. -/
theorem mesonRegulated_ev (F : TraceFamily q H (Coeff A R)) (hτ : sizes τ f = 1) (P : Parameters R)
    (φ : TestField (G.matrices q τ).odd H T σ J) (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ) :
    IntegralSum.value v ((G.matrices q τ).weightedExpansion φ P.hbar (F.expand (Names.self G) P).word
      (F.expand (Names.self G) P).parity (F.expand (Names.self G) P).coeff s N) =
        mesonTotal f P (sizes τ) (evaluateParts (IntegralSum.value v) (F.mesonExpansion f (Names.self G) φ s N)) := by
  rw [F.mesonExpansion_eq (F := G.matrices q τ) (Names.self G) φ (Names.self_respects G τ) hq hτ P s N, value_mesonSum]

namespace TraceFamily.Good

variable {F : TraceFamily q H (Coeff A R)} (hF : F.Good G.odd P (fun _ => False) (H + T))
  {g : MesonSpace q f G P (H + T)} (hg : toMesons q f (F.sum G.odd) = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) {L : ℝ}
  (hL : 0 < L) (hτ : sizes τ f = 1) (φ : TestField (G.matrices q τ).odd H T σ J) (ħ : R) (he : P.parity ħ = ħ)
include hF hg hN hL hτ

theorem meson_action_value : mesonTotal f (P.atLoop ħ he) (sizes τ) (evaluateParts (IntegralSum.value (effective L))
    (F.mesonExpansion f (Names.self G) φ (wickOrder (H + T)) N)) = (G.matrices q τ).wickAction φ (P.atLoop ħ he)
      (g.ev τ ħ he) (matrices_compatible q τ hG) hd L := by
  let g' : Space q G P (H + T) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  have h : g'.mesons f = g := Subtype.ext hg
  rw [← mesonRegulated_ev hq F hτ (P.atLoop ħ he), regulated_ev hq, hF.action_value hd hG hq (g := g') rfl hN hL φ ħ he,
    ← h, Space.mesons_ev _ τ hτ]

theorem meson_anomaly_value : mesonTotal f (P.atLoop ħ he) (sizes τ) (evaluateParts (IntegralSum.value (insertion L))
    (F.mesonExpansion f (Names.self G) φ (masterOrder (H + T)) N)) = (G.matrices q τ).wickDefect φ (P.atLoop ħ he)
      (g.ev τ ħ he) (matrices_compatible q τ hG) hd L := by
  let g' : Space q G P (H + T) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  have h : g'.mesons f = g := Subtype.ext hg
  rw [← mesonRegulated_ev hq F hτ (P.atLoop ħ he), regulated_ev hq, hF.anomaly_value hd hG hq (g := g') rfl hN hL φ ħ
    he, ← h, Space.mesons_ev _ τ hτ]

end TraceFamily.Good

omit hq in
/-- The chosen presentation. -/
theorem lift_family (g : MesonSpace q f G P (H + T)) :
    g.lift.exists_family.choose.Good G.odd P (fun _ => False) (H + T) ∧
      toMesons q f (g.lift.exists_family.choose.sum G.odd) = g.val := by
  obtain ⟨h1, h2⟩ := g.lift.exists_family.choose_spec
  exact ⟨h1, by rw [h2]; exact congrArg Subtype.val g.lift_mesons⟩

variable (g : MesonSpace q f G P (H + T)) (hτ : sizes τ f = 1) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ}
  (hL : 0 < L)
include hd hG hL

omit hG hq in
theorem action_colourField {K : Type} [Fintype K] (κ : K → A) (n : ℕ) (t : ℂ) :
    g.action (colourField f κ n t φ) L = scaleMesons (n + 1) t (g.action φ L) :=
  mesonExpansion_colourField κ n t φ (TestIntegral.effective_linear hd hL) _ _ _

omit hG hq in
theorem anomaly_colourField {K : Type} [Fintype K] (κ : K → A) (n : ℕ) (t : ℂ) :
    g.anomaly (colourField f κ n t φ) L = scaleMesons (n + 1) t (g.anomaly φ L) :=
  mesonExpansion_colourField κ n t φ (TestIntegral.insertion_linear hd hL) _ _ _

include hτ

/-- **M3 with mesons: the values.** For every finite set of indices with one index of the type `f` and every even `ħ`
the effective action of the theory of the matrix entries is the sum over the numbers of words and mesons of the values
of the coefficients. -/
theorem mesonAction_ev (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      mesonTotal f (P.atLoop ħ he) (sizes τ) (g.action φ L) :=
  ((lift_family g).1.meson_action_value hd hG hq (lift_family g).2 P.nil hL hτ φ ħ he).symm

/-- The values of the left side of the master equation. -/
theorem mesonAnomaly_ev (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickDefect φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      mesonTotal f (P.atLoop ħ he) (sizes τ) (g.anomaly φ L) :=
  ((lift_family g).1.meson_anomaly_value hd hG hq (lift_family g).2 P.nil hL hτ φ ħ he).symm

section Presentation

variable {F : TraceFamily q H (Coeff A R)} (hF : F.Good G.odd P (fun _ => False) (H + T))
  (hg : toMesons q f (F.sum G.odd) = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥)
include hF hg hN

/-- **M3 with mesons: the sum over the graphs.** Every presentation by products of closed words which `Φ` maps to `g`
gives the effective action. -/
theorem mesonAction_eq : g.action φ L = evaluateParts (IntegralSum.value (effective L))
    (F.mesonExpansion f (Names.self G) φ (wickOrder (H + T)) N) := by
  refine eq_of_colourFields P hτ (g.action_sorted φ L) (F.mesonExpansion_sorted _ _ _ _ _) fun n t K _ κ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ κ n) f = 1 := sizes_flavour.trans hτ
  rw [← action_colourField hd g φ hL κ n t,
    ← mesonExpansion_colourField κ n t φ (TestIntegral.effective_linear hd hL)]
  exact (mesonAction_ev hd hG hq g hτ' _ hL _ (P.parity.commutes ħ)).symm.trans
    (hF.meson_action_value hd hG hq hg hN hL hτ' _ _ (P.parity.commutes ħ)).symm

/-- **M3 with mesons: the sum over the graphs for the anomaly.** -/
theorem mesonAnomaly_eq : g.anomaly φ L = evaluateParts (IntegralSum.value (insertion L))
    (F.mesonExpansion f (Names.self G) φ (masterOrder (H + T)) N) := by
  refine eq_of_colourFields P hτ (g.anomaly_sorted φ L) (F.mesonExpansion_sorted _ _ _ _ _) fun n t K _ κ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ κ n) f = 1 := sizes_flavour.trans hτ
  rw [← anomaly_colourField hd g φ hL κ n t,
    ← mesonExpansion_colourField κ n t φ (TestIntegral.insertion_linear hd hL)]
  exact (mesonAnomaly_ev hd hG hq g hτ' _ hL _ (P.parity.commutes ħ)).symm.trans
    (hF.meson_anomaly_value hd hG hq hg hN hL hτ' _ _ (P.parity.commutes ħ)).symm

variable (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] (p : Response σ (Coeff A R) →ₗ[ℂ] V)

/-- **D2 with mesons.** For each number of words and mesons the regulated sums converge without counterterms. Their
limit is the effective action. -/
theorem tendsto_mesonAction : Tendsto (fun ε => p (evaluateParts (IntegralSum.value (regulated ε L))
    (F.mesonExpansion f (Names.self G) φ (wickOrder (H + T)) N) x)) (𝓝[>] 0) (𝓝 (p (g.action φ L x))) := by
  rw [mesonAction_eq hd hG hq g hτ φ hL hF hg hN]
  exact IntegralSum.cutoff _ p hd hL

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_mesonAnomaly : Tendsto (fun ε => p (evaluateParts (IntegralSum.value (TestIntegral.defect ε L))
    (F.mesonExpansion f (Names.self G) φ (masterOrder (H + T)) N) x)) (𝓝[>] 0) (𝓝 (p (g.anomaly φ L x))) := by
  rw [mesonAnomaly_eq hd hG hq g hτ φ hL hF hg hN]
  exact IntegralSum.ward _ p hd hL

end Presentation

/-! ## The master equation -/

/-- The value of the effective action at `g + θ η^f_∞(g)`. -/
theorem mesonAction_shift_value (ħ : R) (he : P.parity ħ = ħ) : (coeff P.parity).lTensor _
    ((G.matrices q τ).wickAction φ (P.atLoop ħ he).extend ((G.matrices q τ).shiftCoupling (P.atLoop ħ he) (g.ev τ ħ he)
      ((G.matrices q τ).eta hd (matrices_compatible q τ hG) ((P.atLoop ħ he).withLoop (loopSign (H + T)))
        (g.ev τ ħ he))) (matrices_compatible q τ hG) hd L) =
      mesonTotal f (P.atLoop ħ he) (sizes τ)
        (partsTheta P (MesonSpace.action (g.shift (mesonEta hd hG hq g)) φ L)) := by
  have h1 : g.shift (mesonEta hd hG hq g) = (g.lift.shift (eta hd hG hq g.lift)).mesons f := by
    rw [Space.mesons_shift, g.lift_mesons]
    rfl
  have h2 : g.ev τ ħ he = g.lift.ev τ ħ he := by rw [← Space.mesons_ev (f := f) _ τ hτ, g.lift_mesons]
  let Q := P.atLoop ħ he
  rw [h2, action_shift_value hd hG hq g.lift φ hL ħ he, h1]
  refine (boundaryTotal_mapWordsBy (P := Q.extend) (P' := Q) (coeff_hbar Q) (sizes τ)
    (Space.action (g.lift.shift (eta hd hG hq g.lift)) φ L)).trans (Eq.trans ?_ (mesonTotal_mapBy (P := Q.extend)
      (P' := Q) (coeff_hbar Q) (sizes τ) (MesonSpace.action ((g.lift.shift (eta hd hG hq g.lift)).mesons f) φ L)).symm)
  refine congrArg _ ?_
  have h3 := mesonAction_ev (P := P.extend) hd hG hq ((g.lift.shift (eta hd hG hq g.lift)).mesons f) hτ φ hL
    (base P.parity ħ) Q.extend.even
  have h4 := Space.mesons_ev (P := P.extend) (f := f) (g.lift.shift (eta hd hG hq g.lift)) τ hτ (base P.parity ħ)
    Q.extend.even
  refine (action_ev (P := P.extend) hd hG hq (g.lift.shift (eta hd hG hq g.lift)) φ hL (base P.parity ħ)
    Q.extend.even).symm.trans (Eq.trans ?_ h3)
  exact congrArg (fun y => (G.matrices q τ).wickAction φ Q.extend y (matrices_compatible q τ hG) hd L) h4.symm

/-- **D3 with mesons.** For each number of words and mesons the left side of the master equation is minus the
coefficient of `θ` on the right in the effective action at `g + θ η^f_∞(g)`. -/
theorem mesonAnomaly_variation : g.anomaly φ L =
    -partsTheta P (MesonSpace.action (g.shift (mesonEta hd hG hq g)) φ L) := by
  refine eq_of_colourFields P hτ (g.anomaly_sorted φ L)
    (sortedMesons_neg (sortedMesons_theta (MesonSpace.action_sorted _ φ L))) fun n t K _ κ ħ _ => ?_
  have hτ' : sizes (colourTypes f τ κ n) f = 1 := sizes_flavour.trans hτ
  rw [map_neg, map_neg, scaleMesons_map, ← anomaly_colourField hd g φ hL κ n t,
    ← action_colourField (P := P.extend) hd (g.shift (mesonEta hd hG hq g)) φ hL κ n t]
  let χ := colourField f κ n t φ
  have h1 := mesonAnomaly_ev hd hG hq g hτ' χ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  have h2 := mesonAction_shift_value hd hG hq g hτ' χ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  refine h1.symm.trans (Eq.trans ?_ (congrArg Neg.neg h2))
  exact PairingData.wickDefect_variation _ χ (P.atLoop (algebraMap ℂ R ħ) (P.parity.commutes ħ)) _ _ hd hL

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] hτ in
/-- **D4 with mesons.** `η^f_∞(g) = 0` if and only if the left side of the master equation is zero, for all finite sets
of indices with one index of the type `f`, all test fields and all numbers of words and mesons, at one scale `L > 0`. -/
theorem mesonEta_eq_zero_iff : mesonEta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ f = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J), g.anomaly φ L = 0 := by
  constructor
  · intro h I _ τ hτ σ J _ _ _ φ
    refine eq_of_colourFields P hτ (g.anomaly_sorted φ L) (zero_mem _) fun n t K _ κ ħ h0 => ?_
    have hτ' : sizes (colourTypes f τ κ n) f = 1 := sizes_flavour.trans hτ
    rw [map_zero, map_zero, ← anomaly_colourField hd g φ hL κ n t]
    refine (mesonAnomaly_ev hd hG hq g hτ' (colourField f κ n t φ) hL _ (P.parity.commutes ħ)).symm.trans ?_
    exact (PairingData.wick_consistency _ (P.atNumber ħ) _ (matrices_compatible q _ hG) hd L hL).mp
      ((mesonSolution_iff_complex hd hG hq g).mp h _ _ ħ hτ' h0).zero _
  · intro h
    refine (mesonSolution_iff_complex hd hG hq g).mpr fun I _ τ ħ hτ h0 => Bulk.solve _ hd _ _ _ ?_
    refine (PairingData.wick_consistency _ (P.atNumber ħ) _ (matrices_compatible q _ hG) hd L hL).mpr ?_
    intro σ J _ _ _ φ
    refine (mesonAnomaly_ev hd hG hq g hτ φ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)).trans ?_
    rw [h I τ hτ φ, map_zero]

end HTProof.Uniform
end
