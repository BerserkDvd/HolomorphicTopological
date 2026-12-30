module

public import HTProof.Uniform.LinearPart
public import HTProof.Uniform.SingletEta
public import HTProof.Uniform.SingletExpansion
public import HTProof.Uniform.SmallScale

/-!
# The effective action of a uniform coupling with fields without indices

Layer D, for statements M3 and M8 of `SPEC.md`, section 8. Let `g` be a uniform coupling with singlets, and let `φ`
be a test field for the entries of the matrices and for the singlets. The effective action `g.action φ L` is a
finitely supported function of the number `m` of the words, where a singlet is a word of one letter, and of the number
`n` of the singlets among them. Its values are sums of Feynman integrals of products of `m - n` traces and `n`
singlets, with coefficients in the polynomials in `ħ²` and the `ν_a` without `ν_o`. The left side `g.anomaly φ L` of
the master equation has the same form.

* `singletAction_eq`, `singletAnomaly_eq`: the sums over the graphs for every presentation of `g` by words.
* `singletAction_ev`, `singletAnomaly_ev`: for every even `κ` the effective action of the theory of the matrix entries
  is the sum over `m` and `n` of the values of the coefficients for the exponent `2m - n`. By `singletRegulated_ev`
  this holds also with a cutoff. The powers of `κ` are written out in `SingletSurfaces.lean`.
* `tendsto_singletAction`, `singletAction_small`: statement D2 for each `m` and `n`.
* `tendsto_singletAnomaly`, `singletAnomaly_variation`: statement D3 for each `m` and `n`.
* `singletEta_eq_zero_iff`: statement D4.

For a uniform coupling in which singlets need not be separated from the other letters the same sums are
`Space.sortedAction` and `Space.sortedAnomaly`. Their properties follow from those in `Action.lean` and `Master.lean`:
if the components of `φ` for the singlets are multiplied by a number `t`, the part with `n` singlets gets the factor
`t^n` (`scale_sortedAction`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R S : Type} [Ring R]
  [Algebra ℂ R] [Ring S] [Algebra ℂ S] {G : PairingData ι H T} {P : Parameters R}

/-! ## Functions of the numbers of words and singlets -/

section Parts

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (o : A)

/-- A linear map of the values. -/
abbrev mapParts (u : V →ₗ[ℂ] W) : (ℕ × ℕ →₀ V) →ₗ[ℂ] (ℕ × ℕ →₀ W) := Finsupp.mapRange.linearMap u

/-- The value of the coefficients at `ν_o = 1`. -/
abbrev partsAtOne : (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) := mapParts (mapAtOne o)

variable (P) in
/-- The coefficient of `θ`, for functions of the numbers of words and singlets. -/
abbrev partsTheta : (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)) →ₗ[ℂ] (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) :=
  mapParts ((Coeff.mapBy (coeff P.parity)).lTensor V)

theorem scaleSinglets_map (t : ℂ) (u : V →ₗ[ℂ] W) (y : ℕ × ℕ →₀ V) :
    scaleSinglets t (mapParts u y) = Finsupp.mapRange.linearMap u (scaleSinglets t y) := by
  refine LinearMap.congr_fun (f := (scaleSinglets t).comp (mapParts u))
    (g := (Finsupp.mapRange.linearMap u).comp (scaleSinglets t)) (Finsupp.lhom_ext fun x v => ?_) y
  have h {K : Type} (k : K) (v : V) : Finsupp.mapRange.linearMap u (Finsupp.single k v) = Finsupp.single k (u v) :=
    Finsupp.mapRange_single (hf := map_zero u)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scaleSinglets_single, map_smul, h, h, scaleSinglets_single]

theorem mapParts_comp {W' : Type} [AddCommGroup W'] [Module ℂ W'] (u : W →ₗ[ℂ] W') (v : V →ₗ[ℂ] W)
    (y : ℕ × ℕ →₀ V) : mapParts u (mapParts v y) = mapParts (u.comp v) y := Finsupp.ext fun _ => rfl

theorem partsAtOne_theta (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)) :
    partsAtOne o (partsTheta P y) = partsTheta P (partsAtOne o y) :=
  Finsupp.ext fun x => mapAtOne_mapBy o (coeff P.parity) (y x)

/-- The sum over the numbers of words and singlets depends only on the coefficients at `ν_o = 1`. -/
theorem singletTotal_atOne (κ : Subalgebra.center ℂ R) (N : A → ℕ) (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) :
    singletTotal o κ N (partsAtOne o y) = singletTotal o κ N y := by
  refine LinearMap.congr_fun (f := (singletTotal o κ N).comp (partsAtOne o)) (Finsupp.lhom_ext fun x v => ?_) y
  have h : partsAtOne o (Finsupp.single x v) = Finsupp.single x (mapAtOne o v) :=
    Finsupp.mapRange_single (hf := map_zero (mapAtOne o))
  rw [LinearMap.comp_apply, h, singletTotal, Finsupp.lsum_single, Finsupp.lsum_single, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp]
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => singletWeight_atOne _ c)) v

end Parts

/-! ## Uniform couplings, sorted by the numbers of words and singlets -/

variable {o : A} {τ : I → A} [Fintype I]

variable (o) in
/-- The test field whose components for the singlets are multiplied by `t`. -/
def scaleField (φ : TestField (G.matrices q τ).odd H T σ J) (t : ℂ) : TestField (G.matrices q τ).odd H T σ J :=
  φ.scale fun y => if q.src y.1.1 = o then t else 1

namespace Space

variable (g : Space q G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (L : ℝ)

variable (o) in
/-- The effective action of a uniform coupling, as a function of the numbers of words and singlets. -/
def sortedAction : ℕ × ℕ →₀ Response σ (Coeff A R) := evaluateParts (IntegralSum.value (effective L))
  (g.exists_family.choose.singletExpansion o (Names.self G) φ (wickOrder (H + T)) P.bound)

variable (o) in
/-- The left side of the master equation, as a function of the numbers of words and singlets. -/
def sortedAnomaly : ℕ × ℕ →₀ Response σ (Coeff A R) := evaluateParts (IntegralSum.value (insertion L))
  (g.exists_family.choose.singletExpansion o (Names.self G) φ (masterOrder (H + T)) P.bound)

end Space

section Sorted

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T))
  (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
include hd hL

/-- If the components of the test field for the singlets are multiplied by `t`, the part with `n` singlets gets the
factor `t^n`. -/
theorem scale_sortedAction (t : ℂ) : scaleSinglets t (g.sortedAction o φ L) = g.action (scaleField o φ t) L :=
  (TraceFamily.expansion_scale (e := Names.self G) (fun _ => rfl) (TestIntegral.effective_linear hd hL) _ _ _).symm

theorem scale_sortedAnomaly (t : ℂ) : scaleSinglets t (g.sortedAnomaly o φ L) = g.anomaly (scaleField o φ t) L :=
  (TraceFamily.expansion_scale (e := Names.self G) (fun _ => rfl) (TestIntegral.insertion_linear hd hL) _ _ _).symm

include hG hq

/-- Every presentation of `g` by words gives the sorted effective action. -/
theorem sortedAction_eq {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) : g.sortedAction o φ L = evaluateParts
      (IntegralSum.value (effective L)) (f.singletExpansion o (Names.self G) φ (wickOrder (H + T)) N) := by
  refine sub_eq_zero.mp (eq_zero_of_scale _ fun t => ?_)
  rw [map_sub, scale_sortedAction hd g φ hL t, action_eq hd hG hq g _ hL hf hg hN, sub_eq_zero]
  exact TraceFamily.expansion_scale (e := Names.self G) (fun _ => rfl) (TestIntegral.effective_linear hd hL) _ _ _

theorem sortedAnomaly_eq {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) : g.sortedAnomaly o φ L = evaluateParts
      (IntegralSum.value (insertion L)) (f.singletExpansion o (Names.self G) φ (masterOrder (H + T)) N) := by
  refine sub_eq_zero.mp (eq_zero_of_scale _ fun t => ?_)
  rw [map_sub, scale_sortedAnomaly hd g φ hL t, anomaly_eq hd hG hq g _ hL hf hg hN, sub_eq_zero]
  exact TraceFamily.expansion_scale (e := Names.self G) (fun _ => rfl) (TestIntegral.insertion_linear hd hL) _ _ _

/-- D3 for the numbers of words and singlets. -/
theorem sortedAnomaly_variation : g.sortedAnomaly o φ L =
    -partsTheta P (Space.sortedAction o (g.shift (eta hd hG hq g)) φ L) := by
  refine eq_neg_iff_add_eq_zero.mpr (eq_zero_of_scale _ fun t => ?_)
  rw [map_add, scaleSinglets_map, scale_sortedAnomaly hd g φ hL t,
    scale_sortedAction (P := P.extend) hd _ φ hL t, anomaly_variation hd hG hq g _ hL]
  exact neg_add_cancel _

end Sorted

/-! ### The coefficients at `ν_o = 1` -/

section AtOne

variable {ν : Type} {odd : ν → Bool} (e : Names q τ G.odd odd) (φ : TestField odd H T σ J)

/-- **Homomorphisms of the coefficients** in the sums over the graphs. Let `w` be a homomorphism of the coefficients,
and let `u` and `v` be linear functions with `u (y * w c) = v (y * c)` for all polynomials `y` in `ħ²` and the `ν_a`.
Then the values of `u` for the images of the coefficients under `w` are those of `v` for the coefficients. -/
theorem singletExpansion_map {U : Type} [Ring U] [Algebra ℂ U] (w : Coeff A R →ₐ[ℂ] Coeff A S)
    (u : Coeff A S →ₗ[ℂ] U) (v : Coeff A R →ₗ[ℂ] U)
    (h : ∀ (y : MvPolynomial (Option A) ℂ) c, u ((y ⊗ₜ[ℂ] 1) * w c) = v ((y ⊗ₜ[ℂ] 1) * c))
    (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) (x : ℕ × ℕ) :
    mapSum u ((f.map w).singletExpansion o e φ s N x) = mapSum v (f.singletExpansion o e φ s N x) := by
  have h0 (c : Coeff A R) : u (w c) = v c := by
    have h1 := h 1 c
    rwa [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def, one_mul, one_mul] at h1
  have h1 (X : TraceWord q H) (c : Coeff A R) :
      mapSum u (vertexSum e φ X (w c)) = mapSum v (vertexSum e φ X c) := by
    refine (traceSum_map _ _ (mapSum u).toAddMonoidHom _).trans (Eq.trans ?_
      (traceSum_map _ _ (mapSum v).toAddMonoidHom _).symm)
    refine Finset.sum_congr rfl fun r _ => ?_
    change mapSum u (φ.vertexTerm _ _) = mapSum v (φ.vertexTerm _ _)
    rw [vertexTerm_coefficient, vertexTerm_coefficient φ _ c, mapSum_coefficientMap, mapSum_coefficientMap, h0]
  have h2 {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
      (p : Matching (owner (lists x))) : mapSum u (surfaceTerm G e φ x t (w ∘ c) p) =
        mapSum v (surfaceTerm G e φ x t c p) := by
    by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
    swap
    · rw [surfaceTerm, surfaceTerm, dite_eq_right hp, dite_eq_right hp, map_zero, map_zero]
    rw [mapSum_surfaceTerm e φ x t _ p hp u, mapSum_surfaceTerm e φ x t c p hp v]
    have h3 : u (tupleSurface x p S * collect (degree G.odd ∘ lists x) t (w ∘ c) Finset.univ) =
        v (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ) := by
      rw [← collect_map]
      exact h _ _
    rw [h3]
  have h3 {S : Type} [Ring S] [Algebra ℂ S] (u : S →ₗ[ℂ] U) (K : ℕ × ℕ) (y : Expansion H T σ S) :
      mapSum u ((Finsupp.single K y) x) = (Finsupp.single K (mapSum u y)) x := by
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact map_zero _
  unfold TraceFamily.singletExpansion
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, map_add, map_smul, map_sum]
  refine congrArg₂ (· + ·) (congrArg (s 0 • ·) (Finset.sum_congr rfl fun i _ => ?_))
    (Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun p _ => ?_))
  · exact (h3 _ _ _).trans ((congrArg (fun y => (Finsupp.single _ y) x) (h1 _ _)).trans (h3 _ _ _).symm)
  · refine (h3 _ _ _).trans (Eq.trans ?_ (h3 _ _ _).symm)
    rw [map_smul, map_smul]
    exact congrArg (fun y => (Finsupp.single _ (s p.val.card • y)) x) (h2 (f.word ∘ r) _ (f.coeff ∘ r) p)

/-- In the sums over the graphs at `ν_o = 1` only the coefficients at `ν_o = 1` matter. -/
theorem atOne_singletExpansion (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) (x : ℕ × ℕ) :
    mapSum (Coeff.atOne o).toLinearMap ((f.map (Coeff.atOne o)).singletExpansion o e φ s N x) =
      mapSum (Coeff.atOne o).toLinearMap (f.singletExpansion o e φ s N x) :=
  singletExpansion_map e φ (Coeff.atOne o) (Coeff.atOne o).toLinearMap (Coeff.atOne o).toLinearMap (fun y c => by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, Coeff.atOne_atOne]) f s N x

/-- If the coefficients do not contain `θ`, the sums over the graphs have no term with `θ`. -/
theorem theta_singletExpansion (P : Parameters R) (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) (x : ℕ × ℕ) :
    mapSum (Coeff.mapBy (coeff P.parity)) ((f.map (Coeff.base A P)).singletExpansion o e φ s N x) = 0 := by
  rw [singletExpansion_map e φ (Coeff.base A P) (Coeff.mapBy (coeff P.parity)) (0 : Coeff A R →ₗ[ℂ] Coeff A R)
    (fun y c => ?_)]
  · generalize f.singletExpansion o e φ s N x = z
    refine LinearMap.congr_fun (f := mapSum (0 : Coeff A R →ₗ[ℂ] Coeff A R)) (g := 0) (mapSum_ext fun d r => ?_) z
    rw [mapSum_single, LinearMap.lTensor_zero, LinearMap.zero_apply, Finsupp.single_zero, LinearMap.zero_apply]
  · have h : (y ⊗ₜ[ℂ] 1 : Coeff A (OddExtension.Ext P.parity)) = Coeff.base A P (y ⊗ₜ[ℂ] 1) :=
      (congrArg (y ⊗ₜ[ℂ] ·) (map_one (base P.parity))).symm
    rw [h, ← map_mul, Coeff.coeff_base, LinearMap.zero_apply]

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
theorem partsAtOne_evaluate (v : TestIntegral H T → ℂ) (y : ℕ × ℕ →₀ Expansion H T σ (Coeff A R)) (x : ℕ × ℕ) :
    partsAtOne o (evaluateParts (IntegralSum.value v) y) x =
      IntegralSum.value v (mapSum (Coeff.atOne o).toLinearMap (y x)) := (value_mapSum v _ (y x)).symm

end AtOne

section Natural

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T))
  (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
include hd hG hq hL

/-- The effective action at `ν_o = 1` depends only on the coupling at `ν_o = 1`. -/
theorem sortedAction_atOne :
    partsAtOne o ((g.atOne o).sortedAction o φ L) = partsAtOne o (g.sortedAction o φ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [sortedAction_eq hd hG hq g φ hL hf hg P.nil, sortedAction_eq hd hG hq (g.atOne o) φ hL (hf.atOne o)
    ((f.sum_map (Coeff.atOne o).toLinearMap).trans (congrArg _ hg)) P.nil]
  refine Finsupp.ext fun x => ?_
  rw [partsAtOne_evaluate, partsAtOne_evaluate, atOne_singletExpansion]

end Natural

/-! ## The effective action of a uniform coupling with singlets -/

namespace SingletSpace

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (L : ℝ)

/-- **The effective action** of a uniform coupling with singlets, as a function of the number `m` of the words and of
the number `n` of the singlets among them. The coefficients are polynomials in `ħ²` and the `ν_a` without `ν_o`. It is
the sum over the connected graphs for every presentation of `g` by words (`singletAction_eq`). -/
def action : ℕ × ℕ →₀ Response σ (Coeff A R) := partsAtOne o (g.toSpace.sortedAction o φ L)

/-- **The left side of the master equation**, as a function of the numbers of words and singlets. -/
def anomaly : ℕ × ℕ →₀ Response σ (Coeff A R) := partsAtOne o (g.toSpace.sortedAnomaly o φ L)

end SingletSpace

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

section Presentation

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
  {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  {N : ℕ} (hN : P.ideal ^ N = ⊥)
include hd hG hq hf hg hN hL

/-- **M3 with singlets: the sum over the graphs.** Every presentation of `g` by words gives the effective action. -/
theorem singletAction_eq : g.action φ L = partsAtOne o (evaluateParts (IntegralSum.value (effective L))
    (f.singletExpansion o (Names.self G) φ (wickOrder (H + T)) N)) :=
  congrArg (partsAtOne o) (sortedAction_eq hd hG hq g.toSpace φ hL hf hg hN)

theorem singletAnomaly_eq : g.anomaly φ L = partsAtOne o (evaluateParts (IntegralSum.value (insertion L))
    (f.singletExpansion o (Names.self G) φ (masterOrder (H + T)) N)) :=
  congrArg (partsAtOne o) (sortedAnomaly_eq hd hG hq g.toSpace φ hL hf hg hN)

variable (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] (p : Response σ (Coeff A R) →ₗ[ℂ] V)

/-- **D2 with singlets.** For each number of words and singlets the regulated sums converge without counterterms. Their
limit is the effective action. -/
theorem tendsto_singletAction : Tendsto (fun ε => p (partsAtOne o (evaluateParts (IntegralSum.value (regulated ε L))
    (f.singletExpansion o (Names.self G) φ (wickOrder (H + T)) N)) x)) (𝓝[>] 0) (𝓝 (p (g.action φ L x))) := by
  rw [singletAction_eq hd hG hq g φ hL hf hg hN]
  exact IntegralSum.cutoff _ (p.comp (mapAtOne o)) hd hL

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_singletAnomaly : Tendsto (fun ε => p (partsAtOne o
    (evaluateParts (IntegralSum.value (TestIntegral.defect ε L))
      (f.singletExpansion o (Names.self G) φ (masterOrder (H + T)) N)) x)) (𝓝[>] 0) (𝓝 (p (g.anomaly φ L x))) := by
  rw [singletAnomaly_eq hd hG hq g φ hL hf hg hN]
  exact IntegralSum.ward _ (p.comp (mapAtOne o)) hd hL

end Presentation

/-! ### Values -/

section Values

variable (hs : SingletType q o)
include hq hs

/-- **M3 with singlets and with a cutoff: the values.** Let the family `f` present a uniform coupling with singlets.
For every function `v` of the graphs, for example the regulated integral, every finite set of indices with one index
of the type `o` and every even `κ` the sum over the graphs in the theory of the matrix entries, with the loop
parameter `κ²`, is the sum over the numbers `m` of words and `n` of singlets of the values of the coefficients for the
exponent `2m - n`. -/
theorem singletRegulated_ev {f : TraceFamily q H (Coeff A R)} (hf : f.Singlet o) (hτ : sizes τ o = 1)
    (φ : TestField (G.matrices q τ).odd H T σ J) (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ)
    (κ : Subalgebra.center ℂ R) : IntegralSum.value v ((G.matrices q τ).weightedExpansion φ ((κ : R) ^ 2)
      (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).word
        (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).parity
          (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ))).coeff s N) =
      singletTotal o κ (sizes τ) (partsAtOne o (evaluateParts (IntegralSum.value v)
        (f.singletExpansion o (Names.self G) φ s N))) := by
  rw [f.singletExpansion_eq κ (F := G.matrices q τ) (Names.self G) φ (Names.self_respects G τ) hq hs hτ hf,
    value_singletSum, singletTotal_atOne]

include hd hG

variable (g : SingletSpace q o G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
  (hτ : sizes τ o = 1) (κ : R) (hκ : P.parity κ = κ)
include hL hτ

/-- **M3 with singlets: the values.** For every even `κ` the effective action of the theory of the matrix entries,
with the loop parameter `κ²`, is the sum over the numbers `m` of words and `n` of singlets of the values of the
coefficients for the exponent `2m - n`. -/
theorem singletAction_ev : (G.matrices q τ).wickAction φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd L = singletTotal o (P.evenCentral κ hκ) (sizes τ) (g.action φ L) := by
  obtain ⟨f, h1, h2, -, hg⟩ := g.exists_family
  obtain ⟨h3, h4⟩ := h1.expand_singlet (o := o) (G.matrices q τ) (Names.self G) (sizes τ) hκ (P.parity_sq hκ)
  rw [singletAction_eq hd hG hq g φ hL h1 hg P.nil,
    ← singletRegulated_ev hq hs h2 hτ φ (effective L) _ _ (P.evenCentral κ hκ)]
  refine (G.matrices q τ).wickAction_eq φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd _ _ _ P.nil (fun i => (h3 i).1) (fun i => (h4 i).resolve_right fun h => ?_)
      (fun i => (h3 i).2) ?_ hL
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expandWith (Names.self G) _).word i).pos⟩
    exact hx
  · exact (f.singletValue_sum _ _ _ _).symm.trans (congrArg _ hg)

/-- The values of the left side of the master equation. -/
theorem singletAnomaly_ev : (G.matrices q τ).wickDefect φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd L = singletTotal o (P.evenCentral κ hκ) (sizes τ) (g.anomaly φ L) := by
  obtain ⟨f, h1, h2, -, hg⟩ := g.exists_family
  obtain ⟨h3, h4⟩ := h1.expand_singlet (o := o) (G.matrices q τ) (Names.self G) (sizes τ) hκ (P.parity_sq hκ)
  rw [singletAnomaly_eq hd hG hq g φ hL h1 hg P.nil,
    ← singletRegulated_ev hq hs h2 hτ φ (insertion L) _ _ (P.evenCentral κ hκ)]
  refine (G.matrices q τ).wickDefect_eq φ (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
    (matrices_compatible q τ hG) hd _ _ _ P.nil (fun i => (h3 i).1) (fun i => (h4 i).resolve_right fun h => ?_)
      (fun i => (h3 i).2) ?_ hL
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expandWith (Names.self G) _).word i).pos⟩
    exact hx
  · exact (f.singletValue_sum _ _ _ _).symm.trans (congrArg _ hg)

end Values

/-! ### The master equation -/

section Master

variable (hs : SingletType q o) (g : SingletSpace q o G P (H + T)) {L : ℝ} (hL : 0 < L)
include hL

/-- **D3 with singlets.** For each number of words and singlets the left side of the master equation is minus the
coefficient of `θ` on the right in the effective action at `g + θ η^o_∞(g)`. -/
theorem singletAnomaly_variation (φ : TestField (G.matrices q τ).odd H T σ J) : g.anomaly φ L =
    -partsTheta P (SingletSpace.action (g.shift (singletEta hd hG hq hs g)) φ L) := by
  have h1 : (g.shift (singletEta hd hG hq hs g)).toSpace =
      (g.toSpace.shift (eta hd hG hq g.toSpace)).atOne o := by
    rw [Space.atOne_shift, g.toSpace_atOne]
    rfl
  rw [SingletSpace.anomaly, sortedAnomaly_variation hd hG hq g.toSpace φ hL, SingletSpace.action, h1,
    sortedAction_atOne (P := P.extend) hd hG hq _ φ hL, ← partsAtOne_theta]
  exact map_neg (partsAtOne o) _

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with singlets.** `η^o_∞(g) = 0` if and only if the left side of the master equation is zero for all numbers of
words and singlets, for all finite sets of indices with one index of the type `o` and all test fields, at one scale
`L > 0`. -/
theorem singletEta_eq_zero_iff : singletEta hd hG hq hs g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J), g.anomaly φ L = 0 := by
  constructor
  · intro h I _ τ _ σ J _ _ _ φ
    -- the coupling `g + θ 0` does not contain `θ`
    obtain ⟨f, hf, -, -, hg⟩ := g.exists_family
    have h1 : (f.map (Coeff.base A P)).sum G.odd = (g.shift (singletEta hd hG hq hs g)).val := by
      rw [h]
      change _ = _ + _ • (Coeff.mapBy _).lTensor _ (0 : Classes G.odd H ⊗[ℂ] Coeff A R)
      rw [map_zero, smul_zero, add_zero]
      exact (f.sum_map (Coeff.mapBy (base P.parity).toLinearMap)).trans (congrArg _ hg)
    have h2 : (f.map (Coeff.base A P)).Good G.odd P.extend (fun _ => False) (H + T) := fun i => by
      obtain ⟨h3, h4, h5⟩ := hf i
      refine ⟨h3, ?_, .inl (Coeff.base_mem (h5.resolve_right fun h => h ⟨0, (f.word i).pos⟩))⟩
      change Coeff.parity A P.extend (Coeff.base A P (f.coeff i)) = _ • Coeff.base A P (f.coeff i)
      rw [Coeff.parity_base, h4, map_smul]
      rfl
    rw [singletAnomaly_variation hd hG hq hs g hL φ,
      singletAction_eq (P := P.extend) hd hG hq (g.shift (singletEta hd hG hq hs g)) φ hL h2 h1 P.extend.nil,
      neg_eq_zero, ← partsAtOne_theta]
    refine Finsupp.ext fun x => ?_
    change mapAtOne o ((Coeff.mapBy (coeff P.parity)).lTensor _ (IntegralSum.value (effective L)
      ((f.map (Coeff.base A P)).singletExpansion o (Names.self G) φ _ _ x))) = 0
    rw [← value_mapSum, theta_singletExpansion, map_zero, map_zero]
  · intro h
    refine (singletSolution_iff_complex hd hG hq hs g).mpr fun I _ τ κ hτ _ => Bulk.solve _ hd _ _ _ ?_
    refine (PairingData.wick_consistency _ (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) _
      (matrices_compatible q _ hG) hd L hL).mpr ?_
    intro σ J _ _ _ φ
    refine (singletAnomaly_ev hd hG hq hs g φ hL hτ _ (P.parity.commutes κ)).trans ?_
    rw [h I τ hτ φ, map_zero]

end Master

end HTProof.Uniform
end
