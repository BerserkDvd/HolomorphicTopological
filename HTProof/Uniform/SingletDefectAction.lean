module

public import HTProof.Uniform.DefectMaster
public import HTProof.Uniform.SingletAction
public import HTProof.Uniform.SingletDefectEta
public import HTProof.Uniform.SingletDefectExpansion

/-!
# The effective action of a pair of uniform couplings with fields without indices

Layer D, for statements M3, M6 and M8 of `SPEC.md`, section 8. Let `g` be a uniform coupling of the bulk and `δ` one
on the defect, both with singlets, and let `φ` and `ψ` be test fields for the entries of the matrices and for the
singlets of the bulk and of the defect. The effective action `singletDefectAction g δ φ ψ L` and the left side
`singletDefectAnomaly g δ φ ψ L` of the master equation are finitely supported functions of the number `m` of the
words, where a singlet is a word of one letter, and of the number `n` of the singlets among them. The coefficients are
polynomials in `ħ²` and the `ν_a` without `ν_o`. They contain the graphs of the bulk, the graphs of the theory on the
defect and the graphs with vertices of both kinds.

* `singletDefectAction_eq`, `singletDefectAnomaly_eq`: the sums over the graphs for every presentation of `g` and `δ`.
* `singletDefectAction_ev`, `singletDefectAnomaly_ev`: the values for all finite sets of indices with one index of the
  type `o` and all even `κ`. By `singletDefectRegulated_ev` this holds also with a cutoff.
* Statements D2 to D4 are in `SingletDefectMaster.lean`.

As in the bulk the statements follow from those of `DefectAction.lean` and `DefectMaster.lean`, because the part with
`n` singlets gets the factor `c^n` if the components of the test fields for the singlets are multiplied by `c`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct Filter Topology
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι ι' C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C}
  {q' : Types ι' C} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {G : PairingData ι (h+r) (t+s)}
  {A : PairingData ι' h t} {P : Parameters R} {o : C} {τ : I → C} [Fintype I]

/-! ## The coefficients in the sums over the graphs -/

section Coefficients

variable (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))

/-- **Homomorphisms of the coefficients** in the sums over the graphs with vertices of both kinds, as in
`singletExpansion_map`. -/
theorem singletMixedExpansion_map {U : Type} [Ring U] [Algebra ℂ U] (w : Coeff C R →ₐ[ℂ] Coeff C S)
    (u : Coeff C S →ₗ[ℂ] U) (v : Coeff C R →ₗ[ℂ] U)
    (hw : ∀ (y : MvPolynomial (Option C) ℂ) c, u ((y ⊗ₜ[ℂ] 1) * w c) = v ((y ⊗ₜ[ℂ] 1) * c))
    (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ)
    (x : ℕ × ℕ) : mapSum u ((f.map w).singletMixedExpansion o G A (f'.map w) F χ N x) =
      mapSum v (f.singletMixedExpansion o G A f' F χ N x) := by
  have h1 {S : Type} [Ring S] [Algebra ℂ S] (u : S →ₗ[ℂ] U) (K : ℕ × ℕ) (y : Mixed h t r s σ S) :
      mapSum u ((Finsupp.single K y) x) = (Finsupp.single K (mapSum u y)) x := by
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact map_zero _
  have h2 {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty)
      (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (a : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
      {c' : Fin (n + 1) → Coeff C S} (hc : c' = w ∘ c) (p : Matching (owner (lists x))) :
      mapSum u (defectSurfaceTerm G A F D hD hu χ x a c' p) = mapSum v (defectSurfaceTerm G A F D hD hu χ x a c p) := by
    subst hc
    by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
    swap
    · rw [show defectSurfaceTerm G A F D hD hu χ x a (w ∘ c) p = 0 from dite_eq_right hp,
        show defectSurfaceTerm G A F D hD hu χ x a c p = 0 from dite_eq_right hp, map_zero, map_zero]
    rw [mapSum_defectSurfaceTerm F u D hD hu χ x a _ p hp.1 hp.2, mapSum_defectSurfaceTerm F v D hD hu χ x a c p hp.1
      hp.2]
    have h3 : u (tupleSurface x p S * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) a (w ∘ c) Finset.univ) =
        v (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) a c Finset.univ) := by
      rw [← collect_map]
      exact hw _ _
    rw [h3]
  unfold TraceFamily.singletMixedExpansion
  simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, map_smul, map_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  by_cases hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty
  · refine (congrArg (fun y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C S) => mapSum u (y x)) (dite_eq_left hD)).trans
      (Eq.trans ?_ (congrArg (fun y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R) => mapSum v (y x)) (dite_eq_left hD)).symm)
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => (h1 _ _ _).trans (Eq.trans ?_ (h1 _ _ _).symm)
    refine congrArg (fun y => (Finsupp.single _ y) x) (h2 (Defect.marked e) hD.1 hD.2 ((jointTraces f f').word ∘ e)
      ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) (funext fun v => ?_) p)
    change Sum.elim (w ∘ f.coeff) (w ∘ f'.coeff) (e v) = w (Sum.elim f.coeff f'.coeff (e v))
    rcases e v with i | i <;> rfl
  · refine (congrArg (fun y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C S) => mapSum u (y x)) (dite_eq_right hD)).trans
      (Eq.trans ?_ (congrArg (fun y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R) => mapSum v (y x)) (dite_eq_right hD)).symm)
    exact (map_zero (mapSum u)).trans (map_zero (mapSum v)).symm

variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ)

/-- The whole sum over the graphs with a linear map of the coefficients. -/
theorem mapParts_defectSum (u : Coeff C R →ₗ[ℂ] Coeff C S) (x : ℕ × ℕ) :
    u.lTensor _ (f.singletDefectSum o f' φ ψ w v s' χ N x) =
      IntegralSum.value w (mapSum u (f.singletExpansion o (Names.self G) φ (s' (h+r+(t+s))) N x)) +
        IntegralSum.value w (mapSum u (f'.singletExpansion (G := theory G.odd A r) o (Names.defect G A)
          (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (s' (h+t)) N x)) +
        Series.eval v (mapSum u (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) χ N x)) := by
  rw [value_mapSum, value_mapSum, eval_mapSum, ← map_add, ← map_add]
  rfl

/-- At `ν_o = 1` only the coefficients at `ν_o = 1` matter. -/
theorem atOne_singletDefectSum :
    partsAtOne o ((f.map (Coeff.atOne o)).singletDefectSum o (f'.map (Coeff.atOne o)) φ ψ w v s' χ N) =
      partsAtOne o (f.singletDefectSum o f' φ ψ w v s' χ N) := by
  refine Finsupp.ext fun x => ?_
  refine (mapParts_defectSum _ _ φ ψ w v s' χ N (Coeff.atOne o).toLinearMap x).trans (Eq.trans ?_
    (mapParts_defectSum _ _ φ ψ w v s' χ N (Coeff.atOne o).toLinearMap x).symm)
  rw [atOne_singletExpansion, atOne_singletExpansion, singletMixedExpansion_map f f' (Coeff.atOne o)
    (Coeff.atOne o).toLinearMap (Coeff.atOne o).toLinearMap (fun y c => by
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, Coeff.atOne_atOne])]

/-- If the coefficients do not contain `θ`, the sum over the graphs has no term with `θ`. -/
theorem theta_singletDefectSum (P : Parameters R) :
    partsTheta P ((f.map (Coeff.base C P)).singletDefectSum o (f'.map (Coeff.base C P)) φ ψ w v s' χ N) = 0 := by
  refine Finsupp.ext fun x => ?_
  refine (mapParts_defectSum _ _ φ ψ w v s' χ N (Coeff.mapBy (coeff P.parity)) x).trans ?_
  rw [theta_singletExpansion, theta_singletExpansion, singletMixedExpansion_map f f' (Coeff.base C P)
    (Coeff.mapBy (coeff P.parity)) (0 : Coeff C R →ₗ[ℂ] Coeff C R) (fun y c => ?_), map_zero, map_zero, zero_add,
      zero_add]
  · generalize f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) χ N x = z
    have h1 : mapSum (0 : Coeff C R →ₗ[ℂ] Coeff C R) = (0 : Mixed h t r s σ (Coeff C R) →ₗ[ℂ] _) :=
      mapSum_ext fun d r => by
        rw [mapSum_single, LinearMap.lTensor_zero, LinearMap.zero_apply, Finsupp.single_zero, LinearMap.zero_apply]
    rw [h1, LinearMap.zero_apply, map_zero]
    rfl
  · have h1 : (y ⊗ₜ[ℂ] 1 : Coeff C (OddExtension.Ext P.parity)) = Coeff.base C P (y ⊗ₜ[ℂ] 1) :=
      (congrArg (y ⊗ₜ[ℂ] ·) (map_one (base P.parity))).symm
    rw [h1, ← map_mul, Coeff.coeff_base, LinearMap.zero_apply]

end Coefficients

/-! ## Families of words -/

section Family

variable (o) (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) (N : ℕ)

/-- The regulated sum over the graphs, with the times of the edges in `[ε, L]`, by the numbers of words and singlets. -/
def TraceFamily.singletRegulated (ε L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  f.singletDefectSum o f' φ ψ (TestIntegral.regulated ε L) (fun d => Graph.Defect.regulated d.density L ε) wickOrder
    (wickOrientation h t r s) N

/-- The regulated left side of the master equation, by the numbers of words and singlets. -/
def TraceFamily.singletRegulatedAnomaly (ε L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  f.singletDefectSum o f' φ ψ (TestIntegral.defect ε L) (fun d => d.anomalyAt ε L) masterOrder
    (masterOrientation h t r s) N

/-- The sum over the graphs without the cutoff, by the numbers of words and singlets. -/
def TraceFamily.singletDefectAction (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  f.singletDefectSum o f' φ ψ (TestIntegral.effective L) (fun d => Graph.Defect.value d.density L) wickOrder
    (wickOrientation h t r s) N

/-- The left side of the master equation without the cutoff, by the numbers of words and singlets. -/
def TraceFamily.singletDefectAnomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  f.singletDefectSum o f' φ ψ (TestIntegral.insertion L) (fun d => d.anomaly L) masterOrder
    (masterOrientation h t r s) N

section Scale

variable (hd : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) (c : ℂ)
include hd hc hL

/-- If the components of the test fields for the singlets are multiplied by `c`, the part with `n` singlets gets the
factor `c^n`. -/
theorem TraceFamily.singletDefectAction_scale : scaleSinglets c (f.singletDefectAction o f' φ ψ N L) =
    f.defectAction f' (scaleField o φ c) (scaleField o ψ c) N L :=
  (TraceFamily.defectSum_scale φ ψ (TestIntegral.effective_linear (Defect.dim_pos hc) hL)
    (TestIntegral.effective_linear hd hL) (effective_homogeneous L) _ _ N).symm

theorem TraceFamily.singletDefectAnomaly_scale : scaleSinglets c (f.singletDefectAnomaly o f' φ ψ N L) =
    f.defectAnomaly f' (scaleField o φ c) (scaleField o ψ c) N L :=
  (TraceFamily.defectSum_scale φ ψ (TestIntegral.insertion_linear (Defect.dim_pos hc) hL)
    (TestIntegral.insertion_linear hd hL) (anomaly_homogeneous L) _ _ N).symm

end Scale

end Family

/-! ## Uniform couplings, sorted by the numbers of words and singlets -/

section Sorted

variable (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J)
  (ψ : TestField (A.matrices q' τ).odd h t σ J)

variable (o) in
/-- The effective action of a pair of uniform couplings, as a function of the numbers of words and singlets. -/
def sortedDefectAction (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  g.exists_family.choose.singletDefectAction o δ.exists_family.choose φ ψ (g.exists_family.choose.vertexBound P) L

variable (o) in
/-- The left side of the master equation, as a function of the numbers of words and singlets. -/
def sortedDefectAnomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  g.exists_family.choose.singletDefectAnomaly o δ.exists_family.choose φ ψ (g.exists_family.choose.vertexBound P) L

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) {L : ℝ} (hL : 0 < L)
include hd hc hL

theorem scale_sortedDefectAction (c : ℂ) : scaleSinglets c (sortedDefectAction o g δ φ ψ L) =
    defectAction g δ (scaleField o φ c) (scaleField o ψ c) L :=
  TraceFamily.singletDefectAction_scale o _ _ φ ψ _ hd hc hL c

theorem scale_sortedDefectAnomaly (c : ℂ) : scaleSinglets c (sortedDefectAnomaly o g δ φ ψ L) =
    defectAnomaly g δ (scaleField o φ c) (scaleField o ψ c) L :=
  TraceFamily.singletDefectAnomaly_scale o _ _ φ ψ _ hd hc hL c

include hG hA hq hq'

/-- Every presentation of `g` and `δ` by words gives the sorted effective action. -/
theorem sortedDefectAction_eq {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    sortedDefectAction o g δ φ ψ L = f.singletDefectAction o f' φ ψ N L := by
  refine sub_eq_zero.mp (eq_zero_of_scale _ fun c => ?_)
  rw [map_sub, scale_sortedDefectAction g δ φ ψ hd hc hL c, TraceFamily.singletDefectAction_scale o f f' φ ψ N hd hc hL,
    defectAction_eq g δ _ _ hd hc hG hA hq hq' hL hf hg hf' hδ hN, sub_self]

theorem sortedDefectAnomaly_eq {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    sortedDefectAnomaly o g δ φ ψ L = f.singletDefectAnomaly o f' φ ψ N L := by
  refine sub_eq_zero.mp (eq_zero_of_scale _ fun c => ?_)
  rw [map_sub, scale_sortedDefectAnomaly g δ φ ψ hd hc hL c, TraceFamily.singletDefectAnomaly_scale o f f' φ ψ N hd hc
    hL, defectAnomaly_eq g δ _ _ hd hc hG hA hq hq' hL hf hg hf' hδ hN, sub_self]

/-- D3 for the numbers of words and singlets. -/
theorem sortedDefectAnomaly_variation : sortedDefectAnomaly o g δ φ ψ L =
    -partsTheta P (sortedDefectAction o (g.shift (eta (Defect.dim_pos hc) hG hq g))
      (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ L) := by
  refine eq_neg_iff_add_eq_zero.mpr (eq_zero_of_scale _ fun c => ?_)
  rw [map_add, scaleSinglets_map, scale_sortedDefectAnomaly g δ φ ψ hd hc hL c,
    scale_sortedDefectAction (P := P.extend) _ _ φ ψ hd hc hL c,
    defectAnomaly_variation hd hc hG hA hq hq' g δ _ _ hL]
  exact neg_add_cancel _

/-- The effective action at `ν_o = 1` depends only on the couplings at `ν_o = 1`. -/
theorem sortedDefectAction_atOne : partsAtOne o (sortedDefectAction o (g.atOne o) (δ.atOne o) φ ψ L) =
    partsAtOne o (sortedDefectAction o g δ φ ψ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [sortedDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl,
    sortedDefectAction_eq (g.atOne o) (δ.atOne o) φ ψ hd hc hG hA hq hq' hL (hf.atOne o)
      ((f.sum_map (Coeff.atOne o).toLinearMap).trans (congrArg _ hg)) (hf'.atOne o)
        ((f'.sum_map (Coeff.atOne o).toLinearMap).trans (congrArg _ hδ)) (N := f.vertexBound P) le_rfl]
  exact atOne_singletDefectSum f f' φ ψ _ _ _ _ _

end Sorted

/-! ## The effective action of a pair of uniform couplings with singlets -/

section Action

variable (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The effective action** of a theory with a defect and with singlets, as a function of the number `m` of the words
and of the number `n` of the singlets among them. The coefficients are polynomials in `ħ²` and the `ν_a` without
`ν_o`. It is the sum over the graphs for every presentation of `g` and `δ` by words (`singletDefectAction_eq`). -/
def singletDefectAction (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  partsAtOne o (sortedDefectAction o g.toSpace δ.toSpace φ ψ L)

/-- **The left side of the master equation** of a theory with a defect and with singlets, as a function of the numbers
of words and singlets. -/
def singletDefectAnomaly (L : ℝ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  partsAtOne o (sortedDefectAnomaly o g.toSpace δ.toSpace φ ψ L)

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A)

section Presentation

variable {L : ℝ} (hL : 0 < L) {f : TraceFamily q (h+r) (Coeff C R)}
  (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
  {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N)
include hd hc hG hA hq hq' hL hf hg hf' hδ hN

/-- **M3 for pairs with singlets: the sum over the graphs.** Every presentation of `g` and `δ` by words gives the
effective action. -/
theorem singletDefectAction_eq :
    singletDefectAction g δ φ ψ L = partsAtOne o (f.singletDefectAction o f' φ ψ N L) :=
  congrArg (partsAtOne o) (sortedDefectAction_eq g.toSpace δ.toSpace φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN)

/-- **M3 for pairs with singlets: the sum over the graphs for the left side of the master equation.** -/
theorem singletDefectAnomaly_eq :
    singletDefectAnomaly g δ φ ψ L = partsAtOne o (f.singletDefectAnomaly o f' φ ψ N L) :=
  congrArg (partsAtOne o) (sortedDefectAnomaly_eq g.toSpace δ.toSpace φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN)

end Presentation

/-! ### Values -/

variable (hs : SingletType q o) (hs' : SingletType q' o) (hτ : sizes τ o = 1)
include hq hq' hs hs' hτ

section Cutoff

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Singlet o)
  {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)} (hf' : f'.Singlet o)
include hf hf'

/-- **M3 with a cutoff, for a theory with a defect and with singlets.** For every finite set of indices with one index
of the type `o` and every even `κ` the regulated sum for the words in the entries of the matrices, with the loop
parameter `κ²`, is the sum over the numbers `m` of words and `n` of singlets of the values of the coefficients for the
exponent `2m - n`. -/
theorem singletDefectRegulated_ev (P : Parameters R) (κ : Subalgebra.center ℂ R) (N : ℕ) (ε L : ℝ) :
    Finite.regulated φ ψ ((κ : R) ^ 2) (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
      (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) N ε L =
        singletTotal o κ (sizes τ) (partsAtOne o (f.singletRegulated o f' φ ψ N ε L)) :=
  ((singletTotal_atOne o κ (sizes τ) _).trans
    (TraceFamily.singletDefectSum_value φ ψ hq hq' hs hs' hτ κ hf hf' P _ _ _ _ N)).symm

/-- The values of the regulated left side of the master equation. -/
theorem singletDefectRegulatedAnomaly_ev (P : Parameters R) (κ : Subalgebra.center ℂ R) (N : ℕ) (ε L : ℝ) :
    Finite.regulatedAnomaly φ ψ ((κ : R) ^ 2) (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
      (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) N ε L =
        singletTotal o κ (sizes τ) (partsAtOne o (f.singletRegulatedAnomaly o f' φ ψ N ε L)) :=
  ((singletTotal_atOne o κ (sizes τ) _).trans
    (TraceFamily.singletDefectSum_value φ ψ hq hq' hs hs' hτ κ hf hf' P _ _ _ _ N)).symm

end Cutoff

include hd hc hG hA

variable {L : ℝ} (hL : 0 < L) (κ : R) (hκ : P.parity κ = κ)
include hL

/-- **M3 for pairs with singlets: the values.** For every even `κ` the effective action of the theory of the matrix
entries with its defect, for the loop parameter `κ²`, is the sum over the numbers `m` of words and `n` of singlets of
the values of the coefficients for the exponent `2m - n`. -/
theorem singletDefectAction_ev : FiniteCoupling.action φ ψ (g.ev τ κ hκ) (δ.ev τ κ hκ) L =
    singletTotal o (P.evenCentral κ hκ) (sizes τ) (singletDefectAction g δ φ ψ L) := by
  obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
  rw [singletDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl, singletTotal_atOne]
  refine Eq.trans ?_ (TraceFamily.singletDefectSum_value φ ψ hq hq' hs hs' hτ (P.evenCentral κ hκ) h1 h1' P _ _ _ _
    _).symm
  exact FiniteCoupling.action_eq (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd hc φ ψ
    (hf.singlet_presentation τ hκ (g.ev τ κ hκ) (congrArg _ hg.symm)) (δ.presents_ev hf' hδ τ hκ)
      (f.vertexBound_expand τ (Names.self G)) hL

/-- The values of the left side of the master equation. -/
theorem singletDefectAnomaly_ev : FiniteCoupling.anomaly φ ψ (g.ev τ κ hκ) (δ.ev τ κ hκ) L =
    singletTotal o (P.evenCentral κ hκ) (sizes τ) (singletDefectAnomaly g δ φ ψ L) := by
  obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
  rw [singletDefectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl, singletTotal_atOne]
  refine Eq.trans ?_ (TraceFamily.singletDefectSum_value φ ψ hq hq' hs hs' hτ (P.evenCentral κ hκ) h1 h1' P _ _ _ _
    _).symm
  exact FiniteCoupling.anomaly_eq (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd hc φ ψ
    (hf.singlet_presentation τ hκ (g.ev τ κ hκ) (congrArg _ hg.symm)) (δ.presents_ev hf' hδ τ hκ)
      (f.vertexBound_expand τ (Names.self G)) hL

end Action

end HTProof.Uniform
end
