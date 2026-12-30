module

public import HTProof.Uniform.SingletDefectMaster
public import HTProof.Uniform.SingletSurfaces

/-!
# The effective action with a defect and singlets, by genus, words, singlets and closed index lines

Layer D, statement M3 of `SPEC.md`, section 8, for the pairs of uniform couplings with singlets of M6 and M8. For a
uniform coupling `g` of the bulk and `δ` on the defect, both with singlets,
`singletDefectActionPart g δ φ ψ L k b n l` is the part `W^L_{k,b,n,l}(g, δ)(φ, ψ)` of the effective action: the
coefficient of `ħ^(2k) ∏ ν_a^(l_a)` in the sum over the graphs with `n` remaining singlets and `b` new words in the
other letters. The powers of `ħ²` and `ν_a` in the coefficients of `g` and `δ` are included. The parts of the left side
of the master equation are `singletDefectAnomalyPart g δ φ ψ L k b n l`.

* `singletDefectAction_ev_parts`, `singletDefectAnomaly_ev_parts`: for every even `κ` the effective action of the
  theory of the matrix entries with its defect is the sum over `k`, `b`, `n` and `l` of
  `κ^(4k + 2b + 2∑l_a + n - 2) ∏ N_a^(l_a)` times the parts. By `singletDefectRegulated_ev_parts` this holds also with
  a cutoff. No exponent is negative, because the parts for which `4k + 2b + 2∑l_a + n` is less than two are zero
  (`TraceFamily.Singlet.defect_sorted`).
* `tendsto_singletDefectActionPart`, `singletDefectActionPart_small`: statement D2 for each part.
* `tendsto_singletDefectAnomalyPart`, `singletDefectAnomalyPart_variation`: statement D3 for each part.
* `singletDefectEta_eq_zero_iff_parts`: statement D4 for all parts.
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
  {q' : Types ι' C} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t}
  {P : Parameters R} {o : C}

/-! ## The numbers which occur -/

section Sorted

theorem SortedSinglets.add {V : Type} [AddCommGroup V] [Module ℂ V] {y y' : ℕ × ℕ →₀ V ⊗[ℂ] Coeff C R}
    (hy : SortedSinglets o y) (hy' : SortedSinglets o y') : SortedSinglets o (y + y') where
  le x hx := by
    by_cases h1 : y x = 0
    · exact hy'.le x fun h2 => hx (by rw [Finsupp.add_apply, h1, h2, add_zero])
    · exact hy.le x h1
  constant := by rw [Finsupp.add_apply, map_add, hy.constant, hy'.constant, add_zero]
  atOne x := by rw [Finsupp.add_apply, map_add, hy.atOne, hy'.atOne]

variable {τ : I → C} [Fintype I] {f : TraceFamily q (h+r) (Coeff C R)}
  {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)} (hf : f.Singlet o) (hf' : f'.Singlet o)
  (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ)
include hf hf'

/-- In the sums over the graphs with vertices of both kinds the singlets are among the new words, and there is at
least one word. -/
theorem singletMixedExpansion_le {x : ℕ × ℕ} (hx : ¬(x.2 ≤ x.1 ∧ 0 < x.1)) :
    f.singletMixedExpansion o G A f' F χ N x = 0 := by
  have hj := jointTraces_singlet hf hf'
  have h1 {m n : ℕ} (h2 : n ≤ m ∧ 0 < m) (y : Mixed h t r s σ (Coeff C R)) : (Finsupp.single (m, n) y) x = 0 :=
    Finsupp.single_eq_of_ne fun h0 => hx (by rw [h0]; exact h2)
  unfold TraceFamily.singletMixedExpansion
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
  split_ifs with hD
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hk : 0 < (unused p).card
    · exact h1 ⟨(alone_newWords p _ (alone_nextAll fun v => (hj (e v)).1)).le, cycleCount_pos hk _⟩ _
    · rw [show defectSurfaceTerm G A F (Defect.marked e) hD.1 hD.2 χ ((jointTraces f f').word ∘ e)
        ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p = 0 from dite_eq_right fun h => hk h.2,
          Finsupp.single_zero]
      rfl
  · rfl

/-- For a single remaining singlet the coefficients have no constant term. -/
theorem singletMixedExpansion_constant (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o)
    (hs' : SingletType q' o) : mapSum ((Coeff.constant (A := C) (R := R)).toLinearMap ∘ₗ (Coeff.atOne o).toLinearMap)
      (f.singletMixedExpansion o G A f' F χ N (1, 1)) = 0 := by
  let u : Coeff C R →ₗ[ℂ] R := (Coeff.constant (A := C) (R := R)).toLinearMap ∘ₗ (Coeff.atOne o).toLinearMap
  have hj := jointTraces_singlet hf hf'
  have h3 (K : ℕ × ℕ) (y : Mixed h t r s σ (Coeff C R)) (hK : K = (1, 1) → mapSum u y = 0) :
      mapSum u ((Finsupp.single K y) (1, 1)) = 0 := by
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact hK h
    · exact map_zero _
  unfold TraceFamily.singletMixedExpansion
  simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, map_smul, map_sum]
  refine Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
  by_cases hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty
  swap
  · rw [dite_eq_right hD]
    exact map_zero _
  rw [dite_eq_left hD, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => h3 _ _ fun hK => ?_
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [show defectSurfaceTerm G A F (Defect.marked e) hD.1 hD.2 χ ((jointTraces f f').word ∘ e)
      ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p = 0 from dite_eq_right hp, map_zero]
  let x := (jointTraces f f').word ∘ e
  rw [mapSum_defectSurfaceTerm F u (Defect.marked e) hD.1 hD.2 χ x _ _ p hp.1 hp.2]
  by_cases hz : ∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) (Defect.marked e) d)
      (labels (lists x) (ofLex d).1) (labels (lists x) (ofLex d).2) = 0
  · rw [hz, zero_smul]
  have ho (d) (hd : d ∈ p.val) := opposite_jointPair hq hq' _ _ _ (Finset.prod_ne_zero_iff.mp hz d hd)
  have h4 : exponent o ((q.sum q').src ∘ labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) = 1 := by
    obtain ⟨h5, h6⟩ := Prod.mk_inj.mp hK
    change 2 * cycleCount (newWords p (nextAll x)) - singlets o ((q.sum q').src ∘ labels (lists x) ∘ freeLabel p) = 1
    rw [h5, h6]
  have h5 : u (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) ((jointTraces f f').parity ∘ e)
      ((jointTraces f f').coeff ∘ e) Finset.univ) = 0 :=
    constant_matching x p (fun v => (hj (e v)).1) (fun v => (hj (e v)).2) (singletType_sum hs hs') ho hp.1 _ _ h4
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_))
  rw [h5]
  exact map_zero (coefficientMap _)

omit [Fintype I] in
/-- **The sums over all graphs of a theory with a defect have the properties of `SortedSinglets`**, for all functions
of the graphs: the singlets are among the words, there is at least one word, and the coefficient of a single singlet has
no constant term. -/
theorem TraceFamily.Singlet.defect_sorted [Fintype I] (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o)
    (hs' : SingletType q' o) (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J)
    (ψ : TestField (A.matrices q' τ).odd h t σ J) (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ)
    (s' : ℕ → ℕ → ℂ) : SortedSinglets o (partsAtOne o (f.singletDefectSum o f' φ ψ w v s' χ N)) := by
  let y := f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) χ N
  have h1 (x : ℕ × ℕ) : partsAtOne o (evaluateParts (Series.eval v) y) x =
      Series.eval v (mapSum (Coeff.atOne o).toLinearMap (y x)) := (eval_mapSum v _ (y x)).symm
  have h2 : SortedSinglets o (partsAtOne o (evaluateParts (Series.eval v) y)) := by
    refine ⟨fun x hx => ?_, ?_, fun x => mapAtOne_mapAtOne o _⟩
    · by_contra h3
      refine hx ?_
      rw [h1, singletMixedExpansion_le hf hf' (ambientTest _ _ φ ψ) χ N h3, map_zero, map_zero]
    · rw [h1, ← eval_mapSum]
      have h3 (y : Mixed h t r s σ (Coeff C R)) : mapSum (Coeff.constant (A := C) (R := R)).toLinearMap
          (mapSum (Coeff.atOne o).toLinearMap y) = mapSum ((Coeff.constant (A := C) (R := R)).toLinearMap ∘ₗ
            (Coeff.atOne o).toLinearMap) y := by
        refine LinearMap.congr_fun (f := (mapSum (Coeff.constant (A := C) (R := R)).toLinearMap).comp
          (mapSum (Coeff.atOne o).toLinearMap)) (Finsupp.lhom_ext fun d r => ?_) y
        rw [LinearMap.comp_apply, mapSum_single, mapSum_single, mapSum_single, LinearMap.lTensor_comp]
        rfl
      rw [h3, singletMixedExpansion_constant hf hf' (ambientTest _ _ φ ψ) χ N hq hq' hs hs', map_zero]
  rw [TraceFamily.singletDefectSum, map_add, map_add]
  exact ((hf.sorted (Names.self G) φ hq hs _ N w).add (hf'.sorted (G := theory G.odd A r) (Names.defect G A) _
    (opposite_theory hq') (singletType_defect hs hs') _ N w)).add h2

end Sorted

/-! ## The parts of the effective action -/

section Parts

variable {τ : I → C} [Fintype I] (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The part `W^L_{k,b,n,l}(g, δ)(φ, ψ)` of the effective action** of a theory with a defect: the coefficient of
`ħ^(2k) ∏ ν_a^(l_a)`, for `n` remaining singlets and `b` new words in the other letters. -/
def singletDefectActionPart (L : ℝ) (k b n : ℕ) (l : C →₀ ℕ) : Response σ R :=
  singletPart k b n l (singletDefectAction g δ φ ψ L)

/-- **The part of the left side of the master equation** of a theory with a defect: the coefficient of
`ħ^(2k) ∏ ν_a^(l_a)`, for `n` remaining singlets and `b` new words in the other letters. -/
def singletDefectAnomalyPart (L : ℝ) (k b n : ℕ) (l : C →₀ ℕ) : Response σ R :=
  singletPart k b n l (singletDefectAnomaly g δ φ ψ L)

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A)

section Values

variable (hs : SingletType q o) (hs' : SingletType q' o)
include hq hq' hs hs'

/-- **M3 with a cutoff, for a theory with a defect and with singlets.** For every finite set of indices with one index
of the type `o` and every even `κ` the regulated sum over the graphs in the theory of the matrix entries, with the
loop parameter `κ²`, is the sum over the powers `k` of `ħ²` and `l_a` of the `ν_a` and the numbers `b` of new words and
`n` of remaining singlets of `κ^(4k + 2b + 2∑l_a + n - 2) ∏ N_a^(l_a)` times the parts of the sum for the words without
indices. -/
theorem singletDefectRegulated_ev_parts {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Singlet o)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)} (hf' : f'.Singlet o) (hτ : sizes τ o = 1) (P : Parameters R)
    (κ : Subalgebra.center ℂ R) (N : ℕ) (ε L : ℝ) :
    Finite.regulated φ ψ ((κ : R) ^ 2) (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
      (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) N ε L =
        ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
          (singletFactor (κ : R) (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
            (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 (partsAtOne o (f.singletRegulated o f' φ ψ N ε L))) := by
  rw [singletDefectRegulated_ev φ ψ hq hq' hs hs' hτ hf hf' P κ N ε L]
  exact singletTotal_eq_finsum (hf.defect_sorted hf' _ N hq hq' hs hs' φ ψ _ _ _) κ (sizes τ)

include hd hc hG hA

variable {L : ℝ} (hL : 0 < L)
include hL

/-- The effective action has the properties of `SortedSinglets`. -/
theorem singletDefectAction_sorted : SortedSinglets o (singletDefectAction g δ φ ψ L) := by
  obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
  rw [singletDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  exact h1.defect_sorted h1' _ _ hq hq' hs hs' φ ψ _ _ _

/-- The left side of the master equation has the properties of `SortedSinglets`. -/
theorem singletDefectAnomaly_sorted : SortedSinglets o (singletDefectAnomaly g δ φ ψ L) := by
  obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
  rw [singletDefectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  exact h1.defect_sorted h1' _ _ hq hq' hs hs' φ ψ _ _ _

variable (hτ : sizes τ o = 1) (κ : R) (hκ : P.parity κ = κ)
include hτ

/-- **M3 for pairs with singlets: the values.** For every finite set of indices with one index of the type `o` and
every even `κ` the effective action of the theory of the matrix entries with its defect, for the loop parameter `κ²`,
is the sum over the powers `k` of `ħ²` and `l_a` of the `ν_a` and the numbers `b` of new words and `n` of remaining
singlets of `κ^(4k + 2b + 2∑l_a + n - 2) ∏ N_a^(l_a) W^L_{k,b,n,l}(g, δ)(φ, ψ)`. Only finitely many are not zero. -/
theorem singletDefectAction_ev_parts : FiniteCoupling.action φ ψ (g.ev τ κ hκ) (δ.ev τ κ hκ) L =
    ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
      (singletFactor κ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (singletDefectActionPart g δ φ ψ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [singletDefectAction_ev g δ φ ψ hd hc hG hA hq hq' hs hs' hτ hL κ hκ,
    singletTotal_eq_finsum (singletDefectAction_sorted g δ φ ψ hd hc hG hA hq hq' hs hs' hL)]
  rfl

/-- The values of the left side of the master equation. -/
theorem singletDefectAnomaly_ev_parts : FiniteCoupling.anomaly φ ψ (g.ev τ κ hκ) (δ.ev τ κ hκ) L =
    ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
      (singletFactor κ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (singletDefectAnomalyPart g δ φ ψ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [singletDefectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hs hs' hτ hL κ hκ,
    singletTotal_eq_finsum (singletDefectAnomaly_sorted g δ φ ψ hd hc hG hA hq hq' hs hs' hL)]
  rfl

end Values

/-! ## Statements D2 to D4 for each part -/

variable {L : ℝ} (hL : 0 < L) (k b n : ℕ) (l : C →₀ ℕ)

section Limits

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
  (p : Response σ R →ₗ[ℂ] W)
include hd hc hG hA hq hq'

section

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N)
include hf hg hf' hδ hN hL

/-- **D2 with a defect and singlets, for each part.** The parts of the regulated sums converge without counterterms. -/
theorem tendsto_singletDefectActionPart :
    Tendsto (fun ε => p (singletPart k b n l (partsAtOne o (f.singletRegulated o f' φ ψ N ε L)))) (𝓝[>] 0)
      (𝓝 (p (singletDefectActionPart g δ φ ψ L k b n l))) :=
  tendsto_singletDefectAction g δ φ ψ hd hc hG hA hq hq' (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _)) hf hg hf' hδ hN hL

/-- The parts of the regulated left sides of the master equation converge. -/
theorem tendsto_singletDefectAnomalyPart :
    Tendsto (fun ε => p (singletPart k b n l (partsAtOne o (f.singletRegulatedAnomaly o f' φ ψ N ε L)))) (𝓝[>] 0)
      (𝓝 (p (singletDefectAnomalyPart g δ φ ψ L k b n l))) :=
  tendsto_singletDefectAnomaly g δ φ ψ hd hc hG hA hq hq' (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _)) hf hg hf' hδ hN hL

end

/-- **D2 at small scales, with a defect and singlets, for each part.** For `L → 0` the part tends to the integral of
the terms of `g` with `ħ^(2k) ∏ ν_a^(l_a)`, `b` words in the other letters and `n` letters of singlets over the bulk
plus that of the terms of `δ` of this form over the defect. -/
theorem singletDefectActionPart_small : Tendsto (fun L => p (singletDefectActionPart g δ φ ψ L k b n l)) (𝓝[>] 0)
    (𝓝 (p (singletPart k b n l (singletIntegral o (G.matrices q τ) (Names.self G) φ g.val +
      singletIntegral o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
        (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val)))) :=
  singletDefectAction_small g δ φ ψ hd hc hG hA hq hq' (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _))

end Limits

variable (hs : SingletType q o) (hs' : SingletType q' o)
include hL

/-- **D3 with a defect and singlets, for each part.** The part of the left side of the master equation is minus the
coefficient of `θ` on the right in the same part of the effective action at
`(g + θ η^o_∞(g), δ + θ η^o_(Y,∞)(g, δ))`. -/
theorem singletDefectAnomalyPart_variation : singletDefectAnomalyPart g δ φ ψ L k b n l =
    -(coeff P.parity).lTensor _ (singletDefectActionPart (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g))
      (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)) φ ψ L k b n l) := by
  refine (congrArg (singletPart k b n l)
    (singletDefectAnomaly_variation hd hc hG hA hq hq' hs hs' g δ hL φ ψ)).trans ?_
  exact (map_neg (singletPart k b n l) _).trans (congrArg Neg.neg (singletPart_theta k b n l _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with a defect and singlets, for all parts.** Both vector fields are zero at `(g, δ)` if and only if all parts
of the left side of the master equation are zero, for all finite sets of indices with one index of the type `o` and
all test fields, at one scale `L > 0`. -/
theorem singletDefectEta_eq_zero_iff_parts : singletEta (Defect.dim_pos hc) hG hq hs g = 0 ∧
    singletDefectEta hd hc hA hq hq' hs hs' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C), sizes τ o = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
        (k b n : ℕ) (l : C →₀ ℕ), singletDefectAnomalyPart g δ φ ψ L k b n l = 0 := by
  refine (singletDefectEta_eq_zero_iff hd hc hG hA hq hq' hs hs' g δ hL).trans (forall_congr' fun I =>
    ⟨fun h1 _ τ hτ σ J _ _ _ φ ψ k b n l => ?_, fun h1 => ?_⟩)
  · rw [singletDefectAnomalyPart, h1 τ hτ φ ψ, map_zero]
  · intro _ τ hτ σ J _ _ _ φ ψ
    exact (singletDefectAnomaly_sorted g δ φ ψ hd hc hG hA hq hq' hs hs' hL).eq_zero fun k b n l => h1 τ hτ φ ψ k b n l

end Parts

end HTProof.Uniform
end
