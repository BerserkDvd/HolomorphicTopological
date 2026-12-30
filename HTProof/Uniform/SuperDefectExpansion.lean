module

public import HTProof.Uniform.SuperDefect
public import HTProof.Uniform.SuperExpansion

/-!
# The sums over graphs with a defect for supermatrices

Layer F, for statement M7 of `SPEC.md`, section 8, with one defect. For families of products of closed words of the
bulk and on the defect the sum over the graphs of `DefectExpansion.lean` is written here with supertraces of the test
fields in place of the traces (`TraceFamily.superDefectSum`). It contains the graphs in the bulk, the graphs of the
theory on the defect and the graphs with vertices of both kinds. The coefficients are polynomials in `ħ²` and the
`ν_a`. By `TraceFamily.defectSum_super` the sum for the words in the blocks is the image of this one under the
homomorphism `S` of the coefficients.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed)
open scoped Classical

variable {ι κ C B I σ J R : Type} [Fintype B] [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s n : ℕ} {q : Types ι C} {q' : Types κ C} {ρ : B → C} {ϖ : B → Bool} {τ : I → B} [Fintype I]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-! ## The terms of the graphs with supertraces -/

section Terms

variable (F : TestField (Sum.elim ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd
  ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd) (h+r) (t+s) σ J)

/-- **The term of a matching with supertraces**, for vertices of both kinds. It is the term of `defectSurfaceTerm`,
where the remaining letters are evaluated on the test field `F` for the entries of the supermatrices, in the
supertraces of the new words. -/
def superDefectTerm (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) : Mixed h t r s σ (Coeff C R) :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let a := labels (lists x)
    let E := colors D (owner (lists x)) a p
    (χ D (graph p) E * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) a) p) •
        traceSum (a ∘ freeLabel p) (newWords p (nextAll x)) fun z : Fin _ → Entry (q.sum q') ρ =>
          traceSign ϖ (Sum.elim G.odd A.odd) (newWords p (nextAll x)) z •
            traceSum (splitEntry ∘ z) (newWords p (nextAll x)) fun y : Fin _ →
              Entry ((superTypes q ρ).sum (superTypes q' ρ)) τ => polynomial F D hD hu (splitEntry ∘ y) (freeOwner p)
                (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ) (graph p) hp.1
                  hp.2 E (allowed D _ a p) (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  else 0

/-- **M7 for the terms of a matching with vertices of both kinds.** The terms of a matching for the words in the blocks,
with the signs of the supertraces, summed over the types of all indices, are the image under `S` of the term with
supertraces. -/
theorem sum_defectSurfaceTerm (hq : Opposite q G) (hq' : Opposite q' A) (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (hu : Dᶜ.Nonempty) (χ : Orientation) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label), defectSurfaceTerm (G.supermatrices q ρ ϖ)
      (A.supermatrices q' ρ ϖ) F D hD hu χ (fun v => (x v).super (SuperNames.joint ϖ G A) (y v)) u (fun v =>
        traceSign ϖ (Sum.elim G.odd A.odd) (x v).next (entries (x v).closed (y v)) • superCoeff R ρ ϖ (c v)) p =
          mapSum (superCoeff R ρ ϖ).toLinearMap (superDefectTerm F D hD hu χ x u c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [superDefectTerm, dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hp
  let a := labels (lists x)
  let w := owner (lists x)
  let nx := nextAll x
  let G' := G.supermatrices q ρ ϖ
  let A' := A.supermatrices q' ρ ϖ
  let e := SuperNames.joint (q := q) (q' := q') (ρ := ρ) ϖ G A
  let types := (superTypes q ρ).sum (superTypes q' ρ)
  let U := differences _ _ _ (arrange p (tensorJets (jets (lists x))))
  let V := superCoeff R ρ ϖ (collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ)
  let z₀ : ℂ := χ D (graph p) (colors D w a p)
  -- the formal sum for given remaining entries, as a function of the coefficient
  let S (y : Fin (unused p).card → Entry types τ) : Mixed h t r s σ ℂ := polynomial F D hD hu (splitEntry ∘ y)
    (freeOwner p) (1 : ℂ) (graph p) hp.1 hp.2 (colors D w a p) (allowed D w a p) U
  have hS {E' : Finset (Fin p.val.card)} (hE : E' = colors D w a p) (hE' : E' ⊆ (graph p).edgeSet D) (y) {S' : Type}
      [Ring S'] [Algebra ℂ S'] (v : S') : polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) v (graph p) hp.1 hp.2 E'
        hE' U = coefficientMap (S y) v := by
    subst hE
    exact polynomial_coefficient F D hD hu _ _ _ _ _ _ _ _ _
  let Φ₀ (z : Fin (unused p).card → Entry (q.sum q') ρ) :
      MvPolynomial (Option B) ℂ →ₗ[ℂ] Mixed h t r s σ (Coeff B R) :=
    ∑ y : {y : Fin (unused p).card → I // ∀ s, τ (y s) = types.src ((splitEntry ∘ z) s) ∧
      τ (y (newWords p nx s)) = types.tgt ((splitEntry ∘ z) s)},
        (coefficientMap (S fun s => ⟨((splitEntry ∘ z) s, y.1 s, y.1 (newWords p nx s)), y.2 s⟩)).comp
          ((LinearMap.mulRight ℂ V).comp ((TensorProduct.mk ℂ _ R).flip 1))
  have hΦ (z m) : Φ₀ z m = traceSum (splitEntry ∘ z) (newWords p nx) fun y =>
      coefficientMap (S y) ((m ⊗ₜ[ℂ] 1) * V) := by
    rw [LinearMap.sum_apply]
    rfl
  -- the term for given letters
  let term (b : Fin (JetWord.size (lists x)) → Entry q ρ ⊕ Entry q' ρ) (v : Coeff B R) :
      Mixed h t r s σ (Coeff B R) := (χ D (graph p) (colors D w b p) * wickFactor (oddPlaces (Sum.elim G'.odd A'.odd) b)
    (Pairing.Defect.Intrinsic.pair G' A' D w b) p) • traceSum (b ∘ freeLabel p) (newWords p nx) fun y =>
      polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (surface p nx types b R * v) (graph p) hp.1 hp.2
        (colors D w b p) (allowed D w b p) U
  have h1 (y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label)) : defectSurfaceTerm G' A' F D hD hu χ
      (fun v => (x v).super e (y v)) u (fun v => traceSign ϖ (Sum.elim G.odd A.odd) (x v).next
        (entries (x v).closed (y v)) • superCoeff R ρ ϖ (c v)) p =
          (∏ v, traceSign ϖ (Sum.elim G.odd A.odd) (x v).next (entries (x v).closed (y v))) •
          (signs (oddPlaces (blockOdd ϖ (Sum.elim G.odd A.odd)) (entries (closed_nextAll x) (joinIndices x y)))
              (grouped w) (grouped (rankOf p)) *
            ∏ d ∈ p.val, jointPair G' A' (internal w D d)
              (splitEntry (entries (closed_nextAll x) (joinIndices x y) (ofLex d).1))
                (splitEntry (entries (closed_nextAll x) (joinIndices x y) (ofLex d).2))) •
            (z₀ • Φ₀ (entries (closed_nextAll x) (joinIndices x y) ∘ freeLabel p)) (surfacePolynomial p nx
              (superTypes (q.sum q') ρ) (entries (closed_nextAll x) (joinIndices x y))) := by
    let b := entries (closed_nextAll x) (joinIndices x y)
    refine (dite_eq_left hp).trans ?_
    refine Eq.trans (b := term (splitEntry ∘ b) ((∏ v, traceSign ϖ (Sum.elim G.odd A.odd) (x v).next
      (entries (x v).closed (y v))) • V)) ?_ ?_
    · refine congrArg₂ term (labels_super e x y) ?_
      refine (collect_super e x y u _).trans ((collect_scalars _ _ _ _).trans ?_)
      exact congrArg (_ • ·) (collect_map _ _ _ _ _).symm
    · have hE : colors D w (splitEntry ∘ b) p = colors D w a p :=
        colors_entries D w (closed_nextAll x) (joinIndices x y) p
      have h2 : oddPlaces (Sum.elim G'.odd A'.odd) (splitEntry ∘ b) = oddPlaces (blockOdd ϖ (Sum.elim G.odd A.odd)) b :=
        Finset.filter_congr fun s _ => iff_of_eq (congrArg (· = true) (e.odd_eq (b s)))
      have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G' A' D w (splitEntry ∘ b) d =
          ∏ d ∈ p.val, jointPair G' A' (internal w D d) (splitEntry (b (ofLex d).1)) (splitEntry (b (ofLex d).2)) :=
        Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
      have h5 : surface p nx types (splitEntry ∘ b) R = surfacePolynomial p nx (superTypes (q.sum q') ρ) b ⊗ₜ[ℂ] 1 :=
        surface_super e p nx b
      have h4 (z : ℂ) : (traceSum ((splitEntry ∘ b) ∘ freeLabel p) (newWords p nx) fun y =>
          polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (surface p nx types (splitEntry ∘ b) R * z • V) (graph p)
            hp.1 hp.2 (colors D w (splitEntry ∘ b) p) (allowed D w (splitEntry ∘ b) p) U) =
              z • Φ₀ (b ∘ freeLabel p) (surfacePolynomial p nx (superTypes (q.sum q') ρ) b) := by
        rw [hΦ, ← traceSum_smul]
        refine congrArg (traceSum _ _) (funext fun y => ?_)
        rw [hS hE, h5, mul_smul_comm, map_smul]
      dsimp only [term]
      rw [h4, wickFactor, h2, h3, hE, smul_comm]
      refine congrArg (_ • ·) ?_
      rw [mul_comm, mul_smul]
      rfl
  refine (Finset.sum_congr rfl fun y _ => h1 y).trans ((sum_blocks x p (fun d => jointPair G A (internal w D d))
    (fun d y z => jointPair G' A' (internal w D d) (splitEntry y) (splitEntry z)) (fun d => jointPair_super ϖ _)
      (fun d => opposite_jointPair hq hq' _) fun z => z₀ • Φ₀ z).trans ?_)
  have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G A D w a d =
      ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
  have h4 : superCoeff R ρ ϖ (tupleSurface x p R) =
      superVariables ρ ϖ (surfacePolynomial p nx (q.sum q') a) ⊗ₜ[ℂ] 1 := superCoeff_tmul _ _ _ _
  let X : Mixed h t r s σ (Coeff C R) :=
    traceSum (a ∘ freeLabel p) (newWords p nx) fun z : Fin _ → Entry (q.sum q') ρ =>
      traceSign ϖ (Sum.elim G.odd A.odd) (newWords p nx) z • traceSum (splitEntry ∘ z) (newWords p nx) fun y =>
        polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (tupleSurface x p R *
          collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ) (graph p) hp.1 hp.2 (colors D w a p)
            (allowed D w a p) U
  have h5 : superDefectTerm F D hD hu χ x u c p =
      (signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w) (grouped (rankOf p)) *
        ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2)) • z₀ • X := by
    rw [show superDefectTerm F D hD hu χ x u c p = (z₀ * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (Pairing.Defect.Intrinsic.pair G A D w a) p) • X from dite_eq_left hp, wickFactor, h3, smul_smul, mul_comm z₀]
  rw [h5, map_smul, map_smul]
  refine congrArg (_ • ·) ?_
  have h6 (z : Fin (unused p).card → Entry (q.sum q') ρ) : (z₀ • Φ₀ z)
      (superVariables ρ ϖ (surfacePolynomial p nx (q.sum q') a)) = z₀ • mapSum (superCoeff R ρ ϖ).toLinearMap
        (traceSum (splitEntry ∘ z) (newWords p nx) fun y => polynomial F D hD hu (splitEntry ∘ y) (freeOwner p)
          (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ) (graph p) hp.1 hp.2
            (colors D w a p) (allowed D w a p) U) := by
    rw [LinearMap.smul_apply, hΦ]
    refine congrArg (z₀ • ·) ?_
    refine Eq.trans ?_ (traceSum_map _ _ (mapSum (superCoeff R ρ ϖ).toLinearMap).toAddMonoidHom _).symm
    refine congrArg (traceSum _ _) (funext fun y => ?_)
    change _ = mapSum _ (polynomial F D hD hu _ _ _ _ _ _ _ _ _)
    rw [hS rfl, mapSum_coefficientMap, AlgHom.toLinearMap_apply, map_mul (superCoeff R ρ ϖ), h4]
  refine Eq.trans ?_ (congrArg (z₀ • ·)
    (traceSum_map _ _ (mapSum (superCoeff R ρ ϖ).toLinearMap).toAddMonoidHom _).symm)
  rw [← traceSum_smul]
  refine congrArg (traceSum _ _) (funext fun z => ?_)
  change _ • (z₀ • Φ₀ z) _ = z₀ • mapSum _ (_ • traceSum _ _ _)
  rw [map_smul, h6, smul_comm]

end Terms

/-! ## Families of words -/

section Family

variable (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
  (χ : Orientation) (N : ℕ)

/-- **The formal sum with supertraces over the graphs with vertices of both kinds** and fewer than `N` vertices, as a
function of the number of the supertraces. -/
def TraceFamily.superMixedExpansion (F : TestField (Sum.elim ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd
    ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd) (h+r) (t+s) σ J) :
    ℕ →₀ Mixed h t r s σ (Coeff C R) :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → f.Index ⊕ f'.Index,
    if hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty then
      ∑ p, Finsupp.single (cycleCount (newWords p (nextAll ((jointTraces f f').word ∘ e))))
        (superDefectTerm F (Defect.marked e) hD.1 hD.2 χ ((jointTraces f f').word ∘ e)
          ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p)
    else 0

/-- **M7 for the graphs with vertices of both kinds.** The formal sum for the words in the blocks is the image under `S`
of the formal sum with supertraces. -/
theorem TraceFamily.mixedExpansion_super (hq : Opposite q G) (hq' : Opposite q' A)
    (F : TestField (Sum.elim ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd
      ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd) (h+r) (t+s) σ J) :
    (f.super (SuperNames.self ϖ G)).mixedExpansion (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ)
      (f'.super (SuperNames.defect ϖ G A)) F χ N =
        Finsupp.mapRange.linearMap (mapSum (superCoeff R ρ ϖ).toLinearMap) (f.superMixedExpansion f' χ N F) := by
  have hs (b : ℕ) (y : Mixed h t r s σ (Coeff C R)) :
      Finsupp.mapRange.linearMap (mapSum (superCoeff R ρ ϖ).toLinearMap) (Finsupp.single b y) =
        Finsupp.single b (mapSum (superCoeff R ρ ϖ).toLinearMap y) :=
    Finsupp.mapRange_single (hf := map_zero (mapSum (superCoeff R ρ ϖ).toLinearMap))
  rw [TraceFamily.mixedExpansion, TraceFamily.superMixedExpansion, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, sum_superIndex]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  refine (Finset.sum_congr rfl fun y _ => superTuple_congr f f' (fun D x a c =>
    if hD : D.Nonempty ∧ Dᶜ.Nonempty then ∑ p, Finsupp.single (cycleCount (newWords p (nextAll x)))
      (defectSurfaceTerm (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) F D hD.1 hD.2 χ x a c p) else 0) u y).trans ?_
  by_cases hD : (Defect.marked u).Nonempty ∧ (Defect.marked u)ᶜ.Nonempty
  swap
  · rw [dite_eq_right hD, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hD
  rw [dite_eq_left hD, map_sum]
  let term (y : ∀ v, Typed ρ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label))
      (p : Matching (owner (lists ((jointTraces f f').word ∘ u)))) : ℕ →₀ Mixed h t r s σ (Coeff B R) :=
    Finsupp.single (cycleCount (newWords p (nextAll ((jointTraces f f').word ∘ u))))
      (defectSurfaceTerm (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) F (Defect.marked u) hD.1 hD.2 χ
        (fun v => ((jointTraces f f').word (u v)).super (SuperNames.joint ϖ G A) (y v)) ((jointTraces f f').parity ∘ u)
          (fun v => traceSign ϖ (Sum.elim G.odd A.odd) ((jointTraces f f').word (u v)).next
            (entries ((jointTraces f f').word (u v)).closed (y v)) •
              superCoeff R ρ ϖ ((jointTraces f f').coeff (u v))) p)
  refine Eq.trans (b := ∑ y, ∑ p, term y p) (Finset.sum_congr rfl fun y _ => dite_eq_left hD) (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hs, ← sum_defectSurfaceTerm F hq hq' (Defect.marked u) hD.1 hD.2 χ ((jointTraces f f').word ∘ u)
    ((jointTraces f f').parity ∘ u) ((jointTraces f f').coeff ∘ u) p]
  exact (map_sum (Finsupp.lsingle (R := ℂ) (M := Mixed h t r s σ (Coeff B R)) _) _ _).symm

/-! ## The whole sum over the graphs -/

variable (φ : TestField ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd (h+r) (t+s) σ J)
  (ψ : TestField ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd h t σ J)
  (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ)

/-- **The sum with supertraces over all graphs of a theory with a defect** and fewer than `N` vertices, as a function of
the number of the supertraces: the graphs in the bulk, the graphs of the theory on the defect and the graphs with
vertices of both kinds. The functions `w` and `v` are the values of the graphs, and `s'` and `χ` are their signs, as in
`TraceFamily.defectSum`. -/
def TraceFamily.superDefectSum : ℕ →₀ Response σ (Coeff C R) :=
  evaluateSum (IntegralSum.value w) (f.superExpansion (SuperNames.self ϖ G)
    (Names.self (G.supermatrices q ρ ϖ)) φ (s' (h+r+(t+s))) N) +
    evaluateSum (IntegralSum.value w) (f'.superExpansion (G := theory G.odd A r) (SuperNames.defect ϖ G A)
      (Names.defect (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ)) (test _ _ φ ψ) (s' (h+t)) N) +
    evaluateSum (Series.eval v) (f.superMixedExpansion f' χ N (ambientTest _ _ φ ψ))

/-- **M7 for the sums over all graphs of a theory with a defect.** -/
theorem TraceFamily.defectSum_super (hq : Opposite q G) (hq' : Opposite q' A) :
    (f.super (SuperNames.self ϖ G)).defectSum φ ψ (f'.super (SuperNames.defect ϖ G A)) w v s' χ N =
      superWords R ρ ϖ (Grassmann σ) (f.superDefectSum f' χ N φ ψ w v s') := by
  rw [TraceFamily.defectSum, TraceFamily.superDefectSum, map_add, map_add,
    ← evaluateSum_super (IntegralSum.value w) (value_mapSum w), ← evaluateSum_super (IntegralSum.value w)
      (value_mapSum w), ← evaluateSum_super (Series.eval v) (eval_mapSum v),
        TraceFamily.expansion_super _ _ φ (SuperNames.self_respects G) hq,
          TraceFamily.mixedExpansion_super f f' χ N hq hq']
  refine congrArg (fun y => _ + evaluateSum (IntegralSum.value w) y + _) ?_
  exact TraceFamily.expansion_super (F := theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r)
    (SuperNames.defect ϖ G A) (Names.defect (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ)) _
      (SuperNames.defect_respects ϖ G A) (opposite_theory hq') f' (s' (h+t)) N

end Family

end HTProof.Uniform
end
