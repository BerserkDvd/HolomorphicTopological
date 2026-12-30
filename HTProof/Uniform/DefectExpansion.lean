module

public import HTProof.Uniform.BlockFields
public import HTProof.Uniform.DefectBracket
public import HTProof.Uniform.DefectEta

/-!
# The sums over the graphs with a defect for products of words

Layer F, for statements M3 and M6 of `SPEC.md`, section 8. The graphs with vertices in the bulk and on the defect are
summed as formal sums (`Mixed`). Here is the formal sum for families of products of closed words of the bulk and on the
defect (`TraceFamily.mixedExpansion`), as a finitely supported function of the number `b` of the new words. The letters
which remain are evaluated on the test fields in the traces of the new words.

By `mixedExpansion_eq` the formal sum for the words in the entries of the matrices is the sum over `b` of `ħ^(b-1)`
times the values of the coefficients. By `defectSum_value` this holds for the whole sum over the graphs of the bulk
theory, of the theory on the defect and with vertices of both kinds, for every function of the graphs, in particular
for the regulated sums, for their limits and for the anomalies.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι κ C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s n : ℕ} {q : Types ι C} {q' : Types κ C}
  {τ : I → C} {R : Type} [Ring R] [Algebra ℂ R]

/-! ## The coefficients of a formal sum -/

/-- The formal sum of a graph is linear in the coefficient. -/
theorem polynomial_coefficient {ν : Type} {odd : ν → Bool} (φ : TestField odd (h+r) (t+s) σ J) {k m : ℕ}
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ν) (w : Fin k → Fin (n + 1))
    (Γ : Graph (n + 1) m) (hg : Γ.Connected) (hk : 0 < k) (E : Finset (Fin m)) (hE : E ⊆ Γ.edgeSet D)
    (Q : EdgeJets m (Fin k) (h+r)) (b : R) : polynomial φ D hD hu a w b Γ hg hk E hE Q =
      coefficientMap (polynomial φ D hD hu a w (1 : ℂ) Γ hg hk E hE Q) b := by
  change _ = mapSum _ _
  simp only [polynomial, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => congrArg (_ • ·) ?_
  cases m with
  | zero => exact (map_zero _).symm
  | succ m =>
    simp only [Pairing.Defect.Intrinsic.edgeWord, map_sum, mapSum_single, LinearMap.lTensor_tmul,
      LinearMap.toSpanSingleton_apply, one_smul]

omit [LinearOrder σ] [Fintype σ] in
theorem eval_mapSum {S : Type} [Ring S] [Algebra ℂ S] (v : Diagram h t r s → ℂ) (u : R →ₗ[ℂ] S)
  (x : Mixed h t r s σ R) :
    Series.eval v (mapSum u x) = u.lTensor _ (Series.eval v x) := by
  refine LinearMap.congr_fun (f := (Series.eval v).comp (mapSum u)) (g := (u.lTensor _).comp (Series.eval v))
    (Finsupp.lhom_ext fun d x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapSum_single]
  have h1 {S : Type} [Ring S] [Algebra ℂ S] (x : Response σ S) : Series.eval v (Finsupp.single d x) = v d • x := by
    rw [Series.eval, Finsupp.lsum_single]
    rfl
  rw [h1, h1, map_smul]

/-! ## The terms of the graphs -/

section Terms

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) [Fintype I]
  (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J)

/-- **The term of a matching** of the letters of products of closed words of the bulk and on the defect. The vertices
in `D` are on the defect. The signs and the pairings are those of the fields without indices, and the remaining
letters are evaluated on the test field `F` for the entries of the matrices, in the traces of the new words. -/
def defectSurfaceTerm (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) : Mixed h t r s σ (Coeff C R) :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let a := labels (lists x)
    let E := colors D (owner (lists x)) a p
    (χ D (graph p) E * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) a) p) •
        traceSum (a ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          polynomial F D hD hu (splitEntry ∘ y) (freeOwner p)
            (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ) (graph p) hp.1
              hp.2 E
              (allowed D _ a p) (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  else 0

variable {G A}

omit [Fintype I] in
/-- The kinds of the letters do not depend on the indices, so the edges of the defect do not either. -/
theorem colors_entries {l : ℕ} (D : Finset (Fin (n + 1))) (w : Fin l → Fin (n + 1)) {a : Fin l → ι ⊕ κ}
  {π : Perm (Fin l)}
    (hπ : (q.sum q').Closed a π) (y : Typed τ ((q.sum q').src ∘ a)) (p : Matching w) :
    colors D w (splitEntry ∘ entries hπ y) p = colors D w a p := by
  have h1 (l : ι ⊕ κ) (b b' : I) (h2) : (splitEntry (q := q) (q' := q') (τ := τ) ⟨(l, b, b'), h2⟩).isRight =
    l.isRight := by
    rcases l with i | i <;> rfl
  refine Finset.filter_congr fun i _ => ?_
  change internal w D (label p i) ∧ (splitEntry _).isRight = true ∧ (splitEntry _).isRight = true ↔ _
  rw [entries, entries, h1, h1]
  rfl

/-- The term of a matching for given letters `b` with the coefficient `v`. -/
def listedTerm {l : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
      (hu : Dᶜ.Nonempty)
    (χ : Orientation) (ħ v : R) {w : Fin l → Fin (n + 1)} (p : Matching w) (hg : (graph p).Connected)
    (hk : 0 < (unused p).card) (U : EdgeJets p.val.card (Fin (unused p).card) (h+r)) (b : Fin l → ι ⊕ κ) :
    Mixed h t r s σ R :=
  (χ D (graph p) (colors D w b p) * wickFactor (oddPlaces (Sum.elim G.odd A.odd) b)
    (Pairing.Defect.Intrinsic.pair G A D w b) p) • polynomial F D hD hu (b ∘ freeLabel p) (freeOwner p)
      (ħ ^ loops (n + 1) p.val.card * v) (graph p) hg hk (colors D w b p) (allowed D w b p) U

omit [Fintype I] in
/-- The term for the entries of the matrices: the product of the pairings, times a formal sum which depends only on the
remaining letters and is linear in the coefficient. -/
theorem listedTerm_entries (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation) (ħ v : R)
    {l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (hg : (graph p).Connected) (hk : 0 < (unused p).card)
    (U : EdgeJets p.val.card (Fin (unused p).card) (h+r)) {a : Fin l → ι ⊕ κ} {π : Perm (Fin l)}
    (hπ : (q.sum q').Closed a π) (y : Typed τ ((q.sum q').src ∘ a)) :
    listedTerm (G.matrices q τ) (A.matrices q' τ) F D hD hu χ ħ v p hg hk U (splitEntry ∘ entries hπ y) =
      (∏ d ∈ p.val, jointPair (G.matrices q τ) (A.matrices q' τ) (internal w D d)
        (splitEntry (entries hπ y (ofLex d).1)) (splitEntry (entries hπ y (ofLex d).2))) •
          (χ D (graph p) (colors D w a p) * signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w)
            (grouped (rankOf p))) •
            coefficientMap (polynomial F D hD hu (splitEntry ∘ entries hπ y ∘ freeLabel p) (freeOwner p) (1 : ℂ)
              (graph p)
              hg hk (colors D w a p) (allowed D w a p) U) (ħ ^ loops (n + 1) p.val.card * v) := by
  have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair (G.matrices q τ) (A.matrices q' τ) D w
      (splitEntry ∘ entries hπ y) d = ∏ d ∈ p.val, jointPair (G.matrices q τ) (A.matrices q' τ) (internal w D d)
        (splitEntry (entries hπ y (ofLex d).1)) (splitEntry (entries hπ y (ofLex d).2)) :=
    Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
  have h4 : oddPlaces (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (splitEntry ∘ entries hπ y) =
      oddPlaces (Sum.elim G.odd A.odd) a := oddPlaces_name (Names.joint G A) hπ y
  have h5 {E' : Finset (Fin p.val.card)} (hE : E' = colors D w a p) (hE' : E' ⊆ (graph p).edgeSet D) (v : R) :
      polynomial F D hD hu ((splitEntry ∘ entries hπ y) ∘ freeLabel p) (freeOwner p) v (graph p) hg hk E' hE' U =
        coefficientMap (polynomial F D hD hu (splitEntry ∘ entries hπ y ∘ freeLabel p) (freeOwner p) (1 : ℂ) (graph p)
          hg hk (colors D w a p) (allowed D w a p) U) v := by
    subst hE
    exact polynomial_coefficient F D hD hu _ _ _ _ _ _ _ _ _
  rw [listedTerm, h5 (colors_entries D w hπ y p), colors_entries D w hπ y p, wickFactor, h3, h4, ← mul_assoc,
    mul_comm (_ * _) (∏ d ∈ p.val, _), mul_smul]

/-- The term for the words without indices, with the pairings written as a separate factor. -/
theorem defectSurfaceTerm_eq (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) (hg : (graph p).Connected) (hk : 0 < (unused p).card) :
    defectSurfaceTerm G A F D hD hu χ x u c p =
      (∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) D d) (labels (lists x) (ofLex d).1)
        (labels (lists x) (ofLex d).2)) • (χ D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) *
          signs (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x))) (grouped (owner (lists x)))
            (grouped (rankOf p))) •
            traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y => coefficientMap
              (polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (1 : ℂ) (graph p) hg hk
                (colors D (owner (lists x)) (labels (lists x)) p) (allowed D _ _ p)
                  (differences _ _ _ (arrange p (tensorJets (jets (lists x))))))
                    (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ) := by
  have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x)) d =
      ∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) D d) (labels (lists x) (ofLex d).1)
        (labels (lists x) (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => pair_eq D _ _ (p.prop.ordered d hd).ne
  refine (dite_eq_left ⟨hg, hk⟩).trans ?_
  dsimp only
  rw [wickFactor, h3, ← mul_assoc, mul_comm (_ * _) (∏ d ∈ p.val, _), mul_smul]
  refine congrArg (_ • ·) (congrArg (_ • ·) (congrArg _ (funext fun y => ?_)))
  exact polynomial_coefficient F D hD hu _ _ _ _ _ _ _ _ _

omit [LinearOrder σ] [Fintype σ] in
/-- A linear map of the coefficients of a sum over the indices. -/
theorem mapSum_traceSum {D S ι : Type} {q : Types ι C} [Ring S] [Algebra ℂ S] (u : S →ₗ[ℂ] R) {k : ℕ} (i : Fin k → ι)
    (π : Perm (Fin k)) (x : (Fin k → Entry q τ) → D →₀ Response σ ℂ) (z : S) :
    mapSum u (traceSum i π fun y => coefficientMap (x y) z) = traceSum i π fun y => coefficientMap (x y) (u z) := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
  exact mapSum_coefficientMap _ _ _

/-- **The sum over all indices of the terms of a matching** with vertices of both kinds, for the words in the entries of
the matrices with arbitrary coefficients `b v`. Every closed index line gives the number of the indices of its type. -/
theorem sum_term_of (hq : Opposite q G) (hq' : Opposite q' A) (ħ : R) (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (hu : Dᶜ.Nonempty) (χ : Orientation) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
    (b : Fin (n + 1) → R) (p : Matching (owner (lists x))) (hg : (graph p).Connected) (hk : 0 < (unused p).card) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), term D hD hu (G.matrices q τ) (A.matrices q' τ) F χ ħ
      (fun v => (x v).entry (Names.joint G A) (y v)) u b p =
      (∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) D d) (labels (lists x) (ofLex d).1)
        (labels (lists x) (ofLex d).2)) • (χ D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) *
          signs (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x))) (grouped (owner (lists x)))
            (grouped (rankOf p))) •
            traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y => coefficientMap
              (polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (1 : ℂ) (graph p) hg hk
                (colors D (owner (lists x)) (labels (lists x)) p) (allowed D _ _ p)
                  (differences _ _ _ (arrange p (tensorJets (jets (lists x))))))
                    ((∏ c : ClosedLine p (nextAll x),
                      sizes τ (lineType p (nextAll x) (q.sum q') (labels (lists x)) c)) •
                        (ħ ^ loops (n + 1) p.val.card *
                          collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u b Finset.univ)) := by
  let a := labels (lists x)
  let w := owner (lists x)
  let hσ := closed_nextAll x
  let U := differences _ _ _ (arrange p (tensorJets (jets (lists x))))
  let f := degree (Sum.elim G.odd A.odd) ∘ lists x
  let z : ℂ := χ D (graph p) (colors D w a p) * signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w)
    (grouped (rankOf p))
  let Φ (y : Fin (unused p).card → Entry (q.sum q') τ) : R →ₗ[ℂ] Mixed h t r s σ R := z • coefficientMap
    (polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (1 : ℂ) (graph p) hg hk (colors D w a p)
      (allowed D w a p) U)
  have h1 (y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label)) : term D hD hu (G.matrices q τ) (A.matrices q' τ) F χ ħ
      (fun v => (x v).entry (Names.joint G A) (y v)) u b p =
        listedTerm (G.matrices q τ) (A.matrices q' τ) F D hD hu χ ħ (collect f u b Finset.univ) (w := w) p
          hg hk U (splitEntry ∘ entries hσ (joinIndices x y)) :=
    (dite_eq_left ⟨hg, hk⟩).trans (congrArg₂ (fun c v => listedTerm (G.matrices q τ) (A.matrices q' τ) F D hD hu χ
      ħ v (w := w) p hg hk U c) (labels_entry x (Names.joint G A) y)
        (congrArg (fun f => collect f u b Finset.univ)
        (funext fun v => (x v).degree_entry (Names.joint G A) (y v))))
  refine (Finset.sum_congr rfl fun y _ => (h1 y).trans (listedTerm_entries F D hD hu χ ħ _ p hg hk U hσ
    (joinIndices x y))).trans ?_
  refine (sum_matching_of x p (fun d => jointPair G A (internal w D d))
    (fun d y z => jointPair (G.matrices q τ) (A.matrices q' τ) (internal w D d) (splitEntry y) (splitEntry z))
      (fun d => jointPair_entries _) (fun d => opposite_jointPair hq hq' _) Φ _).trans ?_
  exact congrArg (_ • ·) (traceSum_smul _ _ z _)

/-- A linear map of the coefficients of the term of a matching with vertices of both kinds. -/
theorem mapSum_defectSurfaceTerm {S : Type} [Ring S] [Algebra ℂ S] (v : Coeff C R →ₗ[ℂ] S)
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) (hg : (graph p).Connected) (hk : 0 < (unused p).card) :
    mapSum v (defectSurfaceTerm G A F D hD hu χ x u c p) =
      (∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) D d) (labels (lists x) (ofLex d).1)
        (labels (lists x) (ofLex d).2)) • (χ D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) *
          signs (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x))) (grouped (owner (lists x)))
            (grouped (rankOf p))) •
            traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y => coefficientMap
              (polynomial F D hD hu (splitEntry ∘ y) (freeOwner p) (1 : ℂ) (graph p) hg hk
                (colors D (owner (lists x)) (labels (lists x)) p) (allowed D _ _ p)
                  (differences _ _ _ (arrange p (tensorJets (jets (lists x))))))
                    (v (tupleSurface x p R *
                      collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ)) := by
  rw [defectSurfaceTerm_eq F D hD hu χ x u c p hg hk, map_smul, map_smul, mapSum_traceSum]

/-- **M3 for one graph with a defect.** The sum over all indices of the terms of a matching for the words in the
entries of the matrices is the term for the words without indices, with the value of the coefficient. -/
theorem sum_term (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R) (D : Finset (Fin (n + 1)))
  (hD : D.Nonempty)
    (hu : Dᶜ.Nonempty) (χ : Orientation) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), term D hD hu (G.matrices q τ) (A.matrices q' τ) F χ P.hbar
      (fun v => (x v).entry (Names.joint G A) (y v)) u
        (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) p =
      mapSum (boundaryValue P (sizes τ) (cycleCount (newWords p (nextAll x))))
        (defectSurfaceTerm G A F D hD hu χ x u c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [show defectSurfaceTerm G A F D hD hu χ x u c p = 0 from dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hp
  rw [sum_term_of F hq hq' P.hbar D hD hu χ x u _ p hp.1 hp.2,
    mapSum_defectSurfaceTerm F _ D hD hu χ x u c p hp.1 hp.2, weight_matching x p hp.1 hp.2 P _ u c]
  rfl

end Terms

/-! ## Families of words -/

section Family

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) [Fintype I]

/-- **The formal sum over the graphs with vertices of both kinds** and fewer than `N` vertices, for families of
products of closed words of the bulk and on the defect. It is a finitely supported function of the number of the new
words. The factor `χ` is a sign for every graph, and a graph with `n` vertices has the factor `1/n!`. -/
def TraceFamily.mixedExpansion (f : TraceFamily q (h+r) (Coeff C R))
    (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
    (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ) :
    ℕ →₀ Mixed h t r s σ (Coeff C R) :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → f.Index ⊕ f'.Index,
    if hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty then
      ∑ p, Finsupp.single (cycleCount (newWords p (nextAll ((jointTraces f f').word ∘ e))))
        (defectSurfaceTerm G A F (Defect.marked e) hD.1 hD.2 χ ((jointTraces f f').word ∘ e)
          ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p)
    else 0

variable {G A} {f : TraceFamily q (h+r) (Coeff C R)} {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- The sum over the matchings for a tuple of words in the entries of the matrices, with given coefficients. -/
theorem mixedTuple_joint_of (P : Parameters R) (ħ : R) (b : f.Index → R) (b' : f'.Index → R) (χ : Orientation)
    (u : Fin (n + 1) → f.Index ⊕ f'.Index)
    (y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label)) :
    Finite.mixedTuple φ ψ ħ (f.expandWith (Names.self G) b) (f'.expandWith (Names.defect G A) b') χ
      (fun v => jointIndex G A f f' P ⟨u v, y v⟩) =
    if hD : (Defect.marked u).Nonempty ∧ (Defect.marked u)ᶜ.Nonempty then
      ∑ p, term (Defect.marked u) hD.1 hD.2 (G.matrices q τ) (A.matrices q' τ) (ambientTest _ _ φ ψ) χ ħ
        (fun v => ((jointTraces f f').word (u v)).entry (Names.joint G A) (y v)) ((jointTraces f f').parity ∘ u)
          (fun v => Sum.elim b b' (u v)) p
    else 0 := by
  have h1 (v : Fin (n + 1)) := jointFamily_with (τ := τ) (G := G) (A := A) f f' P b b' ⟨u v, y v⟩
  have h2 : Defect.marked (fun v => jointIndex (τ := τ) G A f f' P ⟨u v, y v⟩) = Defect.marked u :=
    Finset.filter_congr fun v _ => iff_of_eq (congrArg (· = true) (jointIndex_kind f f' P ⟨u v, y v⟩))
  have h3 {D D' : Finset (Fin (n + 1))} {W W' : Fin (n + 1) → JetWord (Entry q τ ⊕ Entry q' τ) (h+r)}
      {a a' : Fin (n + 1) → ℕ} {c c' : Fin (n + 1) → R} (hD : D = D') (hW : W = W') (ha : a = a') (hc : c = c') :
      (if hD : D.Nonempty ∧ Dᶜ.Nonempty then ∑ p, term D hD.1 hD.2 (G.matrices q τ) (A.matrices q' τ)
        (ambientTest _ _ φ ψ) χ ħ W a c p else 0) = if hD : D'.Nonempty ∧ D'ᶜ.Nonempty then ∑ p, term D' hD.1 hD.2
          (G.matrices q τ) (A.matrices q' τ) (ambientTest _ _ φ ψ) χ ħ W' a' c' p else 0 := by rw [hD, hW, ha, hc]
  exact h3 h2 (funext fun v => (h1 v).1) (funext fun v => (h1 v).2.1) (funext fun v => (h1 v).2.2)

/-- The sum over the matchings for a tuple of words in the entries of the matrices. -/
theorem mixedTuple_joint (P : Parameters R) (χ : Orientation) (u : Fin (n + 1) → f.Index ⊕ f'.Index)
    (y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label)) :
    Finite.mixedTuple φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) χ
      (fun v => jointIndex G A f f' P ⟨u v, y v⟩) =
    if hD : (Defect.marked u).Nonempty ∧ (Defect.marked u)ᶜ.Nonempty then
      ∑ p, term (Defect.marked u) hD.1 hD.2 (G.matrices q τ) (A.matrices q' τ) (ambientTest _ _ φ ψ) χ P.hbar
        (fun v => ((jointTraces f f').word (u v)).entry (Names.joint G A) (y v)) ((jointTraces f f').parity ∘ u)
          (fun v => P.hbar ^ (((jointTraces f f').word (u v)).words - 1) *
            Coeff.value P (sizes τ) ((jointTraces f f').coeff (u v))) p
    else 0 := by
  refine (mixedTuple_joint_of φ ψ P P.hbar _ _ χ u y).trans ?_
  split_ifs with hD
  · refine Finset.sum_congr rfl fun p _ => congrArg (fun c => term _ hD.1 hD.2 _ _ _ _ _ _ _ c p) (funext fun v => ?_)
    rcases u v with i | i <;> rfl
  · rfl

/-- **M3 for the graphs with vertices of both kinds.** The formal sum for the words in the entries of the matrices is
the sum over `b` of `ħ^(b-1)` times the values of the coefficients for the words without indices. -/
theorem TraceFamily.mixedExpansion_eq (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R) (χ : Orientation)
    (N : ℕ) : Finite.mixedSum φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) χ N =
      boundarySum P (sizes τ) (f.mixedExpansion G A f' (ambientTest _ _ φ ψ) χ N) := by
  rw [TraceFamily.mixedExpansion, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finite.mixedOrder, map_smul, map_sum, sum_jointIndex]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  refine (Finset.sum_congr rfl fun y _ => mixedTuple_joint φ ψ P χ u y).trans ?_
  by_cases hD : (Defect.marked u).Nonempty ∧ (Defect.marked u)ᶜ.Nonempty
  · rw [dite_eq_left hD, map_sum]
    refine (Finset.sum_congr rfl fun y _ => dite_eq_left hD).trans (Eq.symm ?_)
    exact Eq.trans (Finset.sum_congr rfl fun p _ => (Finsupp.lsum_single _ _ _ _).trans (sum_term (ambientTest _ _ φ ψ)
      hq hq' P (Defect.marked u) hD.1 hD.2 χ ((jointTraces f f').word ∘ u) ((jointTraces f f').parity ∘ u)
        ((jointTraces f f').coeff ∘ u) p).symm) Finset.sum_comm
  · rw [dite_eq_right hD, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hD

/-! ## The whole sum over the graphs -/

/-- **The sum over all graphs of a theory with a defect** and fewer than `N` vertices, for families of products of
closed words, as a function of the number `b` of traces: the graphs in the bulk, the graphs of the theory on the
defect and the graphs with vertices of both kinds. The functions `w` and `v` are the values of the graphs, for example
the regulated integrals. A graph with `m` edges in the dimension `d` has the sign `s d m`, and a graph with vertices
of both kinds the sign `χ`. -/
def TraceFamily.defectSum (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
    (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    ℕ →₀ Response σ (Coeff C R) :=
  evaluateSum (IntegralSum.value w) (f.expansion (Names.self G) φ (s' (h+r+(t+s))) N) +
    evaluateSum (IntegralSum.value w) (f'.expansion (G := theory G.odd A r) (Names.defect G A)
      (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (s' (h+t)) N) +
    evaluateSum (Series.eval v) (f.mixedExpansion G A f' (ambientTest _ _ φ ψ) χ N)

/-- There is no graph without traces, because a letter remains. -/
theorem TraceFamily.defectSum_zero (f : TraceFamily q (h+r) (Coeff C R))
    (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ)
    (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) : f.defectSum φ ψ f' w v s' χ N 0 = 0 := by
  have h1 : f.mixedExpansion G A f' (ambientTest _ _ φ ψ) χ N 0 = 0 := by
    unfold TraceFamily.mixedExpansion
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
    split_ifs with hD
    · rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hk : 0 < (unused p).card
      · exact Finsupp.single_eq_of_ne (cycleCount_pos hk _).ne
      · rw [show defectSurfaceTerm G A (ambientTest _ _ φ ψ) (Defect.marked e) hD.1 hD.2 χ
          ((jointTraces f f').word ∘ e) ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p = 0 from
            dite_eq_right fun h => hk h.2, Finsupp.single_zero]
        rfl
    · rfl
  rw [TraceFamily.defectSum, Finsupp.add_apply, Finsupp.add_apply, evaluateSum_zero _ h1,
    evaluateSum_zero _ (f.expansion_zero _ _ _ _), evaluateSum_zero _ (f'.expansion_zero _ _ _ _), add_zero, add_zero]

omit [LinearOrder σ] [Fintype σ] in
theorem eval_boundarySum (P : Parameters R) (N : C → ℕ) (v : Diagram h t r s → ℂ)
  (y : ℕ →₀ Mixed h t r s σ (Coeff C R)) :
    Series.eval v (boundarySum P N y) = boundaryTotal P N (evaluateSum (Series.eval v) y) := by
  refine LinearMap.congr_fun (f := (Series.eval v).comp (boundarySum P N))
    (g := (boundaryTotal P N).comp (evaluateSum (Series.eval v))) (Finsupp.lhom_ext fun b s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateSum_single, boundarySum, boundaryTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, eval_mapSum]

/-- **M3 with a defect: the values of the sums over the graphs.** For every finite set of indices, every even `ħ` and
all functions of the graphs the sum for the words in the entries of the matrices is the sum over the number `b` of
traces of `ħ^(b-1)` times the values of the coefficients. -/
theorem TraceFamily.defectSum_value (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R)
    (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    boundaryTotal P (sizes τ) (f.defectSum φ ψ f' w v s' χ N) =
      Finite.pureSum φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) w s' N +
        Series.eval v (Finite.mixedSum φ ψ P.hbar (f.expand (Names.self G) P)
          (f'.expand (Names.defect G A) P) χ N) := by
  rw [TraceFamily.defectSum, map_add, map_add, ← value_boundarySum, ← value_boundarySum, ← eval_boundarySum,
    ← TraceFamily.mixedExpansion_eq φ ψ hq hq' P χ N, ← f.expansion_eq (Names.self G) φ (Names.self_respects G τ) hq P,
    ← f'.expansion_eq (G := theory G.odd A r) (Names.defect G A) _ (Names.defect_respects G A) (opposite_theory hq') P]
  rfl

end Family

end HTProof.Uniform
end
