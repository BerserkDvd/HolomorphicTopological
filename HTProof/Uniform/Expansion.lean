module

public import HTProof.Fields.WickAction
public import HTProof.Uniform.Blocks
public import HTProof.Uniform.Bracket

/-!
# The sums over connected graphs for products of words

Layer F, for statement M3 of `SPEC.md`, section 8. The regulated effective action, its limit and the two sides of the
master equation are values of formal sums of Feynman integrals (`PairingData.weightedExpansion`). Here is the formal sum
for a family of products of closed words, on a test field `φ` for the entries of the matrices (`TraceFamily.expansion`).

It is a finitely supported function of the number `b` of the new words. The term of a connected matching with `b` new
words has the integral, the pairings and the signs of the theory of the fields `φ_i` without indices (`surfaceTerm`).
The remaining letters are replaced by `φ` in the traces of the new words (`traceSum`). The coefficient contains the
weight of the surface. So the coefficients are polynomials in `ħ²` and the `ν_a`.

By `expansion_eq` the formal sum for the words in the entries of the matrices is the sum over `b` of `ħ^(b-1)` times the
values of these coefficients (`boundarySum`). This is an equality of formal sums. So it holds for the regulated
integrals, for their limits and for the anomalies.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Linear functions of the coefficients -/

section Linear

variable {D σ R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

/-- A linear map of the coefficients of a formal sum of integrals. -/
def mapSum (u : R →ₗ[ℂ] S) : (D →₀ Response σ R) →ₗ[ℂ] (D →₀ Response σ S) :=
  Finsupp.mapRange.linearMap (u.lTensor _)

theorem mapSum_single (u : R →ₗ[ℂ] S) (d : D) (x : Response σ R) :
    mapSum u (Finsupp.single d x) = Finsupp.single d (u.lTensor _ x) :=
  Finsupp.mapRange_single (hf := map_zero (u.lTensor (Grassmann σ)))

theorem mapSum_ext {u u' : (D →₀ Response σ R) →ₗ[ℂ] (D →₀ Response σ S)}
    (h : ∀ d x, u (Finsupp.single d x) = u' (Finsupp.single d x)) : u = u' :=
  Finsupp.lhom_ext h

theorem mapSum_add (u u' : R →ₗ[ℂ] S) (s : D →₀ Response σ R) : mapSum (u + u') s = mapSum u s + mapSum u' s :=
  LinearMap.congr_fun (f := mapSum (u + u')) (g := mapSum u + mapSum u') (mapSum_ext fun d x => by
    rw [LinearMap.add_apply, mapSum_single, mapSum_single, mapSum_single, LinearMap.lTensor_add, LinearMap.add_apply,
      Finsupp.single_add]) s

theorem mapSum_smul (z : ℂ) (u : R →ₗ[ℂ] S) (s : D →₀ Response σ R) : mapSum (z • u) s = z • mapSum u s :=
  LinearMap.congr_fun (f := mapSum (z • u)) (g := z • mapSum u) (mapSum_ext fun d x => by
    rw [LinearMap.smul_apply, mapSum_single, mapSum_single, LinearMap.lTensor_smul, LinearMap.smul_apply,
      Finsupp.smul_single]) s

/-- A formal sum with complex coefficients, multiplied by an element of `R`. -/
def coefficientMap (s : D →₀ Response σ ℂ) : R →ₗ[ℂ] (D →₀ Response σ R) where
  toFun r := mapSum (LinearMap.toSpanSingleton ℂ R r) s
  map_add' r r' := by rw [LinearMap.toSpanSingleton_add, mapSum_add]
  map_smul' z r := by rw [LinearMap.toSpanSingleton_smul, mapSum_smul, RingHom.id_apply]

theorem mapSum_mapSum {Q : Type} [Ring Q] [Algebra ℂ Q] (u : R →ₗ[ℂ] S) (v : Q →ₗ[ℂ] R) (s : D →₀ Response σ Q) :
    mapSum u (mapSum v s) = mapSum (u.comp v) s :=
  LinearMap.congr_fun (f := (mapSum u).comp (mapSum v)) (g := mapSum (u.comp v)) (mapSum_ext fun d x => by
    rw [LinearMap.comp_apply, mapSum_single, mapSum_single, mapSum_single, LinearMap.lTensor_comp,
      LinearMap.comp_apply]) s

theorem mapSum_coefficientMap (u : R →ₗ[ℂ] S) (s : D →₀ Response σ ℂ) (r : R) :
    mapSum u (coefficientMap s r) = coefficientMap s (u r) := by
  change mapSum u (mapSum _ s) = mapSum _ s
  rw [mapSum_mapSum, show u.comp (LinearMap.toSpanSingleton ℂ R r) = LinearMap.toSpanSingleton ℂ S (u r) from
    LinearMap.ext_ring (by simp)]

end Linear

section Graphs

variable {ν σ J R S : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {o : ν → Bool} {H T k n m : ℕ} (φ : TestField o H T σ J)

omit [LinearOrder σ] [Fintype σ] in
theorem value_mapSum (f : TestIntegral H T → ℂ) (u : R →ₗ[ℂ] S) (s : Expansion H T σ R) :
    IntegralSum.value f (mapSum u s) = u.lTensor _ (IntegralSum.value f s) := by
  refine LinearMap.congr_fun (f := (IntegralSum.value f).comp (mapSum u))
    (g := (u.lTensor _).comp (IntegralSum.value f)) (Finsupp.lhom_ext fun d x => ?_) s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapSum_single, IntegralSum.value_single, IntegralSum.value_single,
    map_smul]

/-- The formal sum of a graph is linear in the coefficient. -/
theorem edgePolynomial_coefficient (a : Fin k → ν) (ρ : Fin k → Fin (n + 1)) (Γ : Graph (n + 1) m) (hk : 0 < k)
    (hg : Γ.Connected) (U : EdgeJets m (Fin k) H) (r : R) :
    φ.edgePolynomial a ρ Γ r hk hg U = coefficientMap (φ.edgePolynomial a ρ Γ (1 : ℂ) hk hg U) r := by
  change _ = mapSum _ _
  induction U using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | monomial d c =>
    rw [TestField.edgePolynomial_monomial, TestField.edgePolynomial_monomial, map_smul]
    refine congrArg (c • ·) ?_
    cases m with
    | zero => exact (map_zero _).symm
    | succ m =>
      simp only [TestField.edgeWord, map_sum, mapSum_single, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
        one_smul]

/-- The formal sum of a vertex is linear in the coefficient. -/
theorem vertexTerm_coefficient (x : JetWord ν H) (r : R) :
    φ.vertexTerm r x = coefficientMap (φ.vertexTerm (1 : ℂ) x) r := by
  change _ = mapSum _ _
  simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul, mapSum_single, LinearMap.lTensor_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]

end Graphs

/-! ## The terms of the graphs -/

section Terms

variable {ι ν A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T n : ℕ} {R : Type} [Ring R]
  [Algebra ℂ R] (G : PairingData ι H T) {τ : I → A} [Fintype I] {o : ν → Bool} (e : Names q τ G.odd o)
  (φ : TestField o H T σ J)

/-- **The term of a matching** of the letters of products of closed words `x v` with the coefficients `c v`, whose
parities are `t v`. The pairings and the signs of Wick's theorem are those of the fields `φ_i`. The remaining letters
are evaluated on the test field `φ` for the entries of the matrices, in the traces of the new words. -/
def surfaceTerm (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : Expansion H T σ (Coeff A R) :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p •
      traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
        φ.edgePolynomial (e.name ∘ y) (freeOwner p) (graph p)
          (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ) hp.2 hp.1
            (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  else 0

variable {G}

/-- The integral of a product of closed words with a coefficient, without edges. -/
def vertexSum (X : TraceWord q H) (c : Coeff A R) : Expansion H T σ (Coeff A R) :=
  traceSum X.label X.next fun y => φ.vertexTerm c ⟨X.len, X.pos, e.name ∘ y, X.jet⟩

/-- **The formal sum** over the connected graphs with fewer than `N` vertices for a family of products of closed
words. It is a finitely supported function of the number of the new words. A graph with `m` edges has the factor
`s m`, and `n` vertices the factor `1/n!`. -/
def TraceFamily.expansion (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) : ℕ →₀ Expansion H T σ (Coeff A R) :=
  s 0 • ∑ i, Finsupp.single (f.word i).words (vertexSum e φ (f.word i) (f.coeff i)) +
    ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ u : Fin (k + 2) → f.Index,
      ∑ p, Finsupp.single (cycleCount (newWords p (nextAll (f.word ∘ u))))
        (s p.val.card • surfaceTerm G e φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p)

/-- There is no graph without new words, because a letter remains. -/
theorem TraceFamily.expansion_zero (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    f.expansion e φ s N 0 = 0 := by
  have h1 : ∑ i, (Finsupp.single (f.word i).words (vertexSum e φ (f.word i) (f.coeff i))) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (cycleCount_pos (f.word i).pos (f.word i).next).ne
  unfold TraceFamily.expansion
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, h1, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hk : 0 < (unused p).card
  · exact Finsupp.single_eq_of_ne (cycleCount_pos hk _).ne
  · rw [show surfaceTerm G e φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p = 0 from dite_eq_right fun h => hk h.2,
      smul_zero, Finsupp.single_zero]
    rfl

/-! ## Values -/

/-- **The sum over the numbers `b` of words** of `ħ^(b-1)` times the values. -/
def boundarySum {D : Type} (P : Parameters R) (N : A → ℕ) :
    (ℕ →₀ D →₀ Response σ (Coeff A R)) →ₗ[ℂ] (D →₀ Response σ R) :=
  Finsupp.lsum ℂ fun b => mapSum (boundaryValue P N b)

/-- The values of the formal sums for all numbers of words. -/
def evaluateSum {D S : Type} [Ring S] [Algebra ℂ S] (v : (D →₀ Response σ S) →ₗ[ℂ] Response σ S) :
    (ℕ →₀ D →₀ Response σ S) →ₗ[ℂ] (ℕ →₀ Response σ S) := Finsupp.mapRange.linearMap v

omit [LinearOrder σ] [Fintype σ] in
theorem evaluateSum_single {D S : Type} [Ring S] [Algebra ℂ S] (v : (D →₀ Response σ S) →ₗ[ℂ] Response σ S) (b : ℕ)
    (s : D →₀ Response σ S) : evaluateSum v (Finsupp.single b s) = Finsupp.single b (v s) :=
  Finsupp.mapRange_single (hf := map_zero v)

omit [LinearOrder σ] [Fintype σ] in
theorem evaluateSum_zero {D S : Type} [Ring S] [Algebra ℂ S] (v : (D →₀ Response σ S) →ₗ[ℂ] Response σ S)
    {y : ℕ →₀ D →₀ Response σ S} (hy : y 0 = 0) : evaluateSum v y 0 = 0 := by
  change v (y 0) = 0
  rw [hy, map_zero]

omit [LinearOrder σ] [Fintype σ] in
/-- The value of the sum over the numbers of words is the sum of the values. -/
theorem value_boundarySum (P : Parameters R) (N : A → ℕ) (f : TestIntegral H T → ℂ)
    (y : ℕ →₀ Expansion H T σ (Coeff A R)) :
    IntegralSum.value f (boundarySum P N y) = boundaryTotal P N (evaluateSum (IntegralSum.value f) y) := by
  refine LinearMap.congr_fun (f := (IntegralSum.value f).comp (boundarySum P N))
    (g := (boundaryTotal P N).comp (evaluateSum (IntegralSum.value f))) (Finsupp.lhom_ext fun b s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateSum_single, boundarySum, boundaryTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, value_mapSum]

variable {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (φ : TestField F.odd H T σ J)

/-- **The sum over all indices of the terms of a matching** for the words in the entries of the matrices, with arbitrary
coefficients `b v`. The integral, the pairings and the signs are those of the theory of the fields `φ_i`, the remaining
letters are entries of matrices along the new words, and every closed index line gives the number of the indices of its
type. -/
theorem sum_connectedTerm_of (he : e.Respects) (hq : Opposite q G) (ħ : R) (x : Fin (n + 1) → TraceWord q H)
    (t : Fin (n + 1) → ℕ) (b : Fin (n + 1) → R) (p : Matching (owner (lists x)))
    (hp : (graph p).Connected ∧ 0 < (unused p).card) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label), F.connectedTerm φ ħ (fun v => (x v).entry e (r v)) t b p =
      wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          φ.edgePolynomial (e.name ∘ y) (freeOwner p) (graph p)
            ((∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) q (labels (lists x)) c)) •
              (ħ ^ loops (n + 1) p.val.card * collect (degree G.odd ∘ lists x) t b Finset.univ)) hp.2 hp.1
              (differences _ _ _ (arrange p (tensorJets (jets (lists x))))) := by
  let a := labels (lists x)
  let hσ := closed_nextAll x
  let U := differences _ _ _ (arrange p (tensorJets (jets (lists x))))
  let f := degree G.odd ∘ lists x
  let z := signs (oddPlaces G.odd a) (grouped (owner (lists x))) (grouped (rankOf p))
  -- the formal sum for given remaining letters, as a function of the coefficient
  let S (y : Fin (unused p).card → Entry q τ) : Expansion H T σ ℂ :=
    φ.edgePolynomial (e.name ∘ y) (freeOwner p) (graph p) (1 : ℂ) hp.2 hp.1 U
  let Φ (y : Fin (unused p).card → Entry q τ) : R →ₗ[ℂ] Expansion H T σ R := z • coefficientMap (S y)
  let term (b : Fin (JetWord.size (lists x)) → ν) (s : R) : Expansion H T σ R :=
    wickFactor (oddPlaces F.odd b) (F.fields.coeff b) p • φ.edgePolynomial (b ∘ freeLabel p) (freeOwner p) (graph p)
      (ħ ^ loops (n + 1) p.val.card * s) hp.2 hp.1 U
  have h1 (r : ∀ v, Typed τ (q.src ∘ (x v).label)) :
      F.connectedTerm φ ħ (fun v => (x v).entry e (r v)) t b p =
        (∏ d ∈ p.val, F.pair (e.name (entries hσ (joinIndices x r) (ofLex d).1))
          (e.name (entries hσ (joinIndices x r) (ofLex d).2))) •
            Φ (entries hσ (joinIndices x r) ∘ freeLabel p) (ħ ^ loops (n + 1) p.val.card *
              collect f t b Finset.univ) := by
    refine Eq.trans (b := term (e.name ∘ entries hσ (joinIndices x r)) (collect f t b Finset.univ)) ?_ ?_
    · refine Eq.trans (dite_eq_left hp) ?_
      exact congrArg₂ term (labels_entry x e r)
        (congrArg (fun f => collect f t b Finset.univ) (funext fun v => (x v).degree_entry e (r v)))
    · dsimp only [term, Φ]
      rw [edgePolynomial_coefficient, oddPlaces_entries e hσ, wickFactor, LinearMap.smul_apply, smul_smul, mul_comm]
      have h2 : ∏ d ∈ p.val, F.fields.coeff (e.name ∘ entries hσ (joinIndices x r)) d =
          ∏ d ∈ p.val, F.pair (e.name (entries hσ (joinIndices x r) (ofLex d).1))
            (e.name (entries hσ (joinIndices x r) (ofLex d).2)) :=
        Finset.prod_congr rfl fun d hd => ite_eq_right (p.prop.ordered d hd).ne
      rw [h2]
      rfl
  rw [Finset.sum_congr rfl fun r _ => h1 r, sum_matching_of x p (fun _ => G.pair)
    (fun _ y z => F.pair (e.name y) (e.name z)) (fun _ => he) (fun _ => hq) Φ, wickFactor, mul_comm, mul_smul]
  have h2 : ∏ d ∈ p.val, G.fields.coeff a d = ∏ d ∈ p.val, G.pair (a (ofLex d).1) (a (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => ite_eq_right (p.prop.ordered d hd).ne
  rw [h2]
  refine congrArg (_ • ·) ?_
  rw [← traceSum_smul]
  refine congrArg (traceSum _ _) (funext fun y => ?_)
  exact congrArg (z • ·) (edgePolynomial_coefficient φ _ _ _ _ _ _ _).symm

omit [Fintype I] in
/-- A linear map of the coefficients of the term of a matching. -/
theorem mapSum_surfaceTerm [Fintype I] {S : Type} [Ring S] [Algebra ℂ S] {o : ν → Bool} (e : Names q τ G.odd o)
    (φ : TestField o H T σ J) (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (p : Matching (owner (lists x))) (hp : (graph p).Connected ∧ 0 < (unused p).card) (u : Coeff A R →ₗ[ℂ] S) :
    mapSum u (surfaceTerm G e φ x t c p) =
      wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          φ.edgePolynomial (e.name ∘ y) (freeOwner p) (graph p)
            (u (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ)) hp.2 hp.1
              (differences _ _ _ (arrange p (tensorJets (jets (lists x))))) := by
  rw [surfaceTerm, dite_eq_left hp, map_smul]
  refine congrArg (_ • ·) ((traceSum_map _ _ (mapSum u).toAddMonoidHom _).trans ?_)
  refine congrArg (traceSum _ _) (funext fun y => ?_)
  change mapSum u (φ.edgePolynomial _ _ _ _ _ _ _) = _
  rw [edgePolynomial_coefficient, mapSum_coefficientMap, ← edgePolynomial_coefficient]

/-- **M3 for one graph.** The sum over all indices of the terms of a matching for the words in the entries of the
matrices is the term for the words without indices, with the value of the coefficient. -/
theorem sum_connectedTerm (he : e.Respects) (hq : Opposite q G) (P : Parameters R) (x : Fin (n + 1) → TraceWord q H)
    (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label), F.connectedTerm φ P.hbar (fun v => (x v).entry e (r v)) t
      (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) p =
        mapSum (boundaryValue P (sizes τ) (cycleCount (newWords p (nextAll x)))) (surfaceTerm G e φ x t c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [surfaceTerm, dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun r _ => dite_eq_right hp
  rw [sum_connectedTerm_of e φ he hq P.hbar x t _ p hp, mapSum_surfaceTerm e φ x t c p hp,
    weight_matching x p hp.1 hp.2 P _ t c]
  rfl

/-- The sum over all indices for a product of words without edges. -/
theorem sum_vertexTerm (P : Parameters R) (X : TraceWord q H) (c : Coeff A R) :
    ∑ r : Typed τ (q.src ∘ X.label), φ.vertexTerm (P.hbar ^ (X.words - 1) * Coeff.value P (sizes τ) c) (X.entry e r) =
      mapSum (boundaryValue P (sizes τ) X.words) (vertexSum e φ X c) := by
  refine Eq.trans ?_ (traceSum_map _ _ (mapSum (boundaryValue P (sizes τ) _)).toAddMonoidHom _).symm
  rw [traceSum_closed X.closed]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = mapSum _ (φ.vertexTerm c _)
  rw [vertexTerm_coefficient, vertexTerm_coefficient φ _ c, mapSum_coefficientMap]
  rfl

/-- **M3: the sum over all graphs.** For every finite set of indices and every even `ħ` the formal sum for the words
in the entries of the matrices is the sum over `b` of `ħ^(b-1)` times the values of the coefficients for the words
without indices. -/
theorem TraceFamily.expansion_eq (f : TraceFamily q H (Coeff A R)) (he : e.Respects) (hq : Opposite q G)
    (P : Parameters R) (s : ℕ → ℂ) (N : ℕ) :
    F.weightedExpansion φ P.hbar (f.expand e P).word (f.expand e P).parity (f.expand e P).coeff s N =
      boundarySum P (sizes τ) (f.expansion e φ s N) := by
  rw [TraceFamily.expansion, PairingData.weightedExpansion, map_add, map_smul, map_sum, map_sum]
  refine congrArg₂ (· + ·) (congrArg (s 0 • ·) ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · refine (Fintype.sum_sigma fun x : Σ i, Typed τ (q.src ∘ (f.word i).label) => φ.vertexTerm
      (P.hbar ^ ((f.word x.1).words - 1) * Coeff.value P (sizes τ) (f.coeff x.1)) ((f.word x.1).entry e x.2)).trans ?_
    refine Finset.sum_congr rfl fun i _ => (sum_vertexTerm e φ P (f.word i) (f.coeff i)).trans ?_
    rw [boundarySum, Finsupp.lsum_single]
  · rw [map_smul, map_sum]
    refine congrArg (_ • ·) ?_
    refine (sum_tuples (S := fun i => Typed τ (q.src ∘ (f.word i).label)) fun u => ∑ p, s p.val.card •
      F.connectedTerm φ P.hbar ((f.expand e P).word ∘ u) ((f.expand e P).parity ∘ u) ((f.expand e P).coeff ∘ u)
        p).trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.trans (b := ∑ r : ∀ v, Typed τ (q.src ∘ (f.word (u v)).label), ∑ p : Matching
      (owner (lists (f.word ∘ u))),
      s p.val.card • F.connectedTerm φ P.hbar (fun v => (f.word (u v)).entry e (r v)) (f.parity ∘ u)
        (fun v => P.hbar ^ ((f.word (u v)).words - 1) * Coeff.value P (sizes τ) (f.coeff (u v))) p) rfl ?_
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum, boundarySum, Finsupp.lsum_single, map_smul]
    exact congrArg (_ • ·) (sum_connectedTerm e φ he hq P (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p)

end Terms

end HTProof.Uniform
end
