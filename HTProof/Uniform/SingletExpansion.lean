module

public import HTProof.Uniform.Action
public import HTProof.Uniform.SingletValues
public import HTProof.Universal.PositionReindex

/-!
# The sums over connected graphs with fields without indices

Layer F, for statements M3 and M8 of `SPEC.md`, section 8. For a family of products of words, in which singlets can
occur, `TraceFamily.singletExpansion` is the formal sum over the connected graphs, as a finitely supported function of
the number `m` of the new words and the number `n` of the singlets among them. Its terms are those of
`TraceFamily.expansion`, which are only sorted by `m`.

* `singletExpansion_eq`: for a finite set of indices with one index of the type `o` and for an even `κ` the sum over the
  graphs for the words in the entries of the matrices, with the loop parameter `κ²`, is the sum over `m` and `n` of the
  values of the coefficients for the exponent `2m - n` (`singletSum`).
* `expansion_scale`: if the components of the test field for the singlets are multiplied by a number `t`, the part with
  `n` singlets gets the factor `t^n`. So the parts with different `n` can be separated (`eq_zero_of_scale`), and
  statements about the functions of `m` give statements about the functions of `m` and `n`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Multiples of the components of a test field -/

section Scale

variable {ν σ J R : Type} [LinearOrder σ] [Ring R] [Algebra ℂ R] {odd : ν → Bool} {H T k n m : ℕ}

/-- **The test field with multiples of the components.** The component of the letter `x` is multiplied by the number
`z x`. -/
def _root_.HTProof.Pairing.TestField.scale (φ : TestField odd H T σ J) (z : ν → ℂ) : TestField odd H T σ J where
  fn x j := fun y => z x * φ.fn x j y
  smooth x j := contDiff_const.mul (φ.smooth x j)
  compact x j := (φ.compact x j).mul_left
  forms := φ.forms
  params := φ.params
  parity x j h := φ.parity x j fun h0 => h (funext fun y => by rw [h0]; exact mul_zero _)

theorem remainderForm_scale (φ : TestField odd H T σ J) (z : ν → ℂ) (a : Fin k → ν) (hk : 0 < k) (j : Fin k → J)
    (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    (φ.scale z).remainderForm a j ρ l = (∏ i, z (a i)) • φ.remainderForm a j ρ l := by
  have h : separatedForm (fun i => (φ.scale z).fn (a i) (j i)) (φ.differentials a j) =
      (∏ i, z (a i)) • separatedForm (fun i => φ.fn (a i) (j i)) (φ.differentials a j) := funext fun x => by
    change (∏ i, z (a i) * φ.fn (a i) (j i) (x i)) • φ.differentials a j =
      (∏ i, z (a i)) • (∏ i, φ.fn (a i) (j i) (x i)) • φ.differentials a j
    rw [Finset.prod_mul_distrib, mul_smul]
  exact (congrArg (partialJet ρ l) h).trans (partialJet_scale (ρ := ρ) (φ.separated_regular a hk j) (∏ i, z (a i)) l)

variable [Fintype σ] [Fintype J] {f : TestIntegral H T → ℂ} (hf : TestIntegral.IsLinear f)
include hf

theorem value_edgePolynomial_scale (φ : TestField odd H T σ J) (z : ν → ℂ) (a : Fin k → ν) (ρ : Fin k → Fin (n + 1))
    (Γ : Graph (n + 1) m) (r : R) (hk : 0 < k) (hg : Γ.Connected) (U : EdgeJets m (Fin k) H) :
    IntegralSum.value f ((φ.scale z).edgePolynomial a ρ Γ r hk hg U) =
      (∏ i, z (a i)) • IntegralSum.value f (φ.edgePolynomial a ρ Γ r hk hg U) := by
  induction U using MvPolynomial.induction_on' with
  | add U V hU hV => rw [map_add, map_add, hU, hV, map_add, map_add, smul_add]
  | monomial d w =>
    rw [TestField.edgePolynomial_monomial, TestField.edgePolynomial_monomial, map_smul, map_smul, smul_comm]
    refine congrArg (w • ·) ?_
    cases m with
    | zero => exact (map_zero _).trans (((congrArg _ (map_zero _)).trans (smul_zero _)).symm)
    | succ m =>
      refine (map_sum _ _ _).trans (Eq.trans ?_ (congrArg ((∏ i, z (a i)) • ·) (map_sum _ _ _).symm))
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [IntegralSum.value_single, IntegralSum.value_single, smul_smul]
      refine congrArg (· • _) ?_
      have h1 {b b' : TestForm (n + 1) H T} (hb : IsTestData b) (hb' : IsTestData b') (c : ℂ) (h0 : b = c • b') {l : ℕ}
          (q : Fin l → Fin (m + 1) × Fin H) : f (.edges Γ hg b hb q) = c * f (.edges Γ hg b' hb' q) := by
        subst h0
        simpa using hf.edges Γ hg q ({()} : Finset Unit) (fun _ => c) (fun _ => b') (fun _ => hb') (by simpa using hb)
      exact h1 _ _ _ (remainderForm_scale φ z a hk j ρ _) _

theorem value_vertexTerm_scale (φ : TestField odd H T σ J) (z : ν → ℂ) (x : JetWord ν H) (r : R) :
    IntegralSum.value f ((φ.scale z).vertexTerm r x) =
      (∏ i, z (x.label i)) • IntegralSum.value f (φ.vertexTerm r x) := by
  refine (map_sum _ _ _).trans (Eq.trans ?_ (congrArg ((∏ i, z (x.label i)) • ·) (map_sum _ _ _).symm))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (map_sum _ _ _).trans (Eq.trans ?_ (congrArg ((∏ i, z (x.label i)) • ·) (map_sum _ _ _).symm))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IntegralSum.value_single, IntegralSum.value_single, smul_smul]
  refine congrArg (· • _) ?_
  have h1 {b b' : TestForm 1 H T} (hb : IsTestData b) (hb' : IsTestData b') (c : ℂ) (h0 : b = c • b') :
      f (.vertex b hb) = c * f (.vertex b' hb') := by
    subst h0
    simpa using hf.vertex ({()} : Finset Unit) (fun _ => c) (fun _ => b') (fun _ => hb') (by simpa using hb)
  exact h1 _ _ _ (remainderForm_scale φ z x.label x.pos j _ _)

end Scale

/-! ## The sums over the graphs -/

section Expansion

variable {ι ν A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T n : ℕ} {R : Type} [Ring R]
  [Algebra ℂ R] {G : PairingData ι H T} {τ : I → A} [Fintype I] (o : A)

/-- **The formal sum over the connected graphs**, as a function of the number of the new words and of the number of the
singlets among them. The factors are those of `TraceFamily.expansion`. -/
def TraceFamily.singletExpansion {odd : ν → Bool} (e : Names q τ G.odd odd) (φ : TestField odd H T σ J)
    (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) : ℕ × ℕ →₀ Expansion H T σ (Coeff A R) :=
  s 0 • ∑ i, Finsupp.single ((f.word i).words, singlets o (q.src ∘ (f.word i).label))
    (vertexSum e φ (f.word i) (f.coeff i)) +
    ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ u : Fin (k + 2) → f.Index,
      ∑ p : Matching (owner (lists (f.word ∘ u))), Finsupp.single (cycleCount (newWords p (nextAll (f.word ∘ u))),
        singlets o (q.src ∘ labels (lists (f.word ∘ u)) ∘ freeLabel p))
          (s p.val.card • surfaceTerm G e φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p)

variable {D : Type}

/-- The values of the formal sums for all numbers of words and singlets. -/
def evaluateParts {S : Type} [Ring S] [Algebra ℂ S] (v : (D →₀ Response σ S) →ₗ[ℂ] Response σ S) :
    (ℕ × ℕ →₀ D →₀ Response σ S) →ₗ[ℂ] (ℕ × ℕ →₀ Response σ S) := Finsupp.mapRange.linearMap v

omit [LinearOrder σ] [Fintype σ] in
theorem evaluateParts_single {S : Type} [Ring S] [Algebra ℂ S] (v : (D →₀ Response σ S) →ₗ[ℂ] Response σ S)
    (x : ℕ × ℕ) (s : D →₀ Response σ S) : evaluateParts v (Finsupp.single x s) = Finsupp.single x (v s) :=
  Finsupp.mapRange_single (hf := map_zero v)

/-! ### Scaling -/

section Scaling

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The sum over the numbers `n` of singlets, with the factor `t^n`, as a function of the number of words. -/
def scaleSinglets (t : ℂ) : (ℕ × ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V) := Finsupp.lsum ℂ fun x => t ^ x.2 • Finsupp.lsingle x.1

theorem scaleSinglets_single (t : ℂ) (x : ℕ × ℕ) (y : V) :
    scaleSinglets t (Finsupp.single x y) = t ^ x.2 • Finsupp.single x.1 y := by
  rw [scaleSinglets, Finsupp.lsum_single]
  rfl

/-- **The separation of the numbers of singlets.** -/
theorem eq_zero_of_scale (y : ℕ × ℕ →₀ V) (h : ∀ t : ℂ, scaleSinglets t y = 0) : y = 0 := by
  let B := y.support.sup Prod.snd + 1
  have hB {x : ℕ × ℕ} (hx : x ∈ y.support) : x.2 < B := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hx)
  have h1 (t : ℂ) (m : ℕ) : ∑ n ∈ Finset.range B, t ^ n • y (m, n) = 0 := by
    have h2 : (y.sum fun x v => (t ^ x.2 • Finsupp.lsingle (R := ℂ) x.1 : V →ₗ[ℂ] ℕ →₀ V) v) m = 0 :=
      DFunLike.congr_fun (h t) m
    rw [Finsupp.sum, Finsupp.finsetSum_apply] at h2
    refine Eq.trans ?_ h2
    have h3 (x : ℕ × ℕ) : ((t ^ x.2 • Finsupp.lsingle (R := ℂ) x.1) (y x) : ℕ →₀ V) m =
        if x.1 = m then t ^ x.2 • y x else 0 := by
      rw [LinearMap.smul_apply, Finsupp.smul_apply, Finsupp.lsingle_apply, Finsupp.single_apply]
      split_ifs
      · rfl
      · exact smul_zero _
    rw [Finset.sum_congr rfl fun x _ => h3 x, ← Finset.sum_filter]
    refine Eq.symm (Finset.sum_bij_ne_zero (fun x _ _ => x.2) (fun x hx _ => ?_) (fun x hx _ x' hx' _ h => ?_)
      (fun n _ hn => ?_) fun x hx _ => ?_)
    · exact Finset.mem_range.mpr (hB (Finset.mem_filter.mp hx).1)
    · exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm) h
    · refine ⟨(m, n), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 => hn ?_, rfl⟩, hn, rfl⟩
      rw [h0, smul_zero]
    · rw [← (Finset.mem_filter.mp hx).2]
  refine Finsupp.ext fun x => ?_
  obtain ⟨m, n⟩ := x
  by_cases hx : (m, n) ∈ y.support
  · exact eq_zero_of_powers (fun n => y (m, n)) (fun t _ _ => h1 t m) (hB hx)
  · exact Finsupp.notMem_support_iff.mp hx

end Scaling

section Test

variable {o} {odd : ν → Bool} {e : Names q τ G.odd odd} {φ : TestField odd H T σ J} {t : ℂ} {z : ν → ℂ}
  (hz : ∀ y : Entry q τ, z (e.name y) = if q.src y.1.1 = o then t else 1) {v : TestIntegral H T → ℂ}
  (hv : TestIntegral.IsLinear v)
include hz

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
theorem prod_scale {k : ℕ} {i : Fin k → ι} (y : Fin k → Entry q τ) (hy : ∀ s, (y s).1.1 = i s) :
    ∏ s, z ((e.name ∘ y) s) = t ^ singlets o (q.src ∘ i) := by
  simp only [Function.comp_apply, hz, hy]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

include hv

theorem surfaceTerm_scale (x : Fin (n + 1) → TraceWord q H) (t' : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : IntegralSum.value v (surfaceTerm G e (φ.scale z) x t' c p) =
      t ^ singlets o (q.src ∘ labels (lists x) ∘ freeLabel p) • IntegralSum.value v (surfaceTerm G e φ x t' c p) := by
  unfold surfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).symm))
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (traceSum_smul _ _ _ _)
  refine (value_edgePolynomial_scale hv φ z _ _ _ _ _ _ _).trans (congrArg (· • _) ?_)
  exact prod_scale hz _ fun _ => rfl

theorem vertexSum_scale (X : TraceWord q H) (c : Coeff A R) : IntegralSum.value v (vertexSum e (φ.scale z) X c) =
    t ^ singlets o (q.src ∘ X.label) • IntegralSum.value v (vertexSum e φ X c) := by
  refine (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).symm))
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (traceSum_smul _ _ _ _)
  refine (value_vertexTerm_scale hv φ z _ _).trans (congrArg (· • _) ?_)
  exact prod_scale hz _ fun _ => rfl

/-- **The factor `t^n` for `n` singlets.** If the components of the test field for the singlets are multiplied by `t`,
the sum over the graphs is the sum over `n` of `t^n` times its part with `n` singlets. -/
theorem TraceFamily.expansion_scale (g : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateSum (IntegralSum.value v) (g.expansion e (φ.scale z) s N) =
      scaleSinglets t (evaluateParts (IntegralSum.value v) (g.singletExpansion o e φ s N)) := by
  unfold TraceFamily.expansion TraceFamily.singletExpansion
  simp only [map_add, map_smul, map_sum, evaluateSum_single, evaluateParts_single, scaleSinglets_single,
    surfaceTerm_scale hz hv, vertexSum_scale hz hv]
  have h (b n : ℕ) (w : ℂ) (x : Response σ (Coeff A R)) : Finsupp.single b (w • t ^ n • x) =
      t ^ n • Finsupp.single b (w • x) := by rw [smul_comm, Finsupp.smul_single]
  simp only [h, ← Finsupp.smul_single]

end Test

/-! ### Values -/

variable (κ : Subalgebra.center ℂ R) (N : A → ℕ)

/-- The sum over the numbers `m` of words and `n` of singlets of the values of the coefficients for the exponent
`2m - n`, for formal sums of integrals. -/
def singletSum : (ℕ × ℕ →₀ D →₀ Response σ (Coeff A R)) →ₗ[ℂ] (D →₀ Response σ R) :=
  Finsupp.lsum ℂ fun x => mapSum (singletWeight κ N o (2 * x.1 - x.2))

/-- **The sum over the numbers `m` of words and `n` of singlets** of the values of the coefficients for the exponent
`2m - n`, that is, `2b + n` for `b = m - n` closed words in the other letters. -/
def singletTotal {V : Type} [AddCommGroup V] [Module ℂ V] : (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] V ⊗[ℂ] R :=
  Finsupp.lsum ℂ fun x => (singletWeight κ N o (2 * x.1 - x.2)).lTensor V

variable {o}

omit [LinearOrder σ] [Fintype σ] in
theorem value_singletSum (v : TestIntegral H T → ℂ) (y : ℕ × ℕ →₀ Expansion H T σ (Coeff A R)) :
    IntegralSum.value v (singletSum o κ N y) = singletTotal o κ N (evaluateParts (IntegralSum.value v) y) := by
  refine LinearMap.congr_fun (f := (IntegralSum.value v).comp (singletSum o κ N))
    (g := (singletTotal o κ N).comp (evaluateParts (IntegralSum.value v))) (Finsupp.lhom_ext fun x s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateParts_single, singletSum, singletTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, value_mapSum]

/-- The sum over all indices for a product of words without edges, for a linear function of the coefficient. -/
theorem sum_vertexTerm_of {odd : ν → Bool} (e : Names q τ G.odd odd) (φ : TestField odd H T σ J) (X : TraceWord q H)
    (c : Coeff A R) (u : Coeff A R →ₗ[ℂ] R) : ∑ r : Typed τ (q.src ∘ X.label), φ.vertexTerm (u c) (X.entry e r) =
      mapSum u (vertexSum e φ X c) := by
  refine Eq.trans ?_ (traceSum_map _ _ (mapSum u).toAddMonoidHom _).symm
  rw [traceSum_closed X.closed]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = mapSum _ (φ.vertexTerm c _)
  rw [vertexTerm_coefficient, vertexTerm_coefficient φ _ c, mapSum_coefficientMap]
  rfl

variable {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (φ : TestField F.odd H T σ J) (he : e.Respects)
  (hq : Opposite q G) (hs : SingletType q o) (hτ : sizes τ o = 1)
include he hq hs hτ

/-- **M3 with singlets, for one graph.** The sum over all indices of the terms of a matching for the words in the
entries of the matrices is the term for the words without indices, with the value of the coefficient for the exponent
of the new words. -/
theorem sum_singletTerm (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (hx : ∀ v, (x v).Alone o) (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) (p : Matching (owner (lists x))) :
    ∑ r : ∀ v, Typed τ (q.src ∘ (x v).label), F.connectedTerm φ ((κ : R) ^ 2) (fun v => (x v).entry e (r v)) t
      (fun v => singletWeight κ (sizes τ) o ((x v).exponent o) (c v)) p =
        mapSum (singletWeight κ (sizes τ) o (exponent o (q.src ∘ labels (lists x) ∘ freeLabel p)
          (newWords p (nextAll x)))) (surfaceTerm G e φ x t c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [surfaceTerm, dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun r _ => dite_eq_right hp
  refine (sum_connectedTerm_of e φ he hq ((κ : R) ^ 2) x t _ p hp).trans (Eq.trans ?_
    (mapSum_surfaceTerm e φ x t c p hp _).symm)
  by_cases hz : wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p = 0
  · rw [hz, zero_smul, zero_smul]
  have ho : ∀ d ∈ p.val, q.src (labels (lists x) (ofLex d).1) = q.tgt (labels (lists x) (ofLex d).2) ∧
      q.tgt (labels (lists x) (ofLex d).1) = q.src (labels (lists x) (ofLex d).2) := fun d hd => by
    have h1 : G.fields.coeff (labels (lists x)) d ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) d hd
    have h2 : G.fields.coeff (labels (lists x)) d =
        G.pair (labels (lists x) (ofLex d).1) (labels (lists x) (ofLex d).2) :=
      ite_eq_right (p.prop.ordered d hd).ne
    exact hq _ _ (h2 ▸ h1)
  have h3 := weight_singlets p hx hs ho hτ hp.1 κ (degree G.odd ∘ lists x) t hc
  refine congrArg (_ • ·) (congrArg (traceSum _ _) (funext fun y => ?_))
  exact congrArg (fun r => φ.edgePolynomial (e.name ∘ y) (freeOwner p) (graph p) r hp.2 hp.1
    (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))) h3

/-- **M3 with singlets: the sum over all graphs.** For every finite set of indices with one index of the type `o` and
every even `κ` the formal sum for the words in the entries of the matrices, with the loop parameter `κ²`, is the sum
over the numbers of words and singlets of the values of the coefficients. -/
theorem TraceFamily.singletExpansion_eq (f : TraceFamily q H (Coeff A R)) (hf : f.Singlet o) (s : ℕ → ℂ) (N : ℕ) :
    F.weightedExpansion φ ((κ : R) ^ 2) (f.expandWith e (f.singletCoeff o κ (sizes τ))).word
      (f.expandWith e (f.singletCoeff o κ (sizes τ))).parity (f.expandWith e (f.singletCoeff o κ (sizes τ))).coeff s N =
        singletSum o κ (sizes τ) (f.singletExpansion o e φ s N) := by
  let W : ℕ → Coeff A R →ₗ[ℂ] R := singletWeight κ (sizes τ) o
  let b : f.Index → R := f.singletCoeff o κ (sizes τ)
  have h1 (x : ℕ × ℕ) (y : Expansion H T σ (Coeff A R)) :
      singletSum o κ (sizes τ) (Finsupp.single x y) = mapSum (W (2 * x.1 - x.2)) y := by
    rw [singletSum, Finsupp.lsum_single]
  -- the products of words without edges
  have h2 : ∑ x : Σ i, Typed τ (q.src ∘ (f.word i).label), φ.vertexTerm (b x.1) ((f.word x.1).entry e x.2) =
      singletSum o κ (sizes τ) (∑ i, Finsupp.single ((f.word i).words, singlets o (q.src ∘ (f.word i).label))
        (vertexSum e φ (f.word i) (f.coeff i))) := by
    rw [map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1]
    have hb : b i = W (2 * (f.word i).words - singlets o (q.src ∘ (f.word i).label)) (f.coeff i) := rfl
    rw [← sum_vertexTerm_of e φ (f.word i) (f.coeff i), ← hb]
  -- the graphs with edges
  have h3 (k : ℕ) (u : Fin (k + 2) → f.Index) : ∑ r : ∀ v, Typed τ (q.src ∘ (f.word (u v)).label),
      ∑ p : Matching (owner (lists (f.word ∘ u))), s p.val.card • F.connectedTerm φ ((κ : R) ^ 2)
        (fun v => (f.word (u v)).entry e (r v)) (f.parity ∘ u) (fun v => b (u v)) p =
      singletSum o κ (sizes τ) (∑ p : Matching (owner (lists (f.word ∘ u))),
        Finsupp.single (cycleCount (newWords p (nextAll (f.word ∘ u))),
          singlets o (q.src ∘ labels (lists (f.word ∘ u)) ∘ freeLabel p))
            (s p.val.card • surfaceTerm G e φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p)) := by
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum, h1, map_smul]
    exact congrArg (_ • ·) (sum_singletTerm κ e φ he hq hs hτ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u)
      (fun v => (hf (u v)).1) (fun v => (hf (u v)).2) p)
  rw [TraceFamily.singletExpansion, PairingData.weightedExpansion, map_add, map_smul]
  refine congrArg₂ (· + ·) (congrArg (s 0 • ·) h2) ((Finset.sum_congr rfl fun k _ => ?_).trans (map_sum _ _ _).symm)
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) ((sum_tuples (S := fun i => Typed τ (q.src ∘ (f.word i).label)) fun u => ∑ p, s p.val.card •
    F.connectedTerm φ ((κ : R) ^ 2) (fun v => (f.word (u v).1).entry e (u v).2) (fun v => f.parity (u v).1)
      (fun v => b (u v).1) p).trans ?_)
  exact Finset.sum_congr rfl fun u _ => h3 k u

end Expansion

end HTProof.Uniform
end
