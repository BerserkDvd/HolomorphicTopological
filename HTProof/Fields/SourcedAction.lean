module

public import HTProof.Fields.DefectFeynmanSums
public import HTProof.Fields.SourcedBackground
public import HTProof.Universal.SourceEdge

/-!
# The background made by a source on a defect

Layer F, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the
defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`. In `SourcedBackground.lean` a background `e` of the
bulk is a field with a conjugate field `f`: the density of the bulk has the term `e O`, and the
coupling of the defect has the source `k f`. In this file we compute the effective action in the
simplest case. The result is the background which the source makes, with its sign.

**The theorem.** Let the coupling of the bulk be `∑_i e w_i ⊗ x_i` (`backgroundFamily`), where the
`w_i` are products of fields with holomorphic derivatives, of the parity of `p+1`, and no two of
their letters are paired. Let the coupling of the defect be the source `f ⊗ k` (`singleSource`). The
coefficients are even, and `k` commutes with the `x_i`. Let the components `e` and `f` of the test
field `φ` be zero. Then for `0 < ε` the regulated effective action between the scales `ε` and `L` is

  `∑_i ∫ σ P_[ε,L](x_N) w_i(φ)(x) ⊗ x_i k`,   `σ = (-1)^(p (r+s-1) + r t)`   (`regulated_source`).

Here `x_N` are the coordinates of `x` normal to the defect, and `P_[ε,L]` is the propagator of the
normal directions between the two scales (`normalBackground`, `sourceSign`). The action contains all
graphs with fewer than `N` vertices, for any `N ≥ 3`. For `ε → 0` one gets the effective action at
the scale `L` (`tendsto_source`).

So the source `k f` gives the background `e` the value `σ k P_[ε,L]`. In precise terms, the sum
above is the value of the terms `e w_i ⊗ x_i` at the test field with the component `e = σ P_[ε,L]`,
times `k` (`regulated_source_field`). Test fields have compact support, so this component is
prescribed only on the supports of the other fields.

**All scales.** For `ε → 0` and `L → ∞` the form `P_[ε,L]` tends to the form `normalForm` of
`Universal/NormalPropagator.lean` (`tendsto_normalBackground`).

* For an interface, `(r,s) = (0,1)`, the sign is `σ = 1`, and the background is `-(k/2) sign u`
  (`sourceSign_wall`, `tendsto_normalBackground_wall`).
* For one complex normal direction it is `σ = (-1)^t`, and the background is `-(-1)^t k/z`
  (`sourceSign_pole`, `normalForm_pole`).
* For one complex and one real normal direction it is `σ = (-1)^h` (`sourceSign_monopole`,
  `normalForm_monopole`).

**The proof.** Only `e` and `f` are paired, and every word contains one of them. So every vertex has
at most one edge, and a connected graph has at most two vertices (`mixed_zero`). The graphs with
one vertex vanish, because the components `e` and `f` of the test field are zero (`bulk_graphs`,
`defect_graphs`). There remain the graphs with one vertex in the bulk, one vertex on the defect, and
one edge. The test form does not depend on the position on the defect, and the integral over this
position gives the propagator of the normal directions with the sign `vertexSign`, which depends on
the order of the two vertices (`integral_edge` in `Universal/SourceEdge.lean`).

* If the vertex in the bulk is the first one, this sign is `(-1)^(p d + r t)`. The Wick factor is
  `⟨e, f⟩ = 1`, because no sign arises when `f` is moved past `w_i` (`wick_first`).
* If it is the second one, this sign is `(-1)^(d + r t)`, and the Wick factor is `⟨f, e⟩`
  (`wick_second`).

In both cases the product of the signs is `σ`. So the two orders cancel the factor `1/2!`.
-/

@[expose] public section
noncomputable section

/-! ### Products of fields with a form in front -/

namespace HTProof.Pairing.TestField

open Graph Grassmann MeasureTheory MvPolynomial Operator JetWord
open Koszul (collect_cons)
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {H T k : ℕ} (φ : TestField odd H T σ J)

/-- The differentials of a word, if the positions of its letters are identified. -/
theorem differentials_pull {n : ℕ} (a : Fin k → ι) (j : Fin k → J) (ρ : Fin k → Fin n) :
    partialPull ρ (φ.differentials a j) =
      orderedProduct fun i => formAt (ρ i) (monomial (φ.forms (a i) (j i))) := by
  rw [differentials, map_orderedProduct]
  exact congrArg orderedProduct (funext fun i => formAt_pull ρ i _)

/-- The test form of a word with one more letter in front, which has no derivatives. -/
theorem remainderForm_cons (e : ι) (a : Fin k → ι) (j₀ : J) (j : Fin k → J)
    (l : List (Fin k × Fin H)) (x : Fin 1 → Space H T) :
    φ.remainderForm (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j : Fin (k+1) → J) (fun _ => 0)
        (l.map (Prod.map Fin.succ id)) x =
      formAt 0 (φ.letterPart e j₀ [] (x 0)) * φ.remainderForm a j (fun _ => 0) l x := by
  let g (z : Fin k → Space H T) : ℂ := ∏ i, φ.fn (a i) (j i) (z i)
  have hs : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_prod fun i _ => (φ.smooth (a i) (j i)).comp (contDiff_apply ℝ _ i)
  have hg : BoundedDerivs g := ⟨hs, fun r => by
    obtain ⟨C, _, hC⟩ := (separated_compact _ fun i =>
      φ.compact (a i) (j i)).exists_bound_iteratedFDeriv hs r
    exact ⟨C, hC r le_rfl⟩⟩
  have h1 : (fun z : Fin (k+1) → Space H T => ∏ i, φ.fn ((Fin.cons e a : Fin (k+1) → ι) i)
      ((Fin.cons j₀ j : Fin (k+1) → J) i) (z i)) =
        fun z => φ.fn e j₀ (z 0) * g (z ∘ Fin.succ) := funext fun z => Fin.prod_univ_succ _
  have h2 : partialPull (fun _ => (0 : Fin 1))
      (φ.differentials (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j)) =
        formAt 0 (monomial (φ.forms e j₀)) * partialPull (fun _ => 0) (φ.differentials a j) := by
    rw [differentials_pull, differentials_pull]
    rfl
  rw [remainderForm, remainderForm, partialJet_separated fun i => φ.smooth (a i) (j i),
    partialJet_separated fun i => φ.smooth _ _, h1, positionWord_succ (φ.smooth e j₀) hg, h2,
    letterPart, map_smul, smul_mul_smul_comm]
  rfl

variable [Fintype σ]

/-- One more letter without parameters in front does not change the coefficient. -/
theorem coefficient_cons {e : ι} (a : Fin k → ι) {j₀ : J} (j : Fin k → J)
    (he : φ.params e j₀ = ∅) :
    φ.coefficient (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j) = φ.coefficient a j := by
  have h1 : (monomial (∅ : Finset σ) : Grassmann σ) = 1 := by simp [monomial_sorted]
  rw [coefficient, collect_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, he, Finset.card_empty, zero_mul, pow_zero, one_smul,
    h1, one_mul]
  rfl

variable [Fintype J]

/-- **The integral of a product of fields with a form in front**: the integral of the form `E` on
spacetime times the product of the fields `φ^(a 0) φ^(a 1) ⋯`, with the holomorphic derivatives in
the polynomial `P`. -/
def integrateWith (E : TestForm 1 H T) (a : Fin k → ι) (P : Jets (Fin k) H) : Grassmann σ :=
  ∑ p ∈ P.support, P.coeff p • ∑ j : Fin k → J, (∫ x, Wick.trace (E x *
    φ.remainderForm a j (fun _ => (0 : Fin 1)) (Finsupp.toMultiset p).toList x)) •
      φ.coefficient a j

theorem integrateWith_smul (c : ℂ) (E : TestForm 1 H T) (a : Fin k → ι) (P : Jets (Fin k) H) :
    φ.integrateWith (fun x => c • E x) a P = c • φ.integrateWith E a P := by
  simp only [integrateWith, smul_mul_assoc, map_smul, smul_eq_mul, integral_const_mul,
    Finset.smul_sum, smul_smul, mul_left_comm]

/-- Only the values of the form on the supports of the fields matter. -/
theorem integrateWith_congr {E E' : TestForm 1 H T} {a : Fin k → ι}
    (h : ∀ x, (∀ i, ∃ j, x 0 ∈ tsupport (φ.fn (a i) j)) → E x = E' x) (P : Jets (Fin k) H) :
    φ.integrateWith E a P = φ.integrateWith E' a P := by
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun j _ =>
    congrArg (· • _) (integral_congr_ae (.of_forall fun x => congrArg _ ?_)))
  by_cases hx : ∀ i, x 0 ∈ tsupport (φ.fn (a i) (j i))
  · exact congrArg (· * _) (h x fun i => ⟨j i, hx i⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have h1 : φ.remainderForm a j (fun _ => 0) (Finsupp.toMultiset p).toList x = 0 :=
      partialJet_separated_zero _ _ _ _ _ i hi
    exact (congrArg (E x * ·) h1).trans ((mul_zero _).trans
      ((congrArg (E' x * ·) h1).trans (mul_zero _)).symm)

/-- Other components of the test field do not matter. -/
theorem integrateWith_drop {U : ι → Prop} (E : TestForm 1 H T) {a : Fin k → ι}
    (h : ∀ i, ¬U (a i)) (P : Jets (Fin k) H) :
    (φ.drop U).integrateWith E a P = φ.integrateWith E a P := by
  have h1 (i j) : (φ.drop U).fn (a i) j = φ.fn (a i) j := ite_eq_right (h i)
  simp only [integrateWith, remainderForm, h1]
  rfl

/-- The component of a test field for the letter `i`, as a form in the position of one vertex. The
parameters are left out. So this is meant for components without parameters. -/
def letterForm (i : ι) : TestForm 1 H T := fun x => ∑ j, formAt 0 (φ.letterPart i j [] (x 0))

/-- **A letter in front without parameters and without derivatives** gives its form in front of the
other fields. -/
theorem integrateWord_cons {e : ι} (he : ∀ j, φ.params e j = ∅)
    (a : Fin k → ι) (z : Fin k → MvPolynomial (Fin H) ℂ) :
    φ.integrateWord ⟨k+1, k.succ_pos, Fin.cons e a, Fin.cons 1 z⟩ =
      φ.integrateWith (φ.letterForm e) a (tensorJets z) := by
  let f : Fin k × Fin H → Fin (k+1) × Fin H := Prod.map Fin.succ id
  have hf : Function.Injective f := (Fin.succ_injective k).prodMap Function.injective_id
  have h1 : tensorJets (Fin.cons 1 z : Fin (k+1) → _) = rename f (tensorJets z) := by
    simp only [tensorJets, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, one_mul,
      map_prod, rename_rename]
    rfl
  rw [integrateWord, h1, support_rename_of_injective hf,
    Finset.sum_image (Finsupp.mapDomain_injective hf).injOn, integrateWith]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_rename_mapDomain f hf]
  refine congrArg _ ?_
  have h2 : (Finsupp.toMultiset (p.mapDomain f)).toList.Perm
      ((Finsupp.toMultiset p).toList.map f) := Multiset.coe_eq_coe.mp (by
    rw [Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map])
  generalize (Finsupp.toMultiset p).toList = l at h2
  rw [← (Fin.consEquiv fun _ : Fin (k+1) => J).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 (j₀ : J) := φ.remainder_test (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j) k.succ_pos
    (fun _ => (0 : Fin 1)) (l.map f)
  have h4 (j₀ : J) : Integrable fun x => Wick.trace (formAt 0 (φ.letterPart e j₀ [] (x 0)) *
      φ.remainderForm a j (fun _ => 0) l x) :=
    (vertex_integrable (h3 j₀)).congr (.of_forall fun x => by
      change _ = Wick.trace _
      rw [← φ.remainderForm_cons e a j₀ j l x]
      simpa [vertexDensity] using Wick.coeff_fibreMap_time (m := 0) _)
  simp only [letterForm, Finset.sum_mul, map_sum]
  rw [integral_finsetSum _ fun j₀ _ => h4 j₀, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  simp only [Fin.consEquiv_apply]
  rw [φ.coefficient_cons a j (he j₀), φ.remainder_perm _ _ k.succ_pos _ h2,
    Wick.vertexIntegral_trace]
  exact congrArg (· • _) (integral_congr_ae (.of_forall fun x => congrArg _
    (φ.remainderForm_cons e a j₀ j l x)))

end HTProof.Pairing.TestField

/-! ### The graphs with a source on the defect -/

namespace HTProof.Pairing.Defect.Intrinsic.Source

open MvPolynomial Graph Operator JetWord TensorProduct Koszul
open Graph.Defect.Intrinsic (Diagram Series)
open Graph.Defect.Intrinsic.Source (vertexSign)
open scoped Classical

variable {ι κ M σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R]

section Diagrams

variable {k : ℕ} {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) {v v' : Fin 2}
  (hv : v ∉ D) (hv' : v' ∈ D) (hc : 0 < r+s) {B : Graph 2 1} (hg : B.Connected) (h0 : B.src 0 = 0)
  (h1 : B.tgt 0 = 1) {E : Finset (Fin 1)} (he : E ⊆ B.edgeSet D) {ε : ℝ} (hε : 0 < ε) (L : ℝ)

include hv hv' hc h0 h1 hε in
/-- **The Feynman integral of the graph with one edge between the bulk and the defect**, if the test
form does not depend on the position of the defect vertex. -/
theorem feynman_edge (q : Fin 0 → Fin 1 × Fin (h+r)) {a : TestForm 1 (h+r) (t+s)}
    {b : TestForm 2 (h+r) (t+s)} (hb : IsTestData b) (hab : b = partialJet (fun _ => v) [] a) :
    Diagram.feynman ε L ⟨2, 0, 0, D, hd, hu, B, hg, E, he, b, hb, q⟩ =
      vertexSign h t r s v * ∫ x, Wick.trace (normalBackground h t ε L x * a x) := by
  have h2 : (0 : Fin 1) ∉ E := fun h => by
    obtain ⟨h3, h4⟩ := (B.mem_edgeSet D 0).mp (he h)
    rw [h0] at h3
    rw [h1] at h4
    have h5 : v = 0 ∨ v = 1 := by omega
    exact h5.elim (fun h => hv (h ▸ h3)) fun h => hv (h ▸ h4)
  have h3 : b = fun x => partialPull (fun _ => v) (a fun _ => x v) :=
    hab.trans (funext fun x => partialJet_nil _ _ _)
  have h4 := (Graph.Defect.Intrinsic.regulated_slab (u := q) hε hg he hb L).1
  subst h3
  exact Graph.Defect.Intrinsic.Source.integral_edge h0 h1 h2 q hε L hc hv hv' h4

include hv hv' hc h0 h1 hε in
/-- The sum of these integrals for a product of fields at the bulk vertex, with derivatives. -/
theorem eval_polynomial {odd : ι → Bool} (F : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
    (hk : 0 < k) (b : R) (Q : Jets (Fin k) (h+r)) : Series.eval (Diagram.feynman ε L)
      (polynomial F D hd hu a (fun _ => v) b B hg hk E he
        (rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin k), i.2)) Q)) =
      (vertexSign h t r s v • F.integrateWith (normalBackground h t ε L) a Q) ⊗ₜ[ℂ] b := by
  let f : Fin k × Fin (h+r) → (Fin 1 ⊕ Fin k) × Fin (h+r) := fun i => (Sum.inr i.1, i.2)
  have hf : Function.Injective f := Sum.inr_injective.prodMap Function.injective_id
  -- the word of the derivatives on the edge is empty
  have h2 (p : Fin k × Fin (h+r) →₀ ℕ) : shiftWord (p.mapDomain f) = [] := by
    have h3 : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 × Fin (h+r) =>
        p.mapDomain f (.inl i.1, i.2)) = 0 := Finsupp.ext fun i =>
      Finsupp.mapDomain_of_notMem_range p _ fun ⟨_, hj⟩ =>
        absurd (congrArg Prod.fst hj) Sum.inr_ne_inl
    rw [shiftWord, h3, map_zero, Multiset.toList_zero]
  have h3 (p : Fin k × Fin (h+r) →₀ ℕ) :
      freeWord (p.mapDomain f) = (Finsupp.toMultiset p).toList := by
    refine congrArg (fun p => (Finsupp.toMultiset p).toList) (Finsupp.ext fun i => ?_)
    exact Finsupp.mapDomain_apply_of_injective hf p i
  rw [polynomial, support_rename_of_injective hf,
    Finset.sum_image (Finsupp.mapDomain_injective hf).injOn, map_sum, TestField.integrateWith,
    Finset.smul_sum, sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_rename_mapDomain f hf, h2, h3, map_smul, smul_comm, ← smul_tmul', Finset.smul_sum,
    sum_tmul]
  refine congrArg _ ?_
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  have h4 : F.remainderForm a j (fun _ => v) (Finsupp.toMultiset p).toList = partialJet (fun _ => v)
      [] (F.remainderForm a j (fun _ => (0 : Fin 1)) (Finsupp.toMultiset p).toList) :=
    (partialJet_twice (fun _ => (0 : Fin 1)) (fun _ => v) _ _).symm
  have h5 := feynman_edge hd hu hv hv' hc hg h0 h1 he hε L ([] : List (Fin 1 × Fin (h+r))).get
    (F.remainder_test a j hk (fun _ => v) (Finsupp.toMultiset p).toList) h4
  have h6 (d : Diagram h t r s) (z : Response σ R) :
      Series.eval (Diagram.feynman ε L) (Finsupp.single d z) = Diagram.feynman ε L d • z := by
    simp [Series.eval]
  refine (h6 _ _).trans ((congrArg (· • _) h5).trans ?_)
  rw [mul_smul, smul_tmul', smul_tmul']

end Diagrams

/-- If the two paired letters have no derivatives, only those of the free letters remain. -/
theorem differences_free {H k l : ℕ} (e : Fin l ≃ Letter 1 (Fin k))
    {z : Fin l → MvPolynomial (Fin H) ℂ} (h1 : z (e.symm (.inl 0)) = 1)
    (h2 : z (e.symm (.inr (.inl 0))) = 1) :
    differences 1 (Fin k) H (rename (Prod.map e id) (tensorJets z)) =
      rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin k), i.2))
        (tensorJets fun i => z (e.symm (.inr (.inr i)))) := by
  simp only [tensorJets, map_prod]
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one,
    Fin.prod_univ_one, h1, h2]
  simp only [map_one, one_mul, rename_rename]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine DFunLike.congr_fun (f := (differences 1 (Fin k) H).comp (rename _)) ?_ (z _)
  exact MvPolynomial.algHom_ext fun c => by simp [differences]

section Matchings

variable {k l : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (ℏ b : R) (ε L : ℝ)
  {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)

/-- The value of a matching of the letters `y` with the derivatives `z` at two vertices. -/
def matchValue {w : Fin l → Fin 2} (y : Fin l → ι ⊕ κ) (z : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (p : Matching w) : Response σ R :=
  Series.eval (Diagram.feynman ε L) (if hp : (graph p).Connected ∧ 0 < (unused p).card then
    (1 * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) p) •
      polynomial F D hd hu (y ∘ freeLabel p) (freeOwner p) (ℏ ^ loops 2 p.val.card * b) (graph p)
        hp.1 hp.2 (colors D w y p) (allowed D w y p) (differences _ _ _ (arrange p (tensorJets z)))
    else 0)

theorem eval_term (x : Fin 2 → JetWord (ι ⊕ κ) (h+r)) (u : Fin 2 → ℕ) (c : Fin 2 → R)
    (p : Matching (JetWord.owner x)) : Series.eval (Diagram.feynman ε L)
      (term D hd hu G A F (fun _ _ _ => 1) ℏ x u c p) =
    matchValue G A F ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) ε L hd hu
      (JetWord.labels x) (JetWord.jets x) p := rfl

/-- The sum over the matchings for two words with coefficients of parity zero. -/
theorem sum_words {X : Fin 2 → JetWord (ι ⊕ κ) (h+r)} {x y : JetWord (ι ⊕ κ) (h+r)}
    (hX : X = ![x, y]) {u : Fin 2 → ℕ} (hu' : u = fun _ => 0) (c : Fin 2 → R) :
    ∑ p, Series.eval (Diagram.feynman ε L) (term D hd hu G A F (fun _ _ _ => 1) ℏ X u c p) =
      ∑ p : Matching (side x.len y.len), matchValue G A F ℏ (c 0 * c 1) ε L hd hu
        (Fin.append x.label y.label) (Fin.append x.jet y.jet) p := by
  subst hX hu'
  simp only [eval_term, collect_two]
  exact JetWord.two_words (fun {l} w y z => ∑ p : Matching w,
    matchValue G A F ℏ (c 0 * c 1) ε L hd hu y z p) x y

variable {G A F ℏ b ε L hd hu}
variable {w : Fin l → Fin 2} (hw : Monotone w) {i j : Fin l} (hi : w i = 0) (hj : w j = 1)
  {y : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ}

/-- If only the letters `i` and `j` are paired with each other, only the matching with this pair
contributes. -/
theorem matchValue_zero (hp : ∀ a b, a < b → pair G A D w y (toLex (a, b)) ≠ 0 → a = i ∧ b = j)
    (p : Matching w) (hn : p ≠ onePair hw hi hj) : matchValue G A F ℏ b ε L hd hu y z p = 0 := by
  unfold matchValue
  split
  · rename_i hq
    suffices h1 : ∏ e ∈ p.val, pair G A D w y e = 0 by
      rw [wickFactor, h1, mul_zero, mul_zero, zero_smul, map_zero]
    by_contra h1
    have h2 : ∀ e ∈ p.val, e = toLex (i, j) := fun e he => by
      have h3 := hp (ofLex e).1 (ofLex e).2 (p.prop.ordered e he)
        (Finset.prod_ne_zero_iff.mp h1 e he)
      exact ofLex.injective (Prod.ext h3.1 h3.2)
    obtain ⟨e, he, -⟩ := exists_paired p hq.1 (show (0 : Fin 2) ≠ 1 by decide)
    refine hn (Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨h2 e he ▸ he, h2⟩))
  · exact map_zero _

variable {v v' : Fin 2} (hv : v ∉ D) (hv' : v' ∈ D) (hc : 0 < r+s) (hε : 0 < ε)

include hv hv' hc hε in
/-- **The value of the matching with one pair.** -/
theorem matchValue_onePair (hz : z i = 1) (hz' : z j = 1) {g : Fin k → Fin l} (hg : StrictMono g)
    (hg' : ∀ a, (a ≠ i ∧ a ≠ j) ↔ ∃ c, g c = a) (hk : 0 < k) (hgv : ∀ c, w (g c) = v) :
    matchValue G A F ℏ b ε L hd hu y z (onePair hw hi hj) =
      ((wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) (onePair hw hi hj) *
        vertexSign h t r s v) • F.integrateWith (normalBackground h t ε L) (y ∘ g)
          (tensorJets (z ∘ g))) ⊗ₜ b := by
  let p := onePair hw hi hj
  have hf {M : Sort _} (f : ∀ {k : ℕ}, (Fin k → Fin l) → M) : f (freeLabel p) = f g :=
    freeLabel_unique p hg (fun a => (mem_unused_onePair hw hi hj a).trans (hg' a)) f
  have h0 : (graph p : Graph 2 1) = oneEdge := onePair_graph hw hi hj
  have h1 : (graph p : Graph 2 1).Connected := by rw [h0]; exact oneEdge.connected_two
  have h2 : 0 < (unused p).card := by
    rw [show (unused p).card = k from hf fun {k} _ => k]
    exact hk
  have h3 : freeOwner p = fun _ => v := funext (Eq.mpr (hf fun {k} f => ∀ c, w (f c) = v) hgv)
  have he := Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))
  have h4 : (places p).symm (.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = i :=
    congrArg (fun e : Edge l => (ofLex e).1) he
  have h5 : (places p).symm (.inr (.inl (⟨0, Nat.one_pos⟩ : Fin 1))) = j :=
    congrArg (fun e : Edge l => (ofLex e).2) he
  have h6 : differences 1 (Fin (unused p).card) (h+r) (arrange p (tensorJets z)) =
      rename (fun i => ((Sum.inr i.1 : Fin 1 ⊕ Fin (unused p).card), i.2))
        (tensorJets (z ∘ freeLabel p)) :=
    differences_free (places p) ((congrArg z h4).trans hz) ((congrArg z h5).trans hz')
  have h7 := eval_polynomial hd hu hv hv' hc (B := (graph p : Graph 2 1)) h1
    (congrArg (fun B : Graph 2 1 => B.src 0) h0) (congrArg (fun B : Graph 2 1 => B.tgt 0) h0)
      (allowed D w y p) hε L F (y ∘ freeLabel p) h2 b (tensorJets (z ∘ freeLabel p))
  rw [← hf fun {k} f => F.integrateWith (normalBackground h t ε L) (y ∘ f) (tensorJets (z ∘ f)),
    mul_smul, ← smul_tmul', ← h7, ← h3, ← h6]
  refine (congrArg _ (dite_eq_left ⟨h1, h2⟩)).trans ((map_smul _ _ _).trans ?_)
  rw [one_mul, show loops 2 p.val.card = 0 from rfl, pow_zero, one_mul]
  rfl

end Matchings

/-! #### The words -/

section Words

/-- The word `e_m w`: the background `e_(m,∅)`, without derivatives, in front of the word `w` of the
bulk. -/
def backgroundWord (m : M) (w : JetWord ι (h+r)) :
    JetWord (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) where
  len := w.len + 1
  pos := Nat.succ_pos _
  label := Fin.cons (.inr (.inr (m, ∅))) (.inl ∘ w.label)
  jet := Fin.cons 1 w.jet

/-- **The coupling of the bulk**: the words `e_m w` for the words `w` of the family `b`, with their
coefficients. -/
def backgroundFamily (m : M) (b : Family ι (h+r) R) :
    Family (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) R :=
  ⟨b.Index, b.finite, backgroundWord m ∘ b.word, b.parity, b.coeff⟩

variable (ι κ h r) in
/-- **The source** `f_m ⊗ k` on the defect: the word `f_(m,∅)`, without derivatives, with the
coefficient `k`. -/
def singleSource (m : M) (k : R) :
    Family (Label (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) κ r) h R where
  Index := Unit
  finite := inferInstance
  word _ := ⟨1, one_pos, fun _ => .inl (.inr (.inl (m, ∅)), 0), fun _ => 1⟩
  parity _ := 0
  coeff _ := k

omit [Ring R] [Algebra ℂ R] in
/-- The word of the source has no derivatives. -/
theorem singleSource_jet (m : M) (k : R) :
    (defectWord ((singleSource ι κ h r m k).word ())).jet = fun _ => 1 :=
  funext fun _ => by simp [defectWord, liftWord, singleSource, asJet]

variable (κ) in
/-- The letters of the word `e_m w`, among the letters of the bulk and of the defect. -/
def backgroundLabels (m : M) (w : JetWord ι (h+r)) :
    Fin (w.len+1) → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ :=
  Sum.inl ∘ (backgroundWord m w).label

variable (ι κ h) in
/-- The letter of the source, among the letters of the bulk and of the defect. -/
def sourceLabels (m : M) : Fin 1 → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ :=
  fun _ => .inl (.inr (.inl (m, ∅)))

/-- The pairing of two letters of the bulk. -/
theorem pair_bulk (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) {n l : ℕ}
    (D : Finset (Fin (n+1))) {z : Fin l → Fin (n+1)} {y : Fin l → ι ⊕ κ} {a b : Fin l} {i j : ι}
    (hi : y a = .inl i) (hj : y b = .inl j) (h0 : G.pair i j = 0) :
    pair G A D z y (toLex (a, b)) = 0 := by
  simp [pair, hi, hj, h0]

/-- Only the background and the source are paired with each other. Here `P` and `Q` are the places
of the letters `e_m` and `f_m`, and no two letters in `S` are paired. -/
theorem paired_letters {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {S : Set ι}
    (hS : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0) {n l : ℕ} {D : Finset (Fin (n+1))}
    {z : Fin l → Fin (n+1)}
    {y : Fin l → (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ} {P Q : Fin l → Prop}
    (hy : ∀ a, (P a ∧ y a = .inl (.inr (.inr (m, ∅)))) ∨
      (Q a ∧ y a = .inl (.inr (.inl (m, ∅)))) ∨ ∃ i ∈ S, y a = .inl (.inl i)) {a b : Fin l}
    (hn : pair (sourced M G) A D z y (toLex (a, b)) ≠ 0) : (P a ∧ Q b) ∨ (Q a ∧ P b) := by
  have h1 (i j) (hi : y a = .inl i) (hj : y b = .inl j) : (sourced M G).pair i j ≠ 0 :=
    fun h2 => hn (pair_bulk _ A D hi hj h2)
  rcases hy a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨i, hi, ha⟩ <;>
    rcases hy b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨j, hj, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb')
  · exact .inl ⟨ha, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb)
  · exact .inr ⟨ha, hb⟩
  · exact absurd rfl (h1 _ _ ha' hb')
  · exact absurd rfl (h1 _ _ ha' hb)
  · exact absurd rfl (h1 _ _ ha hb')
  · exact absurd rfl (h1 _ _ ha hb')
  · exact absurd (hS i hi j hj) (h1 _ _ ha hb)

end Words

/-! #### The Wick factors -/

section Signs

/-- The sign of the pair of the first letters of two words. -/
theorem pairSign_zero {m n : ℕ} (o : Fin (m+1) → Bool) (o' : Fin (n+1) → Bool) :
    pairSign o o' 0 0 = (-1) ^ ((o' 0).toNat * oddTotal (o ∘ Fin.succAbove 0)) := by
  simp [pairSign, oddBefore]

theorem sign_first {β N p q e : ℕ} (h1 : Even β ↔ Even p) (h2 : Even N ↔ Even (p+1)) :
    (-1 : ℂ) ^ (β * N) * 1 * (-1) ^ (p * (p + (q+1)) + e) = (-1) ^ (p * q + e) := by
  rw [mul_one, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false] at h2 ⊢
  tauto

theorem sign_second {α β p q e : ℕ} (h1 : Even β ↔ Even p) (h2 : Even (α + β) ↔ Even (p + q)) :
    (-1 : ℂ) ^ (α * 0) * ((-1) ^ (p + (q+1)) * (-1) ^ (β * α)) * (-1) ^ (p + (q+1) + e) =
      (-1) ^ (p * q + e) := by
  rw [mul_zero, pow_zero, one_mul, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul] at h2 ⊢
  tauto

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (m : M) {w : JetWord ι (h+r)}

/-- The parities of the source `f_(m,∅)` and of the background `e_(m,∅)`. -/
theorem even_letters : (Even ((sourced M G).odd (.inr (.inl (m, ∅)))).toNat ↔ Even (h+t)) ∧
    (Even (((sourced M G).odd (.inr (.inr (m, ∅)))).toNat +
      ((sourced M G).odd (.inr (.inl (m, ∅)))).toNat) ↔ Even (h+r+(t+s)-1)) :=
  ⟨even_of_sign (neg_one_pow_bodd (h+t)), even_of_sign ((sourced M G).parity (.inr (.inr (m, ∅)))
    (.inr (.inl (m, ∅))) (ne_of_eq_of_ne (ite_eq_left rfl) one_ne_zero))⟩

variable (hw : (-1 : ℂ) ^ degree G.odd w = (-1) ^ (h+t+1)) (hc : 0 < r+s)

include hw hc in
/-- **The sign of the graph, if the bulk vertex is the first one.** The background is paired with
the source, `⟨e, f⟩ = 1`. The source has to pass the word `w`, which has the parity of `h+t+1`. This
gives no sign. -/
theorem wick_first : wickFactor (oddPlaces (allFields (sourced M G) A).odd
      (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)))
    ((allFields (sourced M G) A).fields.coeff
      (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)))
    (onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0)) * vertexSign h t r s 0 =
      sourceSign h t r s := by
  refine (congrArg (· * _) (wickFactor_side (allFields (sourced M G) A) (m := w.len) (n := 0)
    _ _ 0 0)).trans ?_
  have h1 : oddTotal (((allFields (sourced M G) A).odd ∘ backgroundLabels κ m w) ∘
      Fin.succAbove 0) = degree G.odd w := by
    rw [degree, oddPlaces, Finset.card_filter, oddTotal]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (G.odd (w.label c)).toNat = _
    cases G.odd (w.label c) <;> rfl
  have h2 : (allFields (sourced M G) A).pair (backgroundLabels κ m w 0) (sourceLabels ι κ h m 0) =
      1 := ite_eq_left rfl
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [pairSign_zero, h1, h2, sourceSign, vertexSign, ite_eq_left rfl,
    show h+r+(t+s) = h+t + (q+1) by omega, show r+s-1 = q by omega]
  exact sign_first (even_letters G m).1 (even_of_sign hw)

include hc in
/-- **The sign of the graph, if the bulk vertex is the second one.** The source is paired with the
background, `⟨f, e⟩ = (-1)^(d + |f| |e|)`. -/
theorem wick_second : wickFactor (oddPlaces (allFields (sourced M G) A).odd
      (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)))
    ((allFields (sourced M G) A).fields.coeff
      (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)))
    (onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0)) * vertexSign h t r s 1 =
      sourceSign h t r s := by
  refine (congrArg (· * _) (wickFactor_side (allFields (sourced M G) A) (m := 0) (n := w.len)
    _ _ 0 0)).trans ?_
  have h1 : (allFields (sourced M G) A).pair (sourceLabels ι κ h m 0) (backgroundLabels κ m w 0) =
      (-1) ^ (h+r+(t+s)) * exchange (sourced M G).odd (.inr (.inl (m, ∅)))
        (.inr (.inr (m, ∅))) := ite_eq_left rfl
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have h2 := (even_letters G m).2
  rw [show h+r+(t+s)-1 = h+t + q by omega] at h2
  rw [pairSign_zero, h1, exchange_eq, sourceSign, vertexSign, ite_eq_right one_ne_zero,
    show h+r+(t+s) = h+t + (q+1) by omega, show r+s-1 = q by omega]
  exact sign_second (even_letters G m).1 h2

end Signs

/-! #### The graph with two vertices -/

section TwoVertices

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {w : JetWord ι (h+r)}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ c : R)
  {ε : ℝ} (hε : 0 < ε) (L : ℝ) {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (hw : (-1 : ℂ) ^ degree G.odd w = (-1) ^ (h+t+1)) (hc : 0 < r+s)
  (hp : ∀ i j, G.pair (w.label i) (w.label j) = 0)

/-- The integral of `P_[ε,L](x_N) w(φ)(x)` over the bulk: the propagator of the normal directions in
front of the fields of the word `w`. -/
abbrev backgroundValue (ε L : ℝ) (w : JetWord ι (h+r)) : Grassmann σ :=
  φ.integrateWith (normalBackground h t ε L) (Sum.inl ∘ w.label) (tensorJets w.jet)

include hε hw hc hp in
/-- **The two words `e_m w` and `f_m`**, if the bulk vertex is the first one. -/
theorem sum_first (h0 : 0 ∉ D) (h1 : 1 ∈ D) : ∑ p : Matching (side (w.len+1) 1),
      matchValue (sourced M G) A (ambientTest (sourced M G) A φ ψ) ℏ c ε L hd hu
        (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m))
          (Fin.append (Fin.cons 1 w.jet) fun _ => 1) p =
    (sourceSign h t r s • backgroundValue φ ε L w) ⊗ₜ c := by
  let y := Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)
  let g : Fin w.len → Fin (w.len+1+1) := fun a => Fin.castAdd 1 a.succ
  rw [Fintype.sum_eq_single (onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0))
    fun p hn => matchValue_zero (side_mono (w.len+1) 1) (side_left 0) (side_right 0) ?_ p hn]
  · refine (matchValue_onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0) h0 h1 hc hε
      (Fin.append_left _ _ _) (Fin.append_right _ _ _) (g := g) ?_ ?_ w.pos fun a =>
        side_left _).trans ?_
    · exact (Fin.strictMono_castAdd 1).comp Fin.strictMono_succ
    · intro a
      induction a using Fin.addCases with
      | left a =>
        induction a using Fin.cases with
        | zero =>
          exact iff_of_false (fun h => h.1 rfl) fun ⟨c, hc⟩ =>
            Fin.succ_ne_zero c (Fin.castAdd_injective _ _ hc)
        | succ a =>
          exact iff_of_true ⟨fun h => Fin.succ_ne_zero a (Fin.castAdd_injective _ _ h),
            fun h => absurd (congrArg Fin.val h) (by simp; omega)⟩ ⟨a, rfl⟩
      | right a =>
        exact iff_of_false (fun h => h.2 (congrArg _ (Subsingleton.elim a 0))) fun ⟨c, hc⟩ =>
          absurd (congrArg Fin.val hc) (by simp [g]; omega)
    · rw [pair_allFields (sourced M G) A h0, wick_first G A m hw hc]
      have h2 : y ∘ g = Sum.inl ∘ Sum.inl ∘ w.label := funext fun a => Fin.append_left _ _ _
      have h3 : (Fin.append (Fin.cons 1 w.jet : Fin (w.len+1) → _) fun _ : Fin 1 => 1) ∘ g =
        w.jet := funext fun a => Fin.append_left _ _ _
      rw [show y ∘ g = _ from h2, h3]
      rfl
  · intro a b hab hn
    refine (paired_letters (m := m) (S := Set.range w.label) (P := (· = Fin.castAdd 1 0))
      (Q := (· = Fin.natAdd (w.len+1) 0)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hp i j)
        (fun a => ?_) hn).resolve_right ?_
    · induction a using Fin.addCases with
      | left a =>
        induction a using Fin.cases with
        | zero => exact .inl ⟨rfl, Fin.append_left _ _ _⟩
        | succ a => exact .inr (.inr ⟨_, ⟨a, rfl⟩, Fin.append_left _ _ _⟩)
      | right a => exact .inr (.inl ⟨congrArg _ (Subsingleton.elim a 0), Fin.append_right _ _ _⟩)
    · rintro ⟨rfl, rfl⟩
      exact absurd hab (by simp [Fin.lt_def])

include hε hc hp in
/-- **The two words `f_m` and `e_m w`**, if the bulk vertex is the second one. -/
theorem sum_second (h0 : 0 ∈ D) (h1 : 1 ∉ D) : ∑ p : Matching (side 1 (w.len+1)),
      matchValue (sourced M G) A (ambientTest (sourced M G) A φ ψ) ℏ c ε L hd hu
        (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w))
          (Fin.append (fun _ => 1) (Fin.cons 1 w.jet)) p =
    (sourceSign h t r s • backgroundValue φ ε L w) ⊗ₜ c := by
  let y := Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)
  let g : Fin w.len → Fin (1+(w.len+1)) := fun a => Fin.natAdd 1 a.succ
  rw [Fintype.sum_eq_single (onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0))
    fun p hn => matchValue_zero (side_mono 1 (w.len+1)) (side_left 0) (side_right 0) ?_ p hn]
  · refine (matchValue_onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0) h1 h0 hc hε
      (Fin.append_left _ _ _) (Fin.append_right _ _ _) (g := g) ?_ ?_ w.pos fun a =>
        side_right _).trans ?_
    · exact (Fin.strictMono_natAdd 1).comp Fin.strictMono_succ
    · intro a
      induction a using Fin.addCases with
      | left a =>
        exact iff_of_false (fun h => h.1 (congrArg _ (Subsingleton.elim a 0))) fun ⟨c, hc⟩ =>
          absurd (congrArg Fin.val hc) (by simp [g])
      | right a =>
        induction a using Fin.cases with
        | zero =>
          exact iff_of_false (fun h => h.2 rfl) fun ⟨c, hc⟩ =>
            Fin.succ_ne_zero c (Fin.natAdd_injective _ _ hc)
        | succ a =>
          exact iff_of_true ⟨fun h => absurd (congrArg Fin.val h) (by simp),
            fun h => Fin.succ_ne_zero a (Fin.natAdd_injective _ _ h)⟩ ⟨a, rfl⟩
    · rw [pair_allFields (sourced M G) A h1, wick_second G A m hc]
      have h2 : y ∘ g = Sum.inl ∘ Sum.inl ∘ w.label := funext fun a => Fin.append_right _ _ _
      have h3 : (Fin.append (fun _ : Fin 1 => 1) (Fin.cons 1 w.jet : Fin (w.len+1) → _)) ∘ g =
        w.jet := funext fun a => Fin.append_right _ _ _
      rw [show y ∘ g = _ from h2, h3]
      rfl
  · intro a b hab hn
    refine (paired_letters (m := m) (S := Set.range w.label) (P := (· = Fin.natAdd 1 0))
      (Q := (· = Fin.castAdd (w.len+1) 0)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hp i j)
        (fun a => ?_) hn).resolve_left ?_
    · induction a using Fin.addCases with
      | left a => exact .inr (.inl ⟨congrArg _ (Subsingleton.elim a 0), Fin.append_left _ _ _⟩)
      | right a =>
        induction a using Fin.cases with
        | zero => exact .inl ⟨rfl, Fin.append_right _ _ _⟩
        | succ a => exact .inr (.inr ⟨_, ⟨a, rfl⟩, Fin.append_right _ _ _⟩)
    · rintro ⟨rfl, rfl⟩
      exact absurd hab (by simp [Fin.lt_def])

end TwoVertices

/-! #### The other graphs -/

section OtherGraphs

open IntegralSum (value)

variable {H T : ℕ} {ε L : ℝ}

/-- The graph with one vertex gives zero if a field of the word is zero. -/
theorem value_vertexTerm {odd : ι → Bool} (φ : TestField odd H T σ J) (c : R) (x : JetWord ι H)
    {i : Fin x.len} (hi : ∀ j, φ.fn (x.label i) j = 0) :
    value (Wick.feynman ε L) (φ.vertexTerm c x) = 0 := by
  have h1 (j : Fin x.len → J) (l) : φ.remainderForm x.label j (fun _ => (0 : Fin 1)) l = 0 :=
    funext fun y => partialJet_separated_zero _ _ _ _ _ i (by rw [hi, tsupport_zero]; exact id)
  simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul,
    IntegralSum.value_single, Wick.feynman, h1, Pi.zero_apply, map_zero,
    MeasureTheory.integral_zero, zero_smul, Finset.sum_const_zero, smul_zero]

/-- A connected graph with at least two vertices gives zero if no two letters of its words are
paired. -/
theorem connectedTerm_zero (G : PairingData ι H T) (φ : TestField G.odd H T σ J) {n : ℕ}
    {x : Fin (n+1) → JetWord ι H} (hx : ∀ v u a c, G.pair ((x v).label a) ((x u).label c) = 0)
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R) (hn : 0 < n)
    (p : Matching (JetWord.owner x)) : G.connectedTerm φ ℏ x u c p = 0 := by
  unfold PairingData.connectedTerm
  split
  · rename_i hp
    have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨z, hz⟩ := exists_ne (0 : Fin (n+1))
    obtain ⟨e, he, -⟩ := exists_paired p hp.1 hz
    have h1 : G.fields.coeff (JetWord.labels x) e = 0 := ite_eq_iff.mpr (or_iff_not_imp_left.mpr
      fun h => ⟨fun h2 => h ⟨h2, rfl⟩, hx _ _ _ _⟩)
    rw [wickFactor, Finset.prod_eq_zero he h1, mul_zero, zero_smul]
  · rfl

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {b : Family ι (h+r) R}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ k : R) (N : ℕ)
  (hp : ∀ i j a c, G.pair ((b.word i).label a) ((b.word j).label c) = 0)

include hp in
/-- The graphs with bulk vertices only give zero, if the test field has no component `e_m`. -/
theorem bulk_graphs (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0) :
    value (Wick.feynman ε L) ((sourced M G).expansion φ ℏ (backgroundFamily m b).word
      (backgroundFamily m b).parity (backgroundFamily m b).coeff N) = 0 := by
  have h1 (i j : b.Index) (a : Fin ((b.word i).len+1)) (c : Fin ((b.word j).len+1)) :
      (sourced M G).pair ((backgroundWord m (b.word i)).label a)
        ((backgroundWord m (b.word j)).label c) = 0 := by
    induction a using Fin.cases with
    | zero => induction c using Fin.cases <;> rfl
    | succ a =>
      induction c using Fin.cases with
      | zero => rfl
      | succ c => exact hp i j a c
  have h2 (i : (backgroundFamily m b).Index) : value (Wick.feynman ε L)
      (φ.vertexTerm ((backgroundFamily m b).coeff i) ((backgroundFamily m b).word i)) = 0 :=
    value_vertexTerm φ _ _ (i := (0 : Fin ((b.word i).len+1))) he
  simp only [PairingData.expansion, PairingData.connectedExpansion, PairingData.connectedOrder,
    map_add, map_sum, map_smul]
  rw [Finset.sum_eq_zero fun i _ => h2 i, zero_add]
  refine Finset.sum_eq_zero fun n _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun p _ => ?_)
  rw [connectedTerm_zero (sourced M G) φ (fun v u a c => h1 _ _ a c) _ _ ℏ n.succ_pos, map_zero]

/-- The graphs with vertices on the defect only give zero, if the test field has no component
`f_m`. -/
theorem defect_graphs (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) :
    value (Wick.feynman ε L) ((theory (sourced M G).odd A r).expansion
      (test (sourced M G).odd A φ ψ) ℏ (singleSource ι κ h r m k).word
        (singleSource ι κ h r m k).parity (singleSource ι κ h r m k).coeff N) = 0 := by
  have h1 (j : J) : (test (sourced M G).odd A φ ψ).fn (.inl (.inr (.inl (m, ∅)), 0)) j = 0 := by
    change (if _ then Normal.trace 0 (φ.fn (.inr (.inl (m, ∅))) j ∘ _) else 0) = 0
    rw [hf]
    exact (congrArg (ite _ · 0) (Normal.trace_zero _)).trans (ite_self _)
  simp only [PairingData.expansion, PairingData.connectedExpansion, PairingData.connectedOrder,
    map_add, map_sum, map_smul]
  rw [Finset.sum_eq_zero fun i _ => value_vertexTerm _ _ _ (i := (0 : Fin 1)) h1, zero_add]
  refine Finset.sum_eq_zero fun n _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun p _ => ?_)
  rw [connectedTerm_zero _ _ (fun v u a c => rfl) _ _ ℏ n.succ_pos, map_zero]

variable (κ m b) in
/-- All words, as words in the letters of the bulk and of the defect. -/
abbrev wordAt : (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index →
    JetWord ((ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ) (h+r) :=
  Sum.elim (bulkWord κ ∘ (backgroundFamily m b).word) (defectWord ∘ (singleSource ι κ h r m k).word)

omit [Ring R] [Algebra ℂ R] in
/-- The letters of the words. -/
theorem letter_cases (q : (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index)
    (a : Fin (wordAt κ m b k q).len) :
    ((q.isRight = false ∧ a.val = 0) ∧
        (wordAt κ m b k q).label a = .inl (.inr (.inr (m, ∅)))) ∨
      ((q.isRight = true ∧ a.val = 0) ∧
        (wordAt κ m b k q).label a = .inl (.inr (.inl (m, ∅)))) ∨
      ∃ i ∈ Set.range fun c : (i : b.Index) × Fin (b.word i).len => (b.word c.1).label c.2,
        (wordAt κ m b k q).label a = .inl (.inl i) := by
  rcases q with i | u
  · change Fin ((b.word i).len+1) at a
    induction a using Fin.cases with
    | zero => exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    | succ a => exact .inr (.inr ⟨_, ⟨⟨i, a⟩, rfl⟩, rfl⟩)
  · change Fin 1 at a
    exact .inr (.inl ⟨⟨rfl, Nat.lt_one_iff.mp a.isLt⟩, rfl⟩)

include hp in
/-- **A graph with vertices of both kinds** has only two vertices. -/
theorem mixed_zero {n : ℕ} (hn : 1 < n)
    (e : Fin (n+1) → (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index) :
    Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1) e =
      0 := by
  unfold Finite.mixedTuple
  split
  swap
  · rfl
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold term
  split
  swap
  · rfl
  rename_i hq
  let X := wordAt κ m b k ∘ e
  suffices h1 : ∏ f ∈ p.val, pair (sourced M G) A (marked e) (JetWord.owner X)
      (JetWord.labels X) f = 0 by
    refine smul_eq_zero_of_left ?_ _
    rw [wickFactor]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h1)
  by_contra h1
  -- the first letter of a word of the bulk and of the defect
  let first (o : Bool) (i : Fin (JetWord.size X)) : Prop :=
    (e (JetWord.owner X i)).isRight = o ∧ (ofLex (JetWord.index X i)).2.val = 0
  have h2 (o : Bool) (i j) (hij : JetWord.owner X i = JetWord.owner X j) (hi : first o i)
      (hj : first o j) : i = j := by
    obtain ⟨v, a, a', rfl, rfl⟩ := JetWord.same_owner X hij
    have h3 (a : Fin (X v).len) : (ofLex (JetWord.index X (JetWord.place X v a))).2.val = a.val :=
      congrArg (fun q : JetWord.Places X => (ofLex q).2.val) ((JetWord.index X).apply_symm_apply _)
    exact congrArg _ (Fin.ext ((h3 a).symm.trans (hi.2.trans (hj.2.symm.trans (h3 a')))))
  have h3 (f) (hf : f ∈ p.val) := paired_letters (A := A) (D := marked e) (z := JetWord.owner X)
    (y := JetWord.labels X) (P := first false) (Q := first true) (S := Set.range
      fun c : (i : b.Index) × Fin (b.word i).len => (b.word c.1).label c.2)
      (by rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩; exact hp _ _ _ _) (fun i => letter_cases k _ _)
        (a := (ofLex f).1) (b := (ofLex f).2) (Finset.prod_ne_zero_iff.mp h1 f hf)
  have hl (i) (hi : first false i) : JetWord.owner X i ∈ (marked e)ᶜ := Finset.mem_compl.mpr
    fun h => Bool.false_ne_true (hi.1.symm.trans (Finset.mem_filter.mp h).2)
  have hr (i) (hi : first true i) : JetWord.owner X i ∈ marked e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩
  have h4 : p.val.card ≤ (marked e)ᶜ.card := card_pairs_le p (first false) _ (fun f hf =>
    (h3 f hf).elim (fun h => ⟨_, by simp [ends], h.1, hl _ h.1⟩)
      fun h => ⟨_, by simp [ends], h.2, hl _ h.2⟩) (h2 false)
  have h5 : p.val.card ≤ (marked e).card := card_pairs_le p (first true) _ (fun f hf =>
    (h3 f hf).elim (fun h => ⟨_, by simp [ends], h.2, hr _ h.2⟩)
      fun h => ⟨_, by simp [ends], h.1, hr _ h.1⟩) (h2 true)
  have h6 := edge_bound (graph p) hq.1
  have h7 := Finset.card_add_card_compl (marked e)
  rw [Fintype.card_fin] at h7
  omega

end OtherGraphs

/-! #### The effective action -/

section Main

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {b : Family ι (h+r) R}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ k : R)
  {ε : ℝ} (hε : 0 < ε) (L : ℝ) {N : ℕ} (hN : 3 ≤ N) (hc : 0 < r+s)
  (hp : ∀ i j a c, G.pair ((b.word i).label a) ((b.word j).label c) = 0)
  (hw : ∀ i, (-1 : ℂ) ^ degree G.odd (b.word i) = (-1) ^ (h+t+1))
  (hb : ∀ i, b.parity i = 0) (hk : ∀ i, Commute k (b.coeff i))

include hε hc hp hw hb in
/-- The words `e_m w` and `f_m`, if the bulk vertex is the first one. -/
theorem eval_first (i : b.Index) : Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1)
      ![.inl i, .inr ()]) =
        (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h0 : 0 ∉ marked ![Sum.inl (β := Unit) i, .inr ()] := by simp [marked]
  have h1 : 1 ∈ marked ![Sum.inl (β := Unit) i, .inr ()] := by simp [marked]
  unfold Finite.mixedTuple
  rw [dite_eq_left ⟨⟨1, h1⟩, ⟨0, Finset.mem_compl.mpr h0⟩⟩, map_sum]
  refine (sum_words (x := bulkWord κ (backgroundWord m (b.word i)))
    (y := defectWord ((singleSource ι κ h r m k).word ())) _ _ _ ℏ ε L _ _
      (funext fun v => by fin_cases v <;> rfl)
        (funext fun v => by fin_cases v; exacts [hb i, rfl]) _).trans ?_
  rw [singleSource_jet]
  exact sum_first φ ψ ℏ _ hε L _ _ (hw i) hc (hp i i) h0 h1

include hε hc hp hb hk in
/-- The words `f_m` and `e_m w`, if the bulk vertex is the second one. -/
theorem eval_second (i : b.Index) : Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1)
      ![.inr (), .inl i]) =
        (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h0 : 0 ∈ marked ![.inr (), Sum.inl (β := Unit) i] := by simp [marked]
  have h1 : 1 ∉ marked ![.inr (), Sum.inl (β := Unit) i] := by simp [marked]
  unfold Finite.mixedTuple
  rw [dite_eq_left ⟨⟨0, h0⟩, ⟨1, Finset.mem_compl.mpr h1⟩⟩, map_sum]
  refine (sum_words (x := defectWord ((singleSource ι κ h r m k).word ()))
    (y := bulkWord κ (backgroundWord m (b.word i))) _ _ _ ℏ ε L _ _
      (funext fun v => by fin_cases v <;> rfl)
        (funext fun v => by fin_cases v; exacts [rfl, hb i]) _).trans ?_
  rw [singleSource_jet, ← (hk i).eq]
  exact sum_second φ ψ ℏ _ hε L _ _ hc (hp i i) h0 h1

include hε hN hc hp hw hb hk in
/-- **The source on the defect turns the background into the propagator of the normal directions.**
Let the coupling of the bulk be `∑_i e_m w_i ⊗ x_i` and that of the defect `f_m ⊗ k`. No two letters
of the words `w_i` are paired, these words have the parity of `h+t+1`, the `x_i` are even, and `k`
commutes with them. If the components `e_m` and `f_m` of the test field `φ` are zero, the regulated
effective action between the scales `ε` and `L` is the sum of the integrals of
`σ P_[ε,L](x_N) w_i(φ)(x)`, times `x_i k`, with the sign `σ` of `sourceSign`. -/
theorem regulated_source (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0)
    (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) :
    Finite.regulated φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) N ε L =
      ∑ i, (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  let T (e : Fin 2 → (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index) :
      Response σ R := Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1) e)
  have h1 (e) (h1 : ¬((marked e).Nonempty ∧ (marked e)ᶜ.Nonempty)) : T e = 0 := by
    simp only [T]
    unfold Finite.mixedTuple
    rw [dite_eq_right h1, map_zero]
  have h2 (i j : b.Index) : T ![.inl i, .inl j] = 0 := h1 _ fun ⟨⟨v, hv⟩, _⟩ => by
    fin_cases v <;> exact Bool.false_ne_true (Finset.mem_filter.mp hv).2
  have h3 (i j : Unit) : T ![.inr i, .inr j] = 0 := h1 _ fun ⟨_, ⟨v, hv⟩⟩ => by
    refine Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
    fin_cases v <;> rfl
  let V (i : b.Index) : Response σ R :=
    (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k)
  -- the two orders of the vertices
  have h4 : ∑ e, T e = ∑ i, V i + ∑ i, V i := by
    refine ((finTwoArrowEquiv _).symm.sum_comp T).symm.trans ((Fintype.sum_prod_type _).trans
      ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_)))
    · refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ =>
        h2 i j) ?_).trans (zero_add _))
      exact (Fintype.sum_eq_single () fun u hu => absurd rfl hu).trans
        (eval_first φ ψ ℏ k hε L hc hp hw hb i)
    · refine (Fintype.sum_eq_single () fun u hu => absurd rfl hu).trans
        ((Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
          eval_second φ ψ ℏ k hε L hc hp hb hk i) (Finset.sum_eq_zero fun j _ => h3 () j)).trans
            (add_zero _)))
  rw [Finite.regulated_sum φ ψ ℏ _ _ hε L N, Finite.feynmanSum, bulk_graphs φ ℏ N hp he,
    defect_graphs φ ψ ℏ k N hf, zero_add, zero_add, Finite.mixedSum, map_sum,
    Finset.sum_eq_single 0 (fun n _ hn => ?_) fun hn => ?_]
  · rw [Finite.mixedOrder, map_smul, map_sum]
    refine (congrArg _ h4).trans ?_
    rw [← two_smul ℂ, smul_smul]
    norm_num [Nat.factorial]
    rfl
  · rw [Finite.mixedOrder, Finset.sum_eq_zero fun e _ => mixed_zero φ ψ ℏ k hp (by omega) e,
      smul_zero, map_zero]
  · exact absurd (Finset.mem_range.mpr (by omega)) hn

open Filter Topology in
include hN hc hp hw hb hk in
/-- **The effective action at the scale `L`** is the limit of these integrals for `ε → 0`, for every
linear map `p` to a topological vector space. -/
theorem tendsto_source (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0)
    (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) (hd : 0 < h+t) {W : Type} [AddCommGroup W]
    [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (p : Response σ R →ₗ[ℂ] W) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (∑ i, (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ
      (b.coeff i * k))) (𝓝[>] 0) (𝓝 (p (Finite.action φ ψ ℏ (backgroundFamily m b)
        (singleSource ι κ h r m k) N L))) := by
  refine (Finite.tendsto_regulated φ ψ ℏ _ _ p N hd hc hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [regulated_source φ ψ ℏ k hε L hN hc hp hw hb hk he hf]

include hε hN hc hp hw hb hk in
/-- **The source gives the background the value `σ k P_[ε,L]`.** Let the component `e_m` of the test
field `φ` have no parameters, and let it be the form `σ P_[ε,L](x_N)` at every position `x` in the
supports of all fields of one of the words `w_i`. Then the regulated effective action, with the
source `f_m ⊗ k` and for the test field without backgrounds and sources, is the value of the terms
`e_m w_i ⊗ x_i` at the test field `φ`, times `k`. -/
theorem regulated_source_field (he : ∀ j, φ.params (.inr (.inr (m, ∅))) j = ∅)
    (hE : ∀ i x, (∀ a, ∃ j, x 0 ∈ tsupport (φ.fn (.inl ((b.word i).label a)) j)) →
      φ.letterForm (.inr (.inr (m, ∅))) x = sourceSign h t r s • normalBackground h t ε L x) :
    Finite.regulated (φ.drop (·.isRight)) ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k)
      N ε L = ∑ i, φ.integrateWord (backgroundWord m (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h1 (c j) : (φ.drop (·.isRight)).fn (.inr c) j = 0 := φ.drop_fn (U := (·.isRight)) rfl j
  rw [regulated_source (φ.drop (·.isRight)) ψ ℏ k hε L hN hc hp hw hb hk (h1 _) (h1 _)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ _) ?_
  refine Eq.trans ?_ (φ.integrateWord_cons he (Sum.inl ∘ (b.word i).label) (b.word i).jet).symm
  rw [φ.integrateWith_congr (a := Sum.inl ∘ (b.word i).label) (hE i), φ.integrateWith_smul]
  exact congrArg _ (φ.integrateWith_drop _ (fun _ => Bool.false_ne_true) _)

end Main

end HTProof.Pairing.Defect.Intrinsic.Source
end
