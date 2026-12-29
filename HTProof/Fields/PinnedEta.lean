module

public import HTProof.Analysis.FormPullback
public import HTProof.Fields.IntrinsicWickExistence
public import HTProof.Fields.PinnedSupport

/-!
# The vector field at pinned couplings

Layer D, for statement D8 of `SPEC.md`, section 7, in particular for D1. A letter is unpaired if its
pairing with every letter is zero, and a presentation of a coupling is pinned if every word contains
an unpaired letter. If the couplings `g` and `δ` have pinned presentations, both components of the
vector field at `(g, δ)` have pinned presentations (`eta_pinned`).

The proof uses the anomaly at small scales. Let `d = h+r+(t+s)` and `p = h+t` be the dimensions of
the bulk and of the defect. As `L → 0` the anomaly tends to

  `(-1)^d ∫ bulkEta g + (-1)^p ∫ defectEta g δ`,

where `∫` is the integral of a local operator over the test fields `φ` and `ψ`
(`wickAnomaly_small`).

Now replace the components of the unpaired letters in `φ` and `ψ` by zero (`TestField.drop`). In a
graph with a nonzero product of pairings an unpaired letter is in no pair. So the test form contains
one of its components, and it is zero. Hence the anomaly of pinned couplings on the new test fields
vanishes at every scale (`wickAnomaly_drop`), and its limit is zero.

Take any presentations of the two components of the vector field. On the new test fields a word with
an unpaired letter has the integral zero, and any other word has the same integral as on `φ` and `ψ`
(`integrated_drop`). So the sum of the words without an unpaired letter integrates to zero over all
test fields. By F3 it is zero, and the other words still present the vector field.
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- The anomaly of a graph is zero if its test form is zero. -/
theorem TestIntegral.insertion_eq_zero {H T n m k : ℕ} (hd : 0 < H+T) (G : Graph (n+1) (m+1))
    (hg : G.Connected) {a : TestForm (n+1) H T} (ha : IsTestData a)
    (q : Fin k → Fin (m+1) × Fin H) (hz : a = 0) {L : ℝ} (hL : 0 < L) :
    (TestIntegral.edges G hg a ha q).insertion L = 0 := by
  subst hz
  have h1 : G.wD (0 : TestForm (n+1) H T) q = 0 := by
    funext t
    simp [Graph.wD, Graph.testForm, fibreIntegral, Grassmann.integral]
  rw [TestIntegral.insertion_split hd _ hL]
  simp [TestIntegral.upperSum, TestIntegral.kinetic, Form.d_eq_zero, Graph.upperFace, Graph.WL, h1]

/-- The anomaly of a graph with a defect is zero if its test form is zero. -/
theorem Graph.Defect.Intrinsic.Diagram.anomaly_eq_zero {h t r s : ℕ} (d : Diagram h t r s)
    (hz : d.a = 0) (L : ℝ) : d.anomaly L = 0 := by
  have h1 (K) : Graph.Defect.Intrinsic.density d.D d.G d.E h t r s d.q
      (0 : TestForm d.n (h+r) (t+s)) K = 0 := by
    funext z
    simp [Graph.Defect.Intrinsic.density]
  simp [Diagram.anomaly, Diagram.upperDensity, Diagram.kinetic, hz, Form.d_eq_zero, h1,
    Graph.Defect.face, Graph.Defect.value, Graph.Defect.integratePos]

namespace Pairing

open Operator TensorProduct Operator.PairingData Operator.JetWord Koszul Filter Topology
open Graph.Defect.Intrinsic (Diagram Series)
open IntegralSum (value value_single)
open Complex (I)
open scoped Classical

namespace TestField

variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {H T k n : ℕ}
  (φ : TestField odd H T σ J) (U : ι → Prop)

/-- The test field with the components of the letters in `U` replaced by zero. -/
def drop : TestField odd H T σ J where
  fn i j := if U i then 0 else φ.fn i j
  smooth i j := by split; exacts [contDiff_const, φ.smooth i j]
  compact i j := by split; exacts [HasCompactSupport.zero, φ.compact i j]
  forms := φ.forms
  params := φ.params
  parity i j hn := φ.parity i j fun h => hn (by rw [h, ite_self])

variable {U} in
/-- The components of the letters in `U` are zero. -/
theorem drop_fn {i : ι} (hi : U i) (j : J) : (φ.drop U).fn i j = 0 := ite_eq_left hi

/-- The test form is zero if a component of one of the letters is zero. -/
theorem remainderForm_eq_zero (a : Fin k → ι) (j : Fin k → J) {i : Fin k}
    (hi : φ.fn (a i) (j i) = 0) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    φ.remainderForm a j ρ l = 0 := by
  have h1 : φ.remainderForm a j ρ l = partialJet ρ l (φ.separated a j) := rfl
  have h2 (K) : Form.coeff K (0 : Form (Fin k → Space H T) (PosDir k H T)) = fun _ => 0 :=
    funext fun _ => map_zero _
  rw [h1, φ.separated_zero a j i hi]
  funext x
  refine Finset.sum_eq_zero fun K _ => ?_
  rw [h2, positionWord_zero .rfl, zero_smul]

/-- A word with a letter in `U` has the integral zero, and the other words keep their integrals. -/
theorem integrateWord_drop [Fintype σ] [Fintype J] (x : JetWord ι H) :
    (φ.drop U).integrateWord x = if ∃ i, U (x.label i) then 0 else φ.integrateWord x := by
  split_ifs with hx
  · obtain ⟨i, hi⟩ := hx
    have h1 := vertexIntegral_scale 0 (0 : TestForm 1 H T)
    rw [zero_smul, zero_mul] at h1
    refine Finset.sum_eq_zero fun p _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [(φ.drop U).remainderForm_eq_zero x.label j (φ.drop_fn hi (j i)), h1, zero_smul]
  · have h1 (i j) : (φ.drop U).fn (x.label i) j = φ.fn (x.label i) j :=
      ite_eq_right fun hi => hx ⟨i, hi⟩
    simp only [integrateWord, remainderForm, h1]
    rfl

end TestField

namespace Operator.PairingData

variable {ν σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {H T : ℕ}
  {P : Parameters R} (F : PairingData ν H T) (φ : TestField F.odd H T σ J) (f : F.SpaceAt P (H+T))
  (hF : F.fields.Compatible) (hH : 0 < H+T) {L : ℝ}

/-- A term has no anomaly if it has a letter without pairings and without test functions. -/
theorem insertion_connectedTerm {n : ℕ} (h : R) (x : Fin (n+1) → JetWord ν H) (t : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) {i} (hu : Unpaired F (labels x i))
    (hi : ∀ j, φ.fn (labels x i) j = 0) (hH : 0 < H+T) (hL : 0 < L) :
    value (TestIntegral.insertion L) (F.connectedTerm φ h x t c p) = 0 := by
  have hv {m k : ℕ} (a : Fin k → ν) (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (b : R)
      (hk : 0 < k) (hg : B.Connected) (Q : EdgeJets m (Fin k) H) {i} (hi : ∀ j, φ.fn (a i) j = 0) :
      value (TestIntegral.insertion L) (φ.edgePolynomial a w B b hk hg Q) = 0 := by
    induction Q using MvPolynomial.induction_on' with
    | add P Q hp hq => rw [map_add, map_add, hp, hq, zero_add]
    | monomial p c =>
      rw [TestField.edgePolynomial_monomial, map_smul]
      refine smul_eq_zero_of_right _ ?_
      cases m with
      | zero => exact map_zero _
      | succ m =>
        simp only [TestField.edgeWord, map_sum, value_single]
        exact Finset.sum_eq_zero fun j _ => smul_eq_zero_of_left (TestIntegral.insertion_eq_zero hH
          B hg _ _ (φ.remainderForm_eq_zero a j (hi (j i)) _ _) hL) _
  unfold connectedTerm
  split_ifs with hp
  · rw [map_smul]
    by_cases hw : wickFactor (oddPlaces F.odd (labels x)) (F.fields.coeff (labels x)) p = 0
    · rw [hw, zero_smul]
    obtain ⟨u, rfl⟩ := exists_freeLabel p (Unpaired.coeff_eq_zero hu) hw
    exact smul_eq_zero_of_right _ (hv _ _ _ _ _ _ _ (i := u) hi)
  · exact map_zero _

variable {f} in
/-- The anomaly of a theory without a defect vanishes on the test field without the components of
`U`, if the letters in `U` are unpaired and every word of the coupling has a letter in `U`. -/
theorem wickDefect_drop (X : Defect.Presentation F P (H+T) f) {U : ν → Prop}
    (hU : ∀ a, U a → Unpaired F a) (hX : ∀ b, ∃ i, U ((X.word b).label i)) (hL : 0 < L) :
    F.wickDefect (φ.drop U) P f hF hH L = 0 := by
  rw [F.wickDefect_eq _ P f hF hH X.word X.parity X.coeff P.nil X.degree_eq X.mem X.homogeneous
    X.presents hL]
  refine LinearMap.mem_ker.mp (Submodule.add_mem _ (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun b _ => ?_)) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)))
  · simp [TestField.vertexTerm, TestField.vertexWord, value_single, TestIntegral.insertion]
  · obtain ⟨i, hi⟩ := hX (e 0)
    have h2 : labels (X.word ∘ e) (place (X.word ∘ e) 0 i) = (X.word (e 0)).label i :=
      labels_place (X.word ∘ e) 0 i
    rw [← h2] at hi
    exact F.insertion_connectedTerm _ P.hbar _ _ _ p (hU _ hi) (φ.drop_fn hi) hH hL

variable (p : Module.Dual ℂ (Response σ R))

/-- The anomaly of a theory without a defect at small scales, for the sums without the signs of
Wick's theorem. -/
theorem quantumDefect_small : Tendsto (fun L => p (F.quantumDefect φ P f hF hH L)) (𝓝[>] 0)
    (𝓝 (p ((F.integratedClass φ).rTensor R (F.eta hH hF P f).val))) := by
  obtain ⟨X⟩ := Defect.presentation_exists F P _ f
  rw [F.eta_eq hH hF P f X.word X.parity X.coeff P.nil X.degree_eq X.mem X.homogeneous X.presents,
    ← F.present_eta hH P.hbar X.word X.parity X.coeff P.bound, F.interaction_present]
  refine (F.tendsto_defect_eta φ P.hbar X.word X.parity X.coeff P.bound hH p).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  dsimp only
  rw [F.quantumDefect_eq φ P f hF hH L hL X.word X.parity X.coeff X.degree_eq X.mem X.homogeneous
    X.presents P.nil]

open Defect.Intrinsic (masterCoeff defectFactor defectFactor_pow square_root wickDefect_split) in
/-- The anomaly of a theory without a defect at small scales. It is a combination of the anomalies
of two theories with rescaled pairings, whose vector fields are multiples of one vector field. -/
theorem wickDefect_small : Tendsto (fun L => p (F.wickDefect φ P f hF hH L)) (𝓝[>] 0)
    (𝓝 (p ((-1 : ℂ)^(H+T) • (F.integratedClass φ).rTensor R
      (F.eta hH hF (P.withLoop (loopSign (H+T))) f).val))) := by
  let z := (F.integratedClass φ).rTensor R (F.eta hH hF (P.withLoop (loopSign (H+T))) f).val
  have h1 (c : ℂ) (h2 : c = I ∨ c = -I) :
      Tendsto (fun L => p ((F.scale (defectFactor H T c)).quantumDefect φ P f
        (F.scale_compatible _ hF) hH L)) (𝓝[>] 0) (𝓝 (defectFactor H T c • p z)) := by
    have h3 := (F.scale (defectFactor H T c)).quantumDefect_small φ f (F.scale_compatible _ hF) hH p
    rw [F.eta_scale _ hH hF P f, defectFactor_pow H T (square_root h2), map_smul, map_smul] at h3
    exact h3
  have hs : masterCoeff H T I * defectFactor H T I + masterCoeff H T (-I) * defectFactor H T (-I) =
      (-1) ^ (H+T) := by
    unfold masterCoeff defectFactor
    split_ifs with hp
    · linear_combination -Complex.I_sq - hp.neg_one_pow (α := ℂ)
    · linear_combination -(Nat.not_even_iff_odd.mp hp).neg_one_pow (α := ℂ)
  have h4 := ((h1 I (.inl rfl)).const_smul (masterCoeff H T I)).add
    ((h1 (-I) (.inr rfl)).const_smul (masterCoeff H T (-I)))
  rw [smul_smul, smul_smul, ← add_smul, hs, ← map_smul] at h4
  exact h4.congr fun L => by rw [wickDefect_split, map_add, map_smul, map_smul]

end Operator.PairingData

namespace Defect

section Words

variable {ν R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R}
  {F : PairingData ν H T} {f : F.SpaceAt P d} (X : Presentation F P d f) (U : ν → Prop)

/-- The word contains a letter in `U`. -/
def Meets (x : JetWord ν H) : Prop := ∃ i, U (x.label i)

/-- The sum of the words without letters in `U`. -/
def Presentation.others : In F.odd H ⊗[ℂ] R :=
  F.present (fun i : {i // ¬Meets U (X.word i)} => X.word i) (fun i => X.coeff i)

/-- The words with a letter in `U`, if the other words add up to zero. -/
def Presentation.select (h0 : X.others U = 0) : Presentation F P d f where
  Index := {i // Meets U (X.word i)}
  finite := inferInstance
  word i := X.word i
  parity i := X.parity i
  coeff i := X.coeff i
  degree_eq i := X.degree_eq i
  mem i := X.mem i
  homogeneous i := X.homogeneous i
  presents := by
    have h1 := Fintype.sum_subtype_add_sum_subtype (fun i => Meets U (X.word i)) fun i =>
      F.realizeClass (X.word i).label (jetClass _ _ (tensorJets (X.word i).jet)) ⊗ₜ[ℂ] X.coeff i
    exact ((add_zero _).symm.trans (congrArg (_ + ·) h0.symm)).trans (h1.trans X.presents)

/-- The integral over the test field without the components of `U` is the integral of the words
without letters in `U`. -/
theorem integrated_drop {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField F.odd H T σ J) : (F.integratedClass (φ.drop U)).rTensor R f.val =
      (F.integratedClass φ).rTensor R (X.others U) := by
  rw [← X.presents, Presentation.others, F.interaction_present, F.interaction_present,
    PairingData.interaction, ← Fintype.sum_subtype_add_sum_subtype fun i => Meets U (X.word i)]
  have h1 (i : {i // Meets U (X.word i)}) : (φ.drop U).integrateWord (X.word i) = 0 :=
    (φ.integrateWord_drop U _).trans (ite_eq_left i.2)
  have h2 (i : {i // ¬Meets U (X.word i)}) :
      (φ.drop U).integrateWord (X.word i) = φ.integrateWord (X.word i) :=
    (φ.integrateWord_drop U _).trans (ite_eq_right i.2)
  simp only [h1, h2, zero_tmul, Finset.sum_const_zero, zero_add]
  rfl

end Words

namespace Intrinsic

section Fields

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- The test field on the defect for the test fields without the components of unpaired letters. -/
theorem test_drop : test G.odd A (φ.drop (Unpaired G)) (ψ.drop (Unpaired A)) =
    (test G.odd A φ ψ).drop (UnpairedLine G A) := by
  refine (TestField.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_, rfl, rfl⟩
  funext a j
  rcases a with ⟨i, b⟩ | i
  · by_cases hi : Unpaired G i
    · simp only [Sum.elim_inl, restrict, TestField.drop, UnpairedLine, hi, ite_true]
      exact ite_eq_right_iff.mpr fun _ => Normal.trace_zero _
    · simp only [test, Sum.elim_inl, restrict, TestField.drop, UnpairedLine, hi, ite_false]
  · rfl

/-- In the graphs with both kinds of vertices the components of an unpaired letter are zero, if this
holds for the test fields of the bulk and of the defect. -/
theorem ambient_drop {a : ι ⊕ κ} (ha : Sum.elim (Unpaired G) (Unpaired A) a) (j : J) :
    (ambientTest G A (φ.drop (Unpaired G)) (ψ.drop (Unpaired A))).fn a j = 0 := by
  rcases a with i | i
  · exact φ.drop_fn ha j
  · have h1 : (ψ.drop (Unpaired A)).fn i j = 0 := ψ.drop_fn ha j
    funext x
    simp [ambientTest, h1, Normal.extend, Normal.term]

end Fields

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ}

/-- A term with a defect has no anomaly if it has a letter without pairings and without test
functions. -/
theorem anomaly_term {n : ℕ} (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) {i}
    (hp : Sum.elim (Unpaired G) (Unpaired A) (JetWord.labels x i))
    (hi : ∀ j, φ.fn (JetWord.labels x i) j = 0) (L : ℝ) :
    Series.anomaly (term D hm hu G A φ χ ℏ x u c p) L = 0 := by
  have hv {m k : ℕ} (a : Fin k → ι ⊕ κ) (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m)
      (hg : B.Connected) (hk : 0 < k) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
      (Q : EdgeJets m (Fin k) (h+r)) {i} (hi : ∀ j, φ.fn (a i) j = 0) :
      Series.anomaly (polynomial φ D hm hu a w b B hg hk E he Q) L = 0 := by
    simp only [Series.anomaly, polynomial, map_sum, map_smul]
    refine Finset.sum_eq_zero fun q _ => smul_eq_zero_of_right _ ?_
    cases m with
    | zero => exact map_zero _
    | succ m =>
      simp only [edgeWord, map_sum, Series.eval, Finsupp.lsum_single, LinearMap.smul_apply]
      exact Finset.sum_eq_zero fun j _ => smul_eq_zero_of_left (Diagram.anomaly_eq_zero _
        (φ.remainderForm_eq_zero a j (hi (j i)) _ _) L) _
  unfold term
  split_ifs with hc
  · dsimp only
    rw [Series.anomaly, map_smul, mul_smul]
    by_cases hw : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (JetWord.labels x))
        (pair G A D (JetWord.owner x) (JetWord.labels x)) p = 0
    · rw [hw, zero_smul, smul_zero]
    obtain ⟨v, rfl⟩ := exists_freeLabel p (pair_eq_zero G A D _ hp) hw
    exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (hv _ _ _ _ _ _ _ _ _ (i := v) hi))
  · exact map_zero _

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  {B : Presentation G P (h+r+(t+s)) g} {Y : Presentation (theory G.odd A r) P (h+t) δ}

/-- **The anomaly of pinned couplings vanishes** on test fields without components of the unpaired
letters. -/
theorem wickAnomaly_drop (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (hB : Pinned B) (hY : PinnedLine Y) {L : ℝ} (hL : 0 < L) :
    wickAnomaly (φ.drop (Unpaired G)) (ψ.drop (Unpaired A)) B Y hG hA hd hc L = 0 := by
  have h1 := G.wickDefect_drop φ hG (dim_pos hc) B (fun _ => id) hB hL
  have h2 := (theory G.odd A r).wickDefect_drop (test G.odd A φ ψ) (compatible G.odd A hA r) hd Y
    (fun _ => UnpairedLine.unpaired) hY hL
  have h3 : (expansion (φ.drop (Unpaired G)) (ψ.drop (Unpaired A)) B Y (masterOrientation h t r s)
      P.bound).anomaly L = 0 := by
    refine LinearMap.mem_ker.mp (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun e _ => ?_))
    unfold tuple
    split_ifs
    · refine Submodule.sum_mem _ fun p _ => ?_
      obtain ⟨i, hi⟩ := mixed_unpaired hB hY (e 0)
      have h4 := labels_place (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e) 0 i
      exact anomaly_term _ _ _ G A _ _ _ _ _ _ p (h4 ▸ hi) (h4 ▸ ambient_drop φ ψ hi) L
    · exact Submodule.zero_mem _
  rw [wickAnomaly, h1, test_drop, h2, h3, add_zero, add_zero]

/-- **The anomaly at small scales** is the integral of the vector field, with the signs of the two
dimensions. -/
theorem wickAnomaly_small (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (theory G.odd A r) P (h+t) δ) (p : Module.Dual ℂ (Response σ R)) :
    Tendsto (fun L => p (wickAnomaly φ ψ B Y hG hA hd hc L)) (𝓝[>] 0)
      (𝓝 (p ((-1 : ℂ)^(h+r+(t+s)) • (G.integratedClass φ).rTensor R
          (bulkEta hG (dim_pos hc) g).val +
        (-1 : ℂ)^(h+t) • (integral G.odd A φ ψ).rTensor R (defectEta hA hd hc g δ).val))) := by
  have h1 := G.wickDefect_small φ g hG (dim_pos hc) p
  have h2 := (theory G.odd A r).wickDefect_small (test G.odd A φ ψ) δ (compatible G.odd A hA r) hd p
  have h3 := (expansion φ ψ B Y (masterOrientation h t r s) P.bound).collapse p hc
  have h4 : (expansion φ ψ B Y (masterOrientation h t r s) P.bound).collision = _ :=
    obstruction_eta φ ψ B Y (masterOrientation h t r s) hc
  have h5 : (integral G.odd A φ ψ).rTensor R (defectEtaOf B Y hA hd hc).val = _ :=
    (map_add _ _ _).trans (congrArg (_ + ·) (map_smul _ _ _))
  rw [h4] at h3
  rw [defectEta_eq hA hd hc B Y, h5, smul_add, smul_smul, negOne_sq, one_smul, ← add_assoc, map_add,
    map_add]
  exact ((h1.add h2).add h3).congr fun L => by rw [wickAnomaly, map_add, map_add]

/-- **The vector field at pinned couplings** has pinned presentations. -/
theorem eta_pinned (hB : Pinned B) (hY : PinnedLine Y) :
    (∃ Z : Presentation G P (h+r+(t+s)+1) (bulkEta hG (dim_pos hc) g), Pinned Z) ∧
      ∃ W : Presentation (theory G.odd A r) P (h+t+1) (defectEta hA hd hc g δ),
        PinnedLine (G := G) (A := A) W := by
  obtain ⟨Z⟩ := presentation_exists G P _ (bulkEta hG (dim_pos hc) g)
  obtain ⟨W⟩ := presentation_exists (theory G.odd A r) P _ (defectEta hA hd hc g δ)
  have h0 {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
      (G.integratedClass φ).rTensor R ((-1 : ℂ)^(h+r+(t+s)) • Z.others (Unpaired G)) +
        (integral G.odd A φ ψ).rTensor R ((-1 : ℂ)^(h+t) • W.others (UnpairedLine G A)) = 0 := by
    by_contra hn
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    have h1 := wickAnomaly_small hG hA hd hc (φ.drop (Unpaired G)) (ψ.drop (Unpaired A)) B Y p
    rw [integral, test_drop, integrated_drop Z, integrated_drop W, ← map_smul, ← map_smul] at h1
    refine hp (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with L hL
    rw [wickAnomaly_drop hG hA hd hc φ ψ hB hY hL, map_zero]
  obtain ⟨h1, h2⟩ := (sum_eq_zero_iff G A hc _ _).mp fun φ ψ => h0 φ ψ
  have hs (j : ℕ) : (-1 : ℂ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨⟨Z.select _ ((smul_eq_zero.mp h1).resolve_left (hs _)), fun i => i.2⟩,
    ⟨W.select _ ((smul_eq_zero.mp h2).resolve_left (hs _)), fun i => i.2⟩⟩

end Intrinsic
end Defect
end Pairing
end HTProof
end
