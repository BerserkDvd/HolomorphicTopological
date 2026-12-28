module

public import HTProof.Universal.Wall.FormValues
public import HTProof.Universal.Wall.LocalLimit
public import HTProof.Universal.AmplitudeSum
public import HTProof.Universal.FaceMajorants
public import HTProof.Universal.HeatFaceIntegrand

/-!
# The values of graphs as linear functions of the test form

Layer U, for statement D13 of `SPEC.md`. A `GraphFunction` is a number for every graph with `n`
vertices, with some edges marked as edges on the wall, with holomorphic derivatives on the edges and
with a test form. Examples are the value and the anomaly of a graph. For graphs without vertices on
the wall a function `f` of the diagrams of the library, times a sign for every number of edges, is
such a function (`TestIntegral.graphFunction`).

The value and the anomaly are linear in the test form (`TestIntegral.effective_linear`,
`TestIntegral.insertion_linear`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory
open scoped Classical

variable {n m k H T : ℕ}

/-- A graph is given by the sources and the targets of its edges. -/
theorem Graph.ext_edges {G G' : Graph n m} (h1 : G.src = G'.src) (h2 : G.tgt = G'.tgt) :
    G = G' := by
  cases G
  cases G'
  cases h1
  cases h2
  rfl

/-- A graph without edges is not connected if it has two vertices. -/
theorem Graph.not_connected (G : Graph n 0) {v w : Fin n} (h : v ≠ w) : ¬G.Connected := by
  intro hG
  rcases Relation.ReflTransGen.cases_head (hG v w) with h1 | ⟨_, ⟨e, _⟩, _⟩
  exacts [h h1, e.elim0]

/-- **A function of the graphs** with `n` vertices. Its arguments are the number of the edges, their
sources and targets, the set of the edges on the wall, the list of the holomorphic derivatives on
the edges, and the test form. -/
abbrev GraphFunction (n H T : ℕ) := ∀ m : ℕ, (Fin m → Fin n) → (Fin m → Fin n) → Finset (Fin m) →
  List (Fin m × Fin H) → TestForm n H T → ℂ

/-- The function is linear in the test form. -/
def GraphFunction.Linear (V : GraphFunction n H T) : Prop :=
  ∀ m s r E q {ι : Type} (S : Finset ι) (c : ι → ℂ) (a : ι → TestForm n H T),
    (∀ i, IsTestData (a i)) → IsTestData (∑ i ∈ S, c i • a i) →
      V m s r E q (∑ i ∈ S, c i • a i) = ∑ i ∈ S, c i * V m s r E q (a i)

theorem GraphFunction.Linear.zero {V : GraphFunction n H T} (hV : V.Linear) {m s r E q}
    {b : TestForm n H T} (hb : IsTestData b) (h : b = 0) : V m s r E q b = 0 := by
  subst h
  simpa using hV m s r E q (∅ : Finset Empty) (fun _ => 0) (fun i => i.elim) (fun i => i.elim)
    (by simpa using hb)

theorem IsTestData.const_smul {b : TestForm n H T} (hb : IsTestData b) (c : ℂ) :
    IsTestData (c • b) := Graph.test_weight hb (BoundedDerivs.const c).enveloped

theorem GraphFunction.Linear.smul {V : GraphFunction n H T} (hV : V.Linear) {m s r E q}
    {b : TestForm n H T} (hb : IsTestData b) (c : ℂ) :
    V m s r E q (c • b) = c * V m s r E q b := by
  have h1 := hV m s r E q Finset.univ (fun _ : Unit => c) (fun _ => b) (fun _ => hb)
    (by rw [Fintype.sum_unique]; exact hb.const_smul c)
  rwa [Fintype.sum_unique, Fintype.sum_unique] at h1

/-- Two functions of graphs agree on the smooth test forms with compact support. -/
def GraphFunction.Agree (V W : GraphFunction n H T) : Prop :=
  ∀ m s r E q {b}, IsTestData b → V m s r E q b = W m s r E q b

theorem GraphFunction.Linear.congr {V W : GraphFunction n H T} (hV : V.Linear) (h : V.Agree W) :
    W.Linear := fun m s r E q ι S c a ha hb => by
  rw [← h m s r E q hb, hV m s r E q S c a ha hb]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h m s r E q (ha i))

/-! ### Linearity of the integrals -/

/-- The value of a graph is linear in the test form. -/
theorem Graph.WL_linear (G : Graph n (m+1)) (hg : G.Connected) (hd : 0 < H+T)
    (q : Fin k → Fin (m+1) × Fin H) {L : ℝ} (hL : 0 < L) {ι : Type} (S : Finset ι) (c : ι → ℂ)
    (a : ι → TestForm n H T) (ha : ∀ i, IsTestData (a i)) :
    G.WL (∑ i ∈ S, c i • a i) q L = ∑ i ∈ S, c i * G.WL (a i) q L := by
  rw [Decay.WL_finsetSum G S (fun i => c i • a i) (fun i _ => (hg.decay (ha i)).smul (c i)) q hd hL]
  simp only [WL_smul_test]

/-- The integral over an upper face is linear in the test form. -/
theorem Graph.upperFace_linear (G : Graph n (m+1)) (hg : G.Connected) (hd : 0 < H+T)
    (q : Fin k → Fin (m+1) × Fin H) (e : Fin (m+1)) {L : ℝ} (hL : 0 < L) {ι : Type}
    (S : Finset ι) (c : ι → ℂ) (a : ι → TestForm n H T) (ha : ∀ i, IsTestData (a i)) :
    G.upperFace (∑ i ∈ S, c i • a i) q L e = ∑ i ∈ S, c i * G.upperFace (a i) q L e := by
  simp only [Graph.upperFace, ← integral_const_mul]
  refine Eq.trans ?_ (integral_finsetSum S fun i _ =>
    (Decay.rectFace_upper_integrable G q (hg.decay (ha i)) hd e hL).const_mul (c i))
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t ht => ?_
  have h1 := insertNth_pos e hL fun j => (ht j (Set.mem_univ j)).1
  simp only [markedHeatPosition_coefficient, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ =>
    (Decay.markedHeatPosition_integrable G (a i) q e _ (hg.decay (ha i)) h1).const_mul (c i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [markedHeatPosition, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, mul_left_comm (c _)]

/-- The differential of a linear combination of smooth forms. -/
theorem Form.d_linear {ι : Type} (S : Finset ι) (c : ι → ℂ) (a : ι → TestForm n H T)
    (ha : ∀ i, IsTestData (a i)) : Form.d (posFrame n H T) (∑ i ∈ S, c i • a i) =
      ∑ i ∈ S, c i • Form.d (posFrame n H T) (a i) := by
  have h1 (i : ι) (x : Fin n → Space H T) : Form.DiffAt (a i) x :=
    fun I => ((ha i).1 I).differentiable (by simp) x
  have h2 (j : PosDir n H T) (x : Fin n → Space H T) :
      Form.mapCoeff ((posFrame n H T).deriv j) (∑ i ∈ S, c i • a i) x =
        ∑ i ∈ S, c i • Form.mapCoeff ((posFrame n H T).deriv j) (a i) x := by
    rw [show ∑ i ∈ S, c i • a i = fun y => ∑ i ∈ S, (c i • LinearMap.id :
      Grassmann (PosDir n H T) →ₗ[ℂ] Grassmann (PosDir n H T)) (a i y) from
        funext fun y => Finset.sum_apply y S _,
      Form.mapCoeff_deriv_sum _ _ _ _ fun i _ => Form.diffAt_linear _ (h1 i x)]
    exact Finset.sum_congr rfl fun i _ => Form.mapCoeff_deriv_linear _ _ _ (h1 i x)
  funext x
  simp only [Form.d, Form.dOn, h2, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.smul_sum,
    mul_smul_comm]
  exact Finset.sum_comm

/-! ### Graphs without vertices on the wall -/

namespace TestIntegral

/-- **The function `f` of the diagrams of the library as a function of graphs**, where `w m` is the
sign of a graph with `m` edges. It is zero for the graphs which are not connected or have edges on
the wall. A connected graph without edges has one vertex. -/
def graphFunction (w : ℕ → ℂ) (f : TestIntegral H T → ℂ) : ∀ {n : ℕ}, GraphFunction (n+1) H T
  | 0, 0, _, _, _, _, b => if hb : IsTestData b then w 0 * f (.vertex b hb) else 0
  | _+1, 0, _, _, _, _, _ => 0
  | _, m+1, s, r, E, q, b =>
    if h : (∃ hne : ∀ e, s e ≠ r e, (⟨s, r, hne⟩ : Graph _ (m+1)).Connected ∧ E = ∅) ∧
        IsTestData b then
      w (m+1) * f (.edges ⟨s, r, h.1.choose⟩ h.1.choose_spec.1 b h.2 q.get) else 0

theorem graphFunction_edges (w : ℕ → ℂ) (f : TestIntegral H T → ℂ) {G : Graph (n+1) (m+1)}
    (hg : G.Connected) {b : TestForm (n+1) H T} (hb : IsTestData b) (q : List (Fin (m+1) × Fin H)) :
    graphFunction w f (m+1) G.src G.tgt ∅ q b = w (m+1) * f (.edges G hg b hb q.get) := by
  rw [graphFunction, dite_eq_left ⟨⟨G.src_ne_tgt, hg, rfl⟩, hb⟩]

theorem graphFunction_zero {w : ℕ → ℂ} {f : TestIntegral H T → ℂ} {G : Graph (n+1) m}
    (hg : ¬G.Connected) (E q b) : graphFunction w f m G.src G.tgt E q b = 0 := by
  cases m with
  | zero =>
    cases n with
    | zero => exact (hg fun v v' => Subsingleton.elim (α := Fin 1) v v' ▸ .refl).elim
    | succ n => rfl
  | succ m =>
    rw [graphFunction, dite_eq_right]
    exact fun ⟨⟨_, h, _⟩, _⟩ => hg h

/-- The function `f` of the diagrams is linear in the test form. -/
structure IsLinear (f : TestIntegral H T → ℂ) : Prop where
  vertex : ∀ {ι : Type} (S : Finset ι) (c : ι → ℂ) (a : ι → TestForm 1 H T)
    (ha : ∀ i, IsTestData (a i)) (hb : IsTestData (∑ i ∈ S, c i • a i)),
      f (.vertex _ hb) = ∑ i ∈ S, c i * f (.vertex _ (ha i))
  edges : ∀ {n m k : ℕ} (G : Graph (n+1) (m+1)) (hg : G.Connected) (q : Fin k → Fin (m+1) × Fin H)
    {ι : Type} (S : Finset ι) (c : ι → ℂ) (a : ι → TestForm (n+1) H T)
    (ha : ∀ i, IsTestData (a i)) (hb : IsTestData (∑ i ∈ S, c i • a i)),
      f (.edges G hg _ hb q) = ∑ i ∈ S, c i * f (.edges G hg _ (ha i) q)

theorem IsLinear.graphFunction {w : ℕ → ℂ} {f : TestIntegral H T → ℂ} (hf : IsLinear f) :
    (graphFunction w f : GraphFunction (n+1) H T).Linear := by
  intro m s r E q ι S c a ha hb
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp only [TestIntegral.graphFunction, hb, ha, dite_true, hf.vertex S c a ha hb,
        Finset.mul_sum, mul_left_comm (w 0)]
    | succ n => exact (Finset.sum_eq_zero fun i _ => mul_zero (c i)).symm
  | succ m =>
    by_cases h : ∃ hne : ∀ e, s e ≠ r e, (⟨s, r, hne⟩ : Graph (n+1) (m+1)).Connected ∧ E = ∅
    · simp only [TestIntegral.graphFunction, h, hb, ha, and_self, dite_true,
        hf.edges _ h.choose_spec.1 q.get S c a ha hb, Finset.mul_sum, mul_left_comm (w _)]
    · simp only [TestIntegral.graphFunction, h, false_and, dite_false, mul_zero,
        Finset.sum_const_zero]

variable (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
include hd hL

/-- **The value is linear in the test form.** -/
theorem effective_linear : IsLinear (effective L : TestIntegral H T → ℂ) where
  vertex S c a ha hb := by
    change vertexIntegral _ = ∑ i ∈ S, c i * vertexIntegral (a i)
    unfold vertexIntegral
    simp only [← integral_const_mul]
    rw [← integral_finsetSum S fun i _ => (vertex_integrable (ha i)).const_mul (c i)]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [vertexDensity, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul])
  edges G hg q := fun S c a ha _ => G.WL_linear hg hd q hL S c a ha

theorem insertion_edges (G : Graph (n+1) (m+1)) (hg : G.Connected) {a : TestForm (n+1) H T}
    (ha : IsTestData a) (q : Fin k → Fin (m+1) × Fin H) :
    (edges G hg a ha q).insertion L = (∑ e, G.upperFace a q L e) -
      (-1 : ℂ) ^ ((H+T)*(n+1)) * G.WL (Form.d (posFrame (n+1) H T) a) q L :=
  (G.ward_insertion hg hd ha q hL).symm

/-- **The anomaly is linear in the test form.** -/
theorem insertion_linear : IsLinear (insertion L : TestIntegral H T → ℂ) where
  vertex S c a ha hb := (Finset.sum_eq_zero fun i _ => mul_zero (c i)).symm
  edges G hg q := fun S c a ha hb => by
    simp only [insertion_edges hd hL]
    rw [Form.d_linear S c a ha, G.WL_linear hg hd q hL S c _ fun i => (ha i).d]
    simp only [G.upperFace_linear hg hd q _ hL S c a ha, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm (c _)]
    rw [Finset.sum_comm]

end TestIntegral

end HTProof
end
