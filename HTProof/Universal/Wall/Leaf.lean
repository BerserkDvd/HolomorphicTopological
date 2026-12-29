module

public import HTProof.Universal.Wall.FormValues
public import HTProof.Analysis.FormPullback
public import HTProof.Analysis.JumpFunction
public import HTProof.Universal.GraphPartialJet

/-!
# A leaf on the wall

Layer U, for statement D13 of `SPEC.md`. A *leaf* is a vertex on the wall with a single edge, to a
vertex `v` of a graph `G`. The graph with the leaf, `G.withLeaf v`, gets the new vertex as its first
vertex and the new edge as its first edge. Its vertices on the wall are `leafMarks D`, its edges of
the fields on the wall are `leafEdges E`, and `leafWords l q` are its derivatives, with the
derivatives `l` on the new edge. The test form `leafForm a` does not depend on the position of the
new vertex. It is test data if `a` is (`leafForm_test`), and its differential is that of `a`
(`d_leafForm`).

Integrated over the wall and over the time of its edge, up to `L`, the leaf gives the function
`jump L u = ½ sign u - ½ erf(u/√L)` of the height `u` of `v` (`LeafTheorems.lean`,
`LeafAnomaly.lean`). For `k v` leaves at each vertex `v` the test form is multiplied by the powers
`k v` of these functions (`jumpMap`). In its differential the jumps at the wall are left out
(`jumpDifferential`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory
open scoped Classical

/-! ### The functions of the leaves -/

section Functions
variable {h t : ℕ}

/-- The test form times the functions of `k v` leaves at each vertex `v`. -/
def jumpMap (L : ℝ) (k : ℕ → ℕ) : FormMap (h+0) (t+1) :=
  weightMap fun v x => ((jump L (height x) : ℂ))^k v

/-- The differential of the test form times the functions of the leaves. The jumps at the wall are
not differentiated. -/
def jumpDifferential (L : ℝ) (k : ℕ → ℕ) : FormMap (h+0) (t+1) :=
  weightDifferential (fun v x => ((jump L (height x) : ℂ))^k v) fun v x i =>
    if i = toLex (.inr (Fin.last t)) then
      k v * ((jump L (height x) : ℂ))^(k v - 1) * (jumpSlope L (height x) : ℂ) else 0

end Functions

/-- One more leaf at the vertex `v`. -/
def moreLeaves (k : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := Function.update k v (k v + 1)

/-- The numbers of the leaves at the vertices of the graph with one more leaf. The new vertex has no
leaves. -/
def shiftLeaves (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => k v

/-- The sign of a leaf. -/
def leafSign (h t : ℕ) : ℂ := (-1)^(h+t)

theorem leafSign_mul_self (h t : ℕ) : leafSign h t * leafSign h t = 1 := by
  rw [leafSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ### Graphs with a leaf -/

variable {n m : ℕ}

/-- The graph with one more vertex, the first one, joined to the vertex `v` by one more edge, the
first one. -/
def Graph.withLeaf (G : Graph n m) (v : Fin n) : Graph (n+1) (m+1) where
  src := Fin.cons 0 (Fin.succ ∘ G.src)
  tgt := Fin.cons v.succ (Fin.succ ∘ G.tgt)
  src_ne_tgt := by
    intro e
    refine Fin.cases (Fin.succ_ne_zero v).symm (fun e he => ?_) e
    exact G.src_ne_tgt e (Fin.succ_injective _ (by simpa using he))

/-- The vertices on the wall of the graph with a leaf. -/
def leafMarks (D : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (D.map (Fin.succEmb n))

/-- The holomorphic derivatives on the edges of the graph with a leaf, with the derivatives `l` on
the edge of the leaf. -/
def leafWords {k H : ℕ} (l : List (Fin H)) (q : Fin k → Fin m × Fin H) :
    Fin (l.length + k) → Fin (m+1) × Fin H :=
  Fin.append (fun i => (0, l.get i)) fun i => ((q i).1.succ, (q i).2)

theorem mem_leafMarks (D : Finset (Fin n)) (v : Fin n) : v.succ ∈ leafMarks D ↔ v ∈ D := by
  rw [leafMarks, Finset.mem_insert, or_iff_right (Fin.succ_ne_zero v)]
  exact Finset.mem_map' (Fin.succEmb n)

theorem Graph.Connected.withLeaf {G : Graph n m} (hG : G.Connected) (v : Fin n) :
    (G.withLeaf v).Connected := by
  have h1 {a b : Fin n} (hab : Relation.ReflTransGen G.Adj a b) :
      Relation.ReflTransGen (G.withLeaf v).Adj a.succ b.succ := by
    refine Relation.ReflTransGen.lift Fin.succ (fun x y hxy => ?_) _ _ hab
    obtain ⟨e, he⟩ := hxy
    exact ⟨e.succ, by simpa [Graph.withLeaf] using he⟩
  have h2 : (G.withLeaf v).Adj 0 v.succ := ⟨0, by simp [Graph.withLeaf]⟩
  have h3 : (G.withLeaf v).Adj v.succ 0 := ⟨0, by simp [Graph.withLeaf]⟩
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · exact .refl
  · exact .head h2 (h1 (hG v b))
  · exact (h1 (hG a v)).tail h3
  · exact h1 (hG a b)

theorem withLeaf_edgeSet (G : Graph n m) (v : Fin n) (D : Finset (Fin n)) (e : Fin m) :
    e.succ ∈ (G.withLeaf v).edgeSet (leafMarks D) ↔ e ∈ G.edgeSet D := by
  rw [Graph.mem_edgeSet, Graph.mem_edgeSet, ← mem_leafMarks D, ← mem_leafMarks D]
  rfl

namespace Graph.Defect.Intrinsic

theorem leafMarks_compl {D : Finset (Fin n)} (hu : Dᶜ.Nonempty) : (leafMarks D)ᶜ.Nonempty := by
  obtain ⟨w, hw⟩ := hu
  exact ⟨w.succ, Finset.mem_compl.mpr fun h =>
    Finset.mem_compl.mp hw ((mem_leafMarks D w).mp h)⟩

/-- The edges of the fields on the wall for the graph with a leaf. The new edge is not one of
them. -/
abbrev leafEdges (E : Finset (Fin m)) : Finset (Fin (m+1)) := E.map (Fin.succEmb m)

theorem mem_leafEdges (E : Finset (Fin m)) (e : Fin m) : e.succ ∈ leafEdges E ↔ e ∈ E :=
  Finset.mem_map' (Fin.succEmb m)

theorem zero_notMem_leafEdges (E : Finset (Fin m)) : 0 ∉ leafEdges E := fun h => by
  obtain ⟨e, -, he⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero e he

theorem leafEdges_allowed {G : Graph n m} {D : Finset (Fin n)} {E : Finset (Fin m)}
    (hE : E ⊆ G.edgeSet D) (v : Fin n) : leafEdges E ⊆ (G.withLeaf v).edgeSet (leafMarks D) := by
  intro e he
  obtain ⟨e, h1, rfl⟩ := Finset.mem_map.mp he
  exact (withLeaf_edgeSet _ _ _ _).mpr (hE h1)

end Graph.Defect.Intrinsic

/-! ### The test form -/

variable {H T : ℕ}

/-- The inclusion of the directions of the old positions. -/
def leafDir : PosDir n H T ↪ PosDir (n+1) H T where
  toFun i := toLex ((ofLex i).1.succ, (ofLex i).2)
  inj' i j hij := by
    have h1 := congrArg ofLex hij
    simp only [ofLex_toLex, Prod.mk.injEq, Fin.succ_inj] at h1
    exact ofLex.injective (Prod.ext h1.1 h1.2)

/-- The positions of the old vertices. -/
def oldPositions (n H T : ℕ) : (Fin (n+1) → Space H T) →L[ℝ] (Fin n → Space H T) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj v.succ

/-- The test form of the graph with a leaf: it does not depend on the position of the new vertex. -/
def leafForm (a : TestForm n H T) : TestForm (n+1) H T :=
  fun x => Grassmann.ext leafDir (a (oldPositions n H T x))

/-- The test form of the graph with a leaf in terms of the coefficients of the form `a`. -/
theorem leafForm_sum (a : TestForm n H T) : leafForm a = fun x => ∑ I, Grassmann.ext leafDir
    (Form.coeff I a (oldPositions n H T x) • Grassmann.monomial I) := by
  funext x
  rw [leafForm, Form.eq_sum_coeff a (oldPositions n H T x), map_sum]

/-- **The test form of a graph with a leaf is test data.** -/
theorem leafForm_test {a : TestForm n H T} (ha : IsTestData a) : IsTestData (leafForm a) := by
  have h1 (J) : BoundedDerivs (Form.coeff J (leafForm a)) := by
    rw [show Form.coeff J (leafForm a) = fun x => ∑ I, Grassmann.coeff J (Grassmann.ext leafDir
        (Grassmann.monomial I)) * (Form.coeff I a ∘ oldPositions n H T) x by
      rw [leafForm_sum]
      funext x
      simp only [Form.coeff, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun I _ => mul_comm _ _]
    exact BoundedDerivs.sum _ _ fun I _ => (BoundedDerivs.comp_linear ⟨ha.1 I, ha.2.1 I⟩
      (oldPositions n H T)).const_mul _
  obtain ⟨v, K, hK, h2⟩ := ha.2.2
  refine ⟨fun J => (h1 J).1, fun J => (h1 J).2, v.succ, K, hK, fun x hx => ?_⟩
  rw [leafForm, h2 _ hx, map_zero]

/-- The differential of a finite sum. -/
theorem Form.d_sum {E J κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J]
    [Fintype J] [Fintype κ] (F : Frame E J) {η : κ → Form E J} {x : E}
    (hη : ∀ k, Form.DiffAt (η k) x) :
    Form.d F (fun y => ∑ k, η k y) x = ∑ k, Form.d F (η k) x := by
  simpa using Form.d_sum_linear F η hη (fun _ => LinearMap.id) 1 (by simp)

/-- **The differential of the test form of a graph with a leaf.** -/
theorem d_leafForm {a : TestForm n H T} (ha : IsTestData a) :
    Form.d (posFrame (n+1) H T) (leafForm a) = leafForm (Form.d (posFrame n H T) a) := by
  funext x
  have hd (I) : DifferentiableAt ℝ (Form.coeff I a) (oldPositions n H T x) :=
    ((ha.1 I).differentiable (by simp)).differentiableAt
  have hv (v w : Fin n) (y : Space H T) : (Pi.single v.succ y : Fin (n+1) → Space H T) w.succ =
      (Pi.single v y : Fin n → Space H T) w := by simp [Pi.single_apply]
  have h1 (I) := Form.d_ext (posFrame (n+1) H T) (posFrame n H T) (oldPositions n H T) leafDir
    (fun c => ⟨funext fun w => hv _ w _, funext fun w => hv _ w _⟩)
    (fun j hj => by
      obtain ⟨⟨v, i⟩, rfl⟩ := toLex.surjective j
      exact Fin.cases (fun _ => ⟨rfl, rfl⟩) (fun v hj => absurd rfl (hj (toLex (v, i)))) v hj)
    (hd I) (Grassmann.monomial I)
  have h2 := Form.d_sum (posFrame n H T) (x := oldPositions n H T x)
    (η := fun I y => Form.coeff I a y • Grassmann.monomial I)
    fun I => Form.diffAt_smul_const _ (hd I)
  rw [← funext (Form.eq_sum_coeff a)] at h2
  rw [leafForm_sum a, Form.d_sum _ fun I => (h1 I).1, leafForm, h2, map_sum]
  exact Finset.sum_congr rfl fun I _ => (h1 I).2

end HTProof
end
