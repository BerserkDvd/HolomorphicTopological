module

public import HTProof.Universal.GraphKirchhoff

/-!
# Splitting a graph along a set of vertices

Layer U of `SPEC.md`, section 3.1; towards statement U7. No field appears here.

A splitting of a graph `Γ` on `n + 1` vertices divides the vertices other than the last into
inner and outer ones, and the edges into inner and outer ones, so that the inner edges join
inner vertices (the last vertex is inner) and every outer edge has an outer endpoint. With `S`
the set of inner vertices:

* `Graph.Split.inner` is the induced graph `Γ[S]`, on the inner vertices with the last vertex
  last;
* `Graph.Split.outer` is the quotient `Γ(S)`, on the outer vertices followed by the vertex to
  which `S` is contracted, which is last.

The positions of the vertices of `Γ` are those of the inner and of the outer vertices
(`Graph.Split.merge`), the last vertex of each graph being at the origin, and the differences
along the edges are related by `Graph.Split.anchoredDiff_inner` and
`Graph.Split.anchoredDiff_outer`. The incidences are related by `Graph.Split.incidence_*`.

Here the case where the last vertex is inner is treated; the orders of the inner and of the
outer vertices and edges are whatever the two equivalences give.
-/

@[expose] public section

namespace HTProof

variable {n M s r a b H T : ℕ}

/-- The index of a vertex among the inner vertices, the last vertex being last. Outer vertices
are sent to the last index. -/
def inIdx (vert : Fin n ≃ Fin s ⊕ Fin r) (w : Fin (n + 1)) : Fin (s + 1) :=
  Fin.lastCases (Fin.last s) (fun v => Sum.elim Fin.castSucc (fun _ => Fin.last s) (vert v)) w

/-- The index of a vertex in the quotient: an outer vertex keeps its index, the inner vertices
are sent to the last index. -/
def outIdx (vert : Fin n ≃ Fin s ⊕ Fin r) (w : Fin (n + 1)) : Fin (r + 1) :=
  Fin.lastCases (Fin.last r) (fun v => Sum.elim (fun _ => Fin.last r) Fin.castSucc (vert v)) w

section Idx

variable (vert : Fin n ≃ Fin s ⊕ Fin r)

@[simp] theorem inIdx_last : inIdx vert (Fin.last n) = Fin.last s := by
  simp [inIdx]

@[simp] theorem outIdx_last : outIdx vert (Fin.last n) = Fin.last r := by
  simp [outIdx]

theorem inIdx_castSucc (v : Fin n) :
    inIdx vert (Fin.castSucc v) = Sum.elim Fin.castSucc (fun _ => Fin.last s) (vert v) := by
  simp [inIdx]

theorem outIdx_castSucc (v : Fin n) :
    outIdx vert (Fin.castSucc v) = Sum.elim (fun _ => Fin.last r) Fin.castSucc (vert v) := by
  simp [outIdx]

/-- An outer vertex has the last inner index. -/
theorem inIdx_eq_last_of_outer {w : Fin (n + 1)} (h : outIdx vert w ≠ Fin.last r) :
    inIdx vert w = Fin.last s := by
  induction w using Fin.lastCases with
  | last => simp
  | cast v =>
    rw [outIdx_castSucc] at h
    rw [inIdx_castSucc]
    rcases hv : vert v with i | j
    · rw [hv] at h
      exact absurd rfl h
    · rfl

/-- A vertex is determined by its two indices. -/
theorem eq_of_idx_eq {w w' : Fin (n + 1)} (h1 : inIdx vert w = inIdx vert w')
    (h2 : outIdx vert w = outIdx vert w') : w = w' := by
  induction w using Fin.lastCases with
  | last =>
    induction w' using Fin.lastCases with
    | last => rfl
    | cast v' =>
      rw [inIdx_last, inIdx_castSucc] at h1
      rw [outIdx_last, outIdx_castSucc] at h2
      rcases hv : vert v' with i | j
      · rw [hv] at h1
        exact absurd h1.symm (Fin.castSucc_lt_last i).ne
      · rw [hv] at h2
        exact absurd h2.symm (Fin.castSucc_lt_last j).ne
  | cast v =>
    induction w' using Fin.lastCases with
    | last =>
      rw [inIdx_last, inIdx_castSucc] at h1
      rw [outIdx_last, outIdx_castSucc] at h2
      rcases hv : vert v with i | j
      · rw [hv] at h1
        exact absurd h1 (Fin.castSucc_lt_last i).ne
      · rw [hv] at h2
        exact absurd h2 (Fin.castSucc_lt_last j).ne
    | cast v' =>
      rw [inIdx_castSucc, inIdx_castSucc] at h1
      rw [outIdx_castSucc, outIdx_castSucc] at h2
      have hvv : vert v = vert v' := by
        rcases hv : vert v with i | j <;> rcases hv' : vert v' with i' | j'
        · rw [hv, hv'] at h1
          rw [Fin.castSucc_injective _ h1]
        · rw [hv, hv'] at h1
          exact absurd h1 (Fin.castSucc_lt_last i).ne
        · rw [hv, hv'] at h1
          exact absurd h1.symm (Fin.castSucc_lt_last i').ne
        · rw [hv, hv'] at h2
          rw [Fin.castSucc_injective _ h2]
      rw [vert.injective hvv]

end Idx

/-- A splitting of a graph: the vertices other than the last are inner or outer, the edges are
inner or outer, the inner edges join inner vertices (the last vertex counts as inner), and
every outer edge has an outer endpoint. -/
structure Graph.Split (G : Graph (n + 1) M) (s r a b : ℕ) where
  /-- The vertices other than the last: inner or outer. -/
  vert : Fin n ≃ Fin s ⊕ Fin r
  /-- The edges: inner or outer. -/
  edge : Fin M ≃ Fin a ⊕ Fin b
  /-- The source of an inner edge is inner. -/
  inner_src : ∀ i, outIdx vert (G.src (edge.symm (Sum.inl i))) = Fin.last r
  /-- The target of an inner edge is inner. -/
  inner_tgt : ∀ i, outIdx vert (G.tgt (edge.symm (Sum.inl i))) = Fin.last r
  /-- An outer edge has an outer endpoint. -/
  outer_end : ∀ j, ¬(outIdx vert (G.src (edge.symm (Sum.inr j))) = Fin.last r
    ∧ outIdx vert (G.tgt (edge.symm (Sum.inr j))) = Fin.last r)

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

/-- The inner edge with index `i`, as an edge of the graph. -/
def ein (i : Fin a) : Fin M := S.edge.symm (Sum.inl i)

/-- The outer edge with index `j`, as an edge of the graph. -/
def eout (j : Fin b) : Fin M := S.edge.symm (Sum.inr j)

/-- The induced graph on the inner vertices. -/
def inner : Graph (s + 1) a where
  src i := inIdx S.vert (G.src (S.ein i))
  tgt i := inIdx S.vert (G.tgt (S.ein i))
  src_ne_tgt i h := G.src_ne_tgt (S.ein i)
    (eq_of_idx_eq S.vert h ((S.inner_src i).trans (S.inner_tgt i).symm))

/-- The quotient graph: the inner vertices are contracted to one vertex, which is last. -/
def outer : Graph (r + 1) b where
  src j := outIdx S.vert (G.src (S.eout j))
  tgt j := outIdx S.vert (G.tgt (S.eout j))
  src_ne_tgt j h := by
    by_cases hs : outIdx S.vert (G.src (S.eout j)) = Fin.last r
    · exact S.outer_end j ⟨hs, h ▸ hs⟩
    · have ht : outIdx S.vert (G.tgt (S.eout j)) ≠ Fin.last r := fun ht => hs (h.trans ht)
      exact G.src_ne_tgt (S.eout j) (eq_of_idx_eq S.vert
        ((inIdx_eq_last_of_outer S.vert hs).trans (inIdx_eq_last_of_outer S.vert ht).symm) h)

/-- The positions of the vertices of the graph from those of the inner and of the outer
vertices. -/
def merge {A : Type*} (ξ : Fin s → A) (y : Fin r → A) : Fin n → A :=
  fun v => Sum.elim ξ y (S.vert v)

/-- The Schwinger times of the edges of the graph from those of the inner and of the outer
edges. -/
def mergeT {A : Type*} (u : Fin a → A) (τ : Fin b → A) : Fin M → A :=
  fun e => Sum.elim u τ (S.edge e)

@[simp] theorem mergeT_ein {A : Type*} (u : Fin a → A) (τ : Fin b → A) (i : Fin a) :
    S.mergeT u τ (S.ein i) = u i := by
  simp [mergeT, ein]

@[simp] theorem mergeT_eout {A : Type*} (u : Fin a → A) (τ : Fin b → A) (j : Fin b) :
    S.mergeT u τ (S.eout j) = τ j := by
  simp [mergeT, eout]

/-- The position of a vertex, with the last vertex at the origin, is the sum of its positions
as an inner and as an outer vertex: one of the two is the origin. -/
theorem anchorPos_merge (ξ : Fin s → Space H T) (y : Fin r → Space H T) (w : Fin (n + 1)) :
    anchorPos n H T (S.merge ξ y) w
      = anchorPos s H T ξ (inIdx S.vert w) + anchorPos r H T y (outIdx S.vert w) := by
  induction w using Fin.lastCases with
  | last => simp [anchorPos_last]
  | cast v =>
    rw [anchorPos_castSucc, inIdx_castSucc, outIdx_castSucc, merge]
    rcases S.vert v with i | j
    · simp [anchorPos_castSucc, anchorPos_last]
    · simp [anchorPos_castSucc, anchorPos_last]

/-- Along an inner edge, the difference of the positions is that of the induced graph. -/
theorem anchoredDiff_inner (ξ : Fin s → Space H T) (y : Fin r → Space H T) (i : Fin a) :
    G.anchoredDiff (S.merge ξ y) (S.ein i) = S.inner.anchoredDiff ξ i := by
  rw [G.anchoredDiff_apply, S.inner.anchoredDiff_apply, S.anchorPos_merge, S.anchorPos_merge]
  have h1 : outIdx S.vert (G.src (S.ein i)) = Fin.last r := S.inner_src i
  have h2 : outIdx S.vert (G.tgt (S.ein i)) = Fin.last r := S.inner_tgt i
  rw [h1, h2, anchorPos_last]
  simp only [add_zero]
  rfl

/-- Along an outer edge, the difference of the positions is that of the quotient graph plus
the difference of the positions of its endpoints as inner vertices. -/
theorem anchoredDiff_outer (ξ : Fin s → Space H T) (y : Fin r → Space H T) (j : Fin b) :
    G.anchoredDiff (S.merge ξ y) (S.eout j)
      = S.outer.anchoredDiff y j
        + (anchorPos s H T ξ (inIdx S.vert (G.src (S.eout j)))
          - anchorPos s H T ξ (inIdx S.vert (G.tgt (S.eout j)))) := by
  rw [G.anchoredDiff_apply, S.outer.anchoredDiff_apply, S.anchorPos_merge, S.anchorPos_merge]
  change _ = anchorPos r H T y (outIdx S.vert (G.src (S.eout j)))
      - anchorPos r H T y (outIdx S.vert (G.tgt (S.eout j))) + _
  abel

/-- The inner vertex with index `i`, as a vertex of the graph other than the last. -/
def vin (i : Fin s) : Fin n := S.vert.symm (Sum.inl i)

/-- The outer vertex with index `j`, as a vertex of the graph. -/
def vout (j : Fin r) : Fin n := S.vert.symm (Sum.inr j)

@[simp] theorem vert_vin (i : Fin s) : S.vert (S.vin i) = Sum.inl i := by simp [vin]

@[simp] theorem vert_vout (j : Fin r) : S.vert (S.vout j) = Sum.inr j := by simp [vout]

@[simp] theorem merge_vin {A : Type*} (ξ : Fin s → A) (y : Fin r → A) (i : Fin s) :
    S.merge ξ y (S.vin i) = ξ i := by
  simp [merge]

@[simp] theorem merge_vout {A : Type*} (ξ : Fin s → A) (y : Fin r → A) (j : Fin r) :
    S.merge ξ y (S.vout j) = y j := by
  simp [merge]

/-- A sum over the vertices other than the last, split into inner and outer vertices. -/
theorem sum_vert {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ∑ v, f v = ∑ i, f (S.vin i) + ∑ j, f (S.vout j) := by
  rw [← S.vert.symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- A sum over the edges, split into inner and outer edges. -/
theorem sum_edge {A : Type*} [AddCommMonoid A] (f : Fin M → A) :
    ∑ e, f e = ∑ i, f (S.ein i) + ∑ j, f (S.eout j) := by
  rw [← S.edge.symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- The incidence of an inner edge at an inner vertex is that of the induced graph. -/
theorem incidence_ein_vin (i : Fin a) (i' : Fin s) :
    G.incidence (S.ein i) (S.vin i') = S.inner.incidence i i' := by
  have key : ∀ w : Fin (n + 1), outIdx S.vert w = Fin.last r →
      (w = Fin.castSucc (S.vin i') ↔ inIdx S.vert w = Fin.castSucc i') := by
    intro w hw
    constructor
    · rintro rfl
      rw [inIdx_castSucc, S.vert_vin]
      rfl
    · intro h
      refine eq_of_idx_eq S.vert ?_ ?_
      · rw [h, inIdx_castSucc, S.vert_vin]
        rfl
      · rw [hw, outIdx_castSucc, S.vert_vin]
        rfl
  have h1 := key (G.src (S.ein i)) (S.inner_src i)
  have h2 := key (G.tgt (S.ein i)) (S.inner_tgt i)
  change (if G.src (S.ein i) = Fin.castSucc (S.vin i') then (1 : ℝ) else 0)
      - (if G.tgt (S.ein i) = Fin.castSucc (S.vin i') then 1 else 0)
    = (if inIdx S.vert (G.src (S.ein i)) = Fin.castSucc i' then (1 : ℝ) else 0)
      - (if inIdx S.vert (G.tgt (S.ein i)) = Fin.castSucc i' then 1 else 0)
  simp only [h1, h2]

/-- An inner edge does not meet an outer vertex. -/
theorem incidence_ein_vout (i : Fin a) (j' : Fin r) :
    G.incidence (S.ein i) (S.vout j') = 0 := by
  have key : ∀ w : Fin (n + 1), outIdx S.vert w = Fin.last r →
      ¬w = Fin.castSucc (S.vout j') := by
    rintro w hw rfl
    rw [outIdx_castSucc, S.vert_vout] at hw
    exact (Fin.castSucc_lt_last j').ne hw
  have h1 := key (G.src (S.ein i)) (S.inner_src i)
  have h2 := key (G.tgt (S.ein i)) (S.inner_tgt i)
  simp only [Graph.incidence, h1, h2, ↓reduceIte, sub_self]

/-- The incidence of an outer edge at an outer vertex is that of the quotient graph. -/
theorem incidence_eout_vout (j : Fin b) (j' : Fin r) :
    G.incidence (S.eout j) (S.vout j') = S.outer.incidence j j' := by
  have key : ∀ w : Fin (n + 1),
      (w = Fin.castSucc (S.vout j') ↔ outIdx S.vert w = Fin.castSucc j') := by
    intro w
    constructor
    · rintro rfl
      rw [outIdx_castSucc, S.vert_vout]
      rfl
    · intro h
      have hne : outIdx S.vert w ≠ Fin.last r := by
        rw [h]
        exact (Fin.castSucc_lt_last j').ne
      refine eq_of_idx_eq S.vert ?_ ?_
      · rw [inIdx_eq_last_of_outer S.vert hne, inIdx_castSucc, S.vert_vout]
        rfl
      · rw [h, outIdx_castSucc, S.vert_vout]
        rfl
  have h1 := key (G.src (S.eout j))
  have h2 := key (G.tgt (S.eout j))
  change (if G.src (S.eout j) = Fin.castSucc (S.vout j') then (1 : ℝ) else 0)
      - (if G.tgt (S.eout j) = Fin.castSucc (S.vout j') then 1 else 0)
    = (if outIdx S.vert (G.src (S.eout j)) = Fin.castSucc j' then (1 : ℝ) else 0)
      - (if outIdx S.vert (G.tgt (S.eout j)) = Fin.castSucc j' then 1 else 0)
  simp only [h1, h2]

end Graph.Split

end HTProof
