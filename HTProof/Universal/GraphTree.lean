module

public import HTProof.Universal.GraphExpand
public import HTProof.Analysis.Greedy
public import HTProof.Analysis.LinearChange

/-!
# The greedy spanning tree of an ordered graph

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

`Graph.tree` is the greedy set of the incidence vectors of the edges, in the order of the
edges: an edge is taken when its incidence vector is not in the span of those of the earlier
edges. For a connected graph it has as many edges as there are vertices other than the last
(`Graph.card_tree`), and the positions are determined by their differences along its edges
(`Graph.anchoredDiff_eq_zero_of_tree`). The position differentials of the first `l` edges lie
in a space whose dimension is at most the number of tree edges among them
(`Graph.posE_mem_span`, `Graph.finrank_span_posE_le`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The incidence vector of an edge at the vertices other than the last. -/
def Graph.incVec (G : Graph (n + 1) m) (e : Fin m) : Fin n → ℝ := fun v => G.incidence e v

/-- The greedy spanning tree for the order of the edges. -/
noncomputable def Graph.tree (G : Graph (n + 1) m) : Finset (Fin m) := greedy ℝ G.incVec

/-- A linear relation which holds for the incidence vectors of the tree edges holds for all
edges. -/
theorem Graph.sum_incVec_smul_eq_zero_of_tree {A : Type*} [AddCommGroup A] [Module ℝ A]
    (G : Graph (n + 1) m) (x : Fin n → A) (h : ∀ k ∈ G.tree, ∑ v, G.incVec k v • x v = 0)
    (e : Fin m) : ∑ v, G.incVec e v • x v = 0 := by
  obtain ⟨ev, hev⟩ : ∃ ev : (Fin n → ℝ) →ₗ[ℝ] A, ∀ c, ev c = ∑ v, c v • x v :=
    ⟨∑ v, (LinearMap.proj v : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (x v), fun c => by
      simp [LinearMap.sum_apply]⟩
  have hle : Submodule.span ℝ (G.incVec '' {j | j ∈ greedy ℝ G.incVec ∧ j ≤ e})
      ≤ LinearMap.ker ev := by
    refine Submodule.span_le.mpr ?_
    rintro c ⟨j, ⟨hj, -⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hev]
    exact h j hj
  have hmem := hle (mem_span_greedy ℝ G.incVec e)
  rwa [LinearMap.mem_ker, hev] at hmem

/-- If the differences of the positions along the tree edges vanish, all differences vanish. -/
theorem Graph.anchoredDiff_eq_zero_of_tree (G : Graph (n + 1) m) (x : Fin n → Space H T)
    (h : ∀ k ∈ G.tree, G.anchoredDiff x k = 0) (e : Fin m) : G.anchoredDiff x e = 0 := by
  rw [G.anchoredDiff_eq_sum]
  refine G.sum_incVec_smul_eq_zero_of_tree x (fun k hk => ?_) e
  have h' := h k hk
  rwa [G.anchoredDiff_eq_sum] at h'

/-- For a connected graph, real potentials whose differences along all edges vanish are
zero. -/
theorem Graph.eq_zero_of_sum_incVec_eq_zero (G : Graph (n + 1) m) (hG : G.Connected)
    (x : Fin n → ℝ) (h : ∀ e, ∑ v, G.incVec e v • x v = 0) : x = 0 := by
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → Space 0 1, x' = fun v => (fun a => a.elim0, fun _ => x v) :=
    ⟨_, rfl⟩
  have hdiff : G.anchoredDiff x' = 0 := by
    funext e
    rw [G.anchoredDiff_eq_sum]
    refine Prod.ext (funext fun a => a.elim0) (funext fun b => ?_)
    have h' := h e
    rw [hx']
    simpa [Prod.snd_sum, Finset.sum_apply, Graph.incVec] using h'
  have hx0 : x' = 0 := G.anchoredDiff_injective hG (by rw [hdiff, map_zero])
  funext v
  have h1 := congrArg (fun y : Fin n → Space 0 1 => (y v).2 0) hx0
  rw [hx'] at h1
  exact h1

/-- **A connected graph on `n + 1` vertices has `n` tree edges.** -/
theorem Graph.card_tree (G : Graph (n + 1) m) (hG : G.Connected) : G.tree.card = n := by
  refine le_antisymm ?_ ?_
  · have hli : LinearIndependent ℝ (fun k : (↑G.tree : Set (Fin m)) => G.incVec k) :=
      (linearIndepOn_greedy ℝ G.incVec).linearIndependent
    have h := hli.fintype_card_le_finrank
    simpa using h
  · obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin n → ℝ) →ₗ[ℝ] (G.tree → ℝ),
        ∀ x k, Ψ x k = ∑ v, G.incVec k v • x v :=
      ⟨LinearMap.pi fun k => ∑ v, G.incVec k v • (LinearMap.proj v : (Fin n → ℝ) →ₗ[ℝ] ℝ),
        fun x k => by simp [LinearMap.sum_apply]⟩
    have hinj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine G.eq_zero_of_sum_incVec_eq_zero hG x fun e => ?_
      refine G.sum_incVec_smul_eq_zero_of_tree x (fun k hk => ?_) e
      have h := congrFun hx ⟨k, hk⟩
      rwa [hΨ] at h
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using h

/-- The position differential along an edge, as a real-linear function of the incidence
vector. -/
theorem Graph.posE_mem_span (G : Graph (n + 1) m) (c : Fin H ⊕ Fin T) (l : ℕ) (e : Fin m)
    (he : e.val < l) :
    G.posE e c ∈ Submodule.span ℂ
      ((fun j => (G.posE j c : GraphDir n m H T → ℂ)) '' {j | j ∈ G.tree ∧ j.val < l}) := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin n → ℝ) →ₗ[ℝ] (GraphDir n m H T → ℂ),
      ∀ b, L b = ∑ v, ((b v : ℝ) : ℂ) • posVec v (toLex c) :=
    ⟨∑ v, ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ
        (LinearMap.proj v : (Fin n → ℝ) →ₗ[ℝ] ℝ)).smulRight
        (posVec v (toLex c) : GraphDir n m H T → ℂ), fun b => by
      simp [LinearMap.sum_apply]⟩
  have hpos : ∀ j : Fin m, (G.posE j c : GraphDir n m H T → ℂ) = L (G.incVec j) := fun j => by
    rw [hL]
    rfl
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (GraphDir n m H T → ℂ), W = Submodule.span ℂ
      ((fun j => (G.posE j c : GraphDir n m H T → ℂ)) '' {j | j ∈ G.tree ∧ j.val < l}) :=
    ⟨_, rfl⟩
  have hle : Submodule.span ℝ (G.incVec '' {j | j ∈ greedy ℝ G.incVec ∧ j ≤ e})
      ≤ (W.restrictScalars ℝ).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro b ⟨j, ⟨hj, hje⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, ← hpos, hW]
    exact Submodule.subset_span ⟨j, ⟨hj, lt_of_le_of_lt (Fin.le_def.mp hje) he⟩, rfl⟩
  have hmem := hle (mem_span_greedy ℝ G.incVec e)
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ← hpos, hW] at hmem
  exact hmem

/-- The position differentials of the tree edges among the first `l` edges span a space of
dimension at most their number. -/
theorem Graph.finrank_span_posE_le (G : Graph (n + 1) m) (c : Fin H ⊕ Fin T) (l : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ
      ((fun j => (G.posE j c : GraphDir n m H T → ℂ)) '' {j | j ∈ G.tree ∧ j.val < l}))
      ≤ (G.tree.filter fun j => j.val < l).card := by
  classical
  have hset : ((fun j => (G.posE j c : GraphDir n m H T → ℂ)) '' {j | j ∈ G.tree ∧ j.val < l})
      = ↑((G.tree.filter fun j => j.val < l).image
          fun j => (G.posE j c : GraphDir n m H T → ℂ)) := by
    ext v
    simp
  rw [hset]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

end HTProof
