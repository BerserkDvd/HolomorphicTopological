module

public import HTProof.Universal.GraphIEdges
public import HTProof.Universal.GraphOrientation

/-!
# Closed loops through all vertices

Layer U of `SPEC.md`, section 3.1. No field appears here.

A graph is a closed loop through all vertices (`Graph.ClosedLoop`) if its edges join each vertex
`v` to `σ v`, in one of the two directions, for a cyclic permutation `σ` of all vertices. With
`H + 1` vertices it satisfies the Laman condition for `H` holomorphic and no topological directions
(`Graph.ClosedLoop.laman`): a nonempty set of vertices which is not everything contains fewer edges
than vertices. The standard example is the graph `Graph.cycle` with the edges
`0 → 1 → ⋯ → H → 0`. Every other one is obtained from it by renumbering the vertices and the edges
and reversing some of the edges (`Graph.ClosedLoop.eq_cycle`).
-/

@[expose] public section

namespace HTProof

/-- A cycle through all of at least two points has no fixed point. -/
theorem sameCycle_ne {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ u v, σ.SameCycle u v) (v : Fin (n + 1)) : σ v ≠ v := fun h => by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_ne v
  exact hu ((hσ v u).eq_of_left h).symm

/-- Two cycles through all points are conjugate. -/
theorem sameCycle_conj {n : ℕ} (hn : 0 < n) {σ ρ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ u v, σ.SameCycle u v) (hρ : ∀ u v, ρ.SameCycle u v) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), τ * σ * τ⁻¹ = ρ := by
  have h {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ u v, σ.SameCycle u v) :
      σ.IsCycle ∧ σ.support = Finset.univ :=
    ⟨⟨0, sameCycle_ne hn hσ 0, fun v _ => hσ 0 v⟩, Finset.eq_univ_of_forall fun v =>
      Equiv.Perm.mem_support.mpr (sameCycle_ne hn hσ v)⟩
  exact isConj_iff.mp ((h hσ).1.isConj (h hρ).1 (by rw [(h hσ).2, (h hρ).2]))

namespace Graph

variable {n m d : ℕ}

/-- The graph is a closed loop through all vertices: the edge `J v` joins `v` and `σ v`, and all
vertices are in one cycle of the permutation `σ`. -/
structure ClosedLoop (G : Graph n m) (σ : Equiv.Perm (Fin n)) (J : Fin n ≃ Fin m) : Prop where
  cyclic : ∀ u v, σ.SameCycle u v
  ends : ∀ v, G.src (J v) = v ∧ G.tgt (J v) = σ v ∨ G.src (J v) = σ v ∧ G.tgt (J v) = v

namespace ClosedLoop

variable {G : Graph n m} {σ : Equiv.Perm (Fin n)} {J : Fin n ≃ Fin m} (h : G.ClosedLoop σ J)

include h

/-- A property which holds for one vertex and passes from `v` to `σ v` holds for all vertices. -/
theorem forall_of_step {P : Fin n → Prop} {u : Fin n} (hu : P u) (hσ : ∀ v, P v → P (σ v))
    (v : Fin n) : P v := by
  obtain ⟨i, rfl⟩ := (h.cyclic u v).exists_nat_pow_eq
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hσ _ ih

theorem connected : G.Connected := fun _ =>
  h.forall_of_step .refl fun v hv => hv.tail ⟨J v, h.ends v⟩

/-- The edges between the vertices of a set are the edges `J v` for which `v` and `σ v` are in the
set. -/
theorem card_edgeSet (S : Finset (Fin n)) :
    (G.edgeSet S).card = (S.filter fun v => σ v ∈ S).card := by
  refine (Finset.card_equiv J fun v => ?_).symm
  rw [Finset.mem_filter, mem_edgeSet]
  rcases h.ends v with h | h <;> rw [h.1, h.2]
  exact and_comm

/-- A set of vertices which is not empty and not everything contains fewer edges than vertices. -/
theorem card_edgeSet_lt {S : Finset (Fin n)} (hS : S.Nonempty) (hu : S ≠ Finset.univ) :
    (G.edgeSet S).card < S.card := by
  rw [h.card_edgeSet]
  refine Finset.card_lt_card (Finset.filter_ssubset.mpr ?_)
  by_contra! hσ
  exact hu (Finset.eq_univ_of_forall (h.forall_of_step hS.choose_spec hσ))

end ClosedLoop

/-- **The Laman condition** of a closed loop through `H + 1` vertices, for `H` holomorphic and no
topological directions. -/
theorem ClosedLoop.laman {H : ℕ} {G : Graph (H + 1) m} {σ : Equiv.Perm (Fin (H + 1))}
    {J : Fin (H + 1) ≃ Fin m} (h : G.ClosedLoop σ J) : G.Laman H 0 := by
  have h0 : G.tau H 0 Finset.univ = 0 := by
    rw [tau, ← edgeSet_card, h.card_edgeSet]
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  refine ⟨h0, fun S hS => ?_⟩
  by_cases hu : S = Finset.univ
  · rw [hu, h0]
  · have h1 := h.card_edgeSet_lt (Finset.card_pos.mp (by omega)) hu
    have h2 := S.card_le_univ
    rw [Fintype.card_fin] at h2
    have h3 : (0 : ℤ) ≤ ((H : ℤ) - 1) * (S.card - 1 - (G.edgeSet S).card) :=
      mul_nonneg (by omega) (by omega)
    rw [tau, ← edgeSet_card, Nat.add_zero]
    linarith [(by exact_mod_cast hS : (2 : ℤ) ≤ S.card)]

theorem finRotate_ne (v : Fin (d + 2)) : finRotate (d + 2) v ≠ v :=
  Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ v)

/-- The cycle with `d + 2` vertices: the edge `e` goes from `e` to `e + 1`, and the last edge from
the last vertex to the vertex `0`. -/
def cycle (d : ℕ) : Graph (d + 2) (d + 2) :=
  ⟨id, finRotate (d + 2), fun e => (finRotate_ne e).symm⟩

theorem cycle_closedLoop (d : ℕ) : (cycle d).ClosedLoop (finRotate (d + 2)) (Equiv.refl _) where
  cyclic u v := isCycle_finRotate.sameCycle (finRotate_ne u) (finRotate_ne v)
  ends _ := .inl ⟨rfl, rfl⟩

theorem cycle_connected (d : ℕ) : (cycle d).Connected := (cycle_closedLoop d).connected

theorem cycle_laman (d : ℕ) : (cycle d).Laman (d + 1) 0 := (cycle_closedLoop d).laman

/-- **Normal form of a closed loop.** Every closed loop through all vertices is obtained from the
cycle by renumbering the vertices and the edges and reversing some of the edges. -/
theorem ClosedLoop.eq_cycle {G : Graph (d + 2) (d + 2)} {σ J : Equiv.Perm (Fin (d + 2))}
    (h : G.ClosedLoop σ J) : ∃ τ : Equiv.Perm (Fin (d + 2)),
      G = (((cycle d).permVertices τ).permEdges (J * τ)⁻¹).orient {e | G.src e ≠ J.symm e} := by
  have hv := sameCycle_ne d.succ_pos h.cyclic
  obtain ⟨τ, hτ⟩ := sameCycle_conj d.succ_pos (cycle_closedLoop d).cyclic h.cyclic
  -- before the reversal the edge `J v` goes from `v` to `σ v`
  let F := ((cycle d).permVertices τ).permEdges (J * τ)⁻¹
  have hF (v) : F.src (J v) = v ∧ F.tgt (J v) = σ v := by
    have h1 : (J * τ)⁻¹ (J v) = τ.symm v := congrArg τ.symm (J.symm_apply_apply v)
    constructor
    · change τ ((J * τ)⁻¹ (J v)) = v
      rw [h1, τ.apply_symm_apply]
    · change τ (finRotate (d + 2) ((J * τ)⁻¹ (J v))) = σ v
      rw [h1, ← hτ]
      rfl
  have hG (v) : G.src (J v) = (F.orient {e | G.src e ≠ J.symm e}).src (J v) ∧
      G.tgt (J v) = (F.orient {e | G.src e ≠ J.symm e}).tgt (J v) := by
    simp only [orient, Finset.mem_filter_univ, J.symm_apply_apply, (hF v).1, (hF v).2]
    rcases h.ends v with h | h <;> simp [h.1, h.2, hv]
  exact ⟨τ, (Graph.mk.injEq _ _ _ _ _ _).mpr ⟨funext (J.surjective.forall.mpr fun v => (hG v).1),
    funext (J.surjective.forall.mpr fun v => (hG v).2)⟩⟩

end Graph

end HTProof
