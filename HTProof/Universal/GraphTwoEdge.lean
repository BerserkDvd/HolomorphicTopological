module

public import HTProof.Universal.GraphCycleWeight

/-!
# The weight of two parallel edges in one holomorphic dimension

Layer U of `SPEC.md`, statement U6. No field appears here.

The graph `Graph.twoEdge` has two vertices and two edges from the first to the second, hence one
loop. For `H = 1` and `T = 0` it satisfies the Laman condition (`Graph.laman_two`). It is a closed
loop with one edge reversed, so its weight is `-λ`, where `λ` is the momentum of the first vertex
(`Graph.I_twoEdge`, `Graph.Iz_twoEdge`).

This is the simplest nonzero weight of a graph with a loop. The weights of connected graphs with
loops vanish for `T ≥ 2` (`Graph.I_loop`), and the weights of graphs with an odd number of loops
vanish for `T ≥ 1` (`Graph.I_odd_loops`), so a weight with one loop can be different from zero only
for `T = 0`. In gauged `βγ` systems the weight computed here gives the anomaly at one loop.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

variable {m H T : ℕ}

/-- In dimension `H + T = 1` every graph with two vertices satisfies the Laman condition. -/
theorem laman_two (G : Graph 2 m) (hd : H + T = 1) : G.Laman H T := by
  have h (S : Finset (Fin 2)) : G.tau H T S = S.card - 2 := by
    simp only [tau, hd]
    push_cast
    ring
  refine ⟨by simp [h], fun S hS => ?_⟩
  rw [h]
  omega

/-- The graph with two vertices and two edges, both from the vertex `0` to the vertex `1`. -/
def twoEdge : Graph 2 2 := ⟨fun _ => 0, fun _ => 1, fun _ => by decide⟩

/-- A graph with two vertices and two edges from the first vertex is `twoEdge`. -/
theorem eq_twoEdge (G : Graph 2 2) (hs : ∀ e, G.src e = 0) : G = twoEdge := by
  have ht (e : Fin 2) : G.tgt e = 1 := by
    have hne := G.src_ne_tgt e
    have h := hs e
    omega
  cases G with
  | mk src tgt h =>
    simp only [twoEdge, Graph.mk.injEq]
    exact ⟨funext hs, funext ht⟩

theorem twoEdge_closedLoop : twoEdge.ClosedLoop (finRotate 2) (Equiv.refl _) :=
  ⟨(cycle_closedLoop 0).cyclic, by decide⟩

/-- **The weight of two parallel edges** for `H = 1` and `T = 0` is minus the momentum of the
first vertex. -/
theorem I_twoEdge (lam : Fin 1 → Fin 1 → ℂ) (q : Fin 0 → Fin 2 × Fin 1) :
    twoEdge.I 0 lam 0 q = -lam 0 0 := by
  rw [twoEdge_closedLoop.I_eq]
  simp [twoEdge]

/-- The value on constants of the formal series in the shifts of two parallel edges, for `H = 1`
and `T = 0`: minus the momentum of the first vertex. -/
theorem Iz_twoEdge (lam : Fin 1 → Fin 1 → ℂ) :
    twoEdge.Iz (T := 0) twoEdge.connected_two (twoEdge.laman_two rfl) lam 0 1 = -lam 0 0 := by
  rw [Iz_one, I_twoEdge]

end HTProof.Graph
