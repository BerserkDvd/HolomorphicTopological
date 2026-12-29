module

public import HTProof.Universal.GraphTree

/-!
# The number of loops of a graph

Layer U, for statement U6 of `SPEC.md`, section 3. A connected graph with `n` vertices and `m` edges
has `m + 1 - n` loops (`Pairing.loops`), and it has at least `n - 1` edges (`Pairing.edge_bound`).
-/

@[expose] public section
namespace HTProof.Pairing

open Graph
variable {n m : ℕ} (G : Graph n m)

/-- The number `m + 1 - n` of loops of a connected graph with `n` vertices and `m` edges, as a
natural number. -/
def loops (n m : ℕ) := m + 1 - n

/-- A connected graph with `n` vertices and `m` edges satisfies `n ≤ m + 1`. -/
theorem edge_bound (hg : G.Connected) : n ≤ m + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := G.tree.card_le_univ
    rw [G.card_tree hg, Fintype.card_fin] at h
    omega

end HTProof.Pairing
