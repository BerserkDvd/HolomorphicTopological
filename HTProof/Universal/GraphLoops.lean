module

public import HTProof.Universal.GraphTree

/-! The cycle rank and minimum edge count of a connected graph. -/

@[expose] public section
namespace HTProof.Pairing

open Graph
variable {n m : ℕ} (G : Graph n m)

def loops (n m : ℕ) := m + 1 - n

theorem edge_bound (hg : G.Connected) : n ≤ m + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := G.tree.card_le_univ
    rw [G.card_tree hg, Fintype.card_fin] at h
    omega

end HTProof.Pairing
