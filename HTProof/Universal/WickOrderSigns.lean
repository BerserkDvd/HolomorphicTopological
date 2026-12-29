module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# The signs of Wick's order

Layer U, for the signs `χ` and `χ'` of `SPEC.md`, sections 3.2 and 4.3, which are needed for U8(c)
and D3. The two signs depend only on the dimension and the number of edges. `WickMaster.lean` proves
that these are the signs of Wick's order. With the first, the integral of a graph is the Feynman
integral with the propagators first, in the order of the edges, and then the test form. With the
second, the left side of the master equation of a graph has the signs of `d(P_1 ⋯ P_m a)`, up to
`(-1)^((H+T)n)` for `n` vertices.
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- The sign between the integral `W_Γ` over the box of times, for a graph with `m` edges, and the
Feynman integral in Wick's order (`Wick.wickOrder_WD`). This is `χ(m)` of `SPEC.md`, section 3.2. -/
def wickOrder (d m : ℕ) : ℂ := (-1) ^ ((d + 1) * (m * (m - 1) / 2))

/-- In odd dimension the sign is one. -/
theorem wickOrder_odd {d : ℕ} (hd : Odd d) (m : ℕ) : wickOrder d m = 1 := by
  rw [wickOrder, ((hd.add_one).mul_right _).neg_one_pow]

/-- In even dimension the sign is `(-1)^(m(m-1)/2)`. -/
theorem wickOrder_even {d : ℕ} (hd : Even d) (m : ℕ) :
    wickOrder d m = (-1) ^ (m * (m - 1) / 2) := by
  rw [wickOrder, pow_mul, (hd.add_one).neg_one_pow]

/-- The sign of a graph without edges is one. -/
theorem wickOrder_zero (d : ℕ) : wickOrder d 0 = 1 := by simp [wickOrder]

/-- The sign of a graph with one edge is one. -/
theorem wickOrder_one (d : ℕ) : wickOrder d 1 = 1 := by simp [wickOrder]

/-- The sign is not multiplicative in the number of edges: a tree with two edges has the opposite
sign of the product of two trees with one edge, if `d` is even. -/
theorem wickOrder_two {d : ℕ} (hd : Even d) : wickOrder d 2 = -1 := by
  rw [wickOrder_even hd]
  norm_num

/-- The sign of the defect of a graph with `m` edges, relative to Wick's order. This is `χ'(m)` of
`SPEC.md`, section 4.3. -/
def masterOrder (d m : ℕ) : ℂ := -(-1) ^ ((d + 1) * (m * (m + 1) / 2))

end HTProof
end
