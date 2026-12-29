module

public import HTProof.Examples.LinearActions
public import HTProof.Examples.MatrixDefect
public import HTProof.Examples.Superpotential

/-!
# Theories with a superpotential and a defect

Layer D, statements D8 and D9 of `SPEC.md`. The bulk `ℂ^(h+r) × ℝ^(t+s)` has fields `X^i` with their
momenta, and a density `W` without momenta, for example a superpotential. The defect `ℂ^h × ℝ^t`,
with `t ≥ 1`, has fields `Y^i` with momenta `b_i`, and the density `± ∑ b_i A^i_j Y^j` for a matrix
`A` of operators in the jets of the fields `X`.

* This defines a theory if and only if `∑_j ± A^i_j A^j_k = 0`, with the signs of a graded matrix
  (`superpotentialDefect_iff`). The condition does not depend on `W`.
* For even fields `X` and a matrix `N(X)` of polynomials which exchanges the parities the condition
  is `N² = 0` (`superpotentialDefect_complex_iff`). So `N` is the differential of a complex of
  trivial bundles, graded by the parity.
* `superpotentialDefect_factorization_iff` is an example with one even and one odd field.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial GaugeTheory Coefficients
open Defect.Intrinsic hiding polynomial
open scoped Classical

open GaugeDefect

section Superpotentials

variable {h t r s : ℕ} {β δ : Type} [Fintype β] [Fintype δ] {o : δ → Bool}

section Any

variable {q : β → Bool} {W : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) q) (hp : Homogeneous _ (h+r+(t+s)) W)

include hW hp in
/-- **Defects in theories with a superpotential.** The bulk has fields `X^i` of any parities, with
their momenta, and any operator `W` in the jets of the fields `X` as its density. Let there be a
topological direction along the defect. Let `A` be a matrix of operators in the jets of the fields
`X`. The density `± ∑ b_i A^i_j Y^j` defines a theory with a defect if and only if
`∑_j ± A^i_j A^j_k = 0`, with the signs of a graded matrix. The condition does not depend on `W`. -/
theorem superpotentialDefect_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    {A : Matrix δ δ (Alg (cotangentOdd (h+r) (t+s) q) (h+r))}
    (hA : ∀ i j, A i j ∈ baseJets (h+r) (t+s) q)
    (hA' : ∀ i j, Homogeneous _ ((o i).toNat + (o j).toNat + 1) (A i j)) :
    Consistent (cotangent (h+r) (t+s) q) (cotangent h t o) W
      (matrixDensity (cotangent (h+r) (t+s) q) o A 0) ↔
      ∀ i k, ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (A i j * A j k) = 0 := by
  let D : MatrixData (cotangent (h+r) (t+s) q) o (Set.range Sum.inl) :=
    ⟨A, 0, hA, zero_mem _, hA', Homogeneous.zero⟩
  have hm : TreeCoupled (cotangent (h+r) (t+s) q) W (Set.range Sum.inl) := by
    rw [← potentialData_density hW hp]
    exact treeCoupled_density _ subset_rfl
  have hB := superpotential (Defect.dim_pos hc) hW hp
  have h3 {W' : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hW' : W' = (potentialData hW hp).density)
      (hF : Homogeneous (cotangent (h+r) (t+s) q).odd (h+r+(t+s)) W')
      {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
      (cotangent (h+r) (t+s) q).evolution ((cotangent (h+r) (t+s) q).fieldVariation W')
        ((cotangent (h+r) (t+s) q).fieldVariation_parity (Defect.dim_pos hc) hF) x = 0 := by
    subst hW'
    exact (evolution_density _ hc hF hx).trans (potentialData_charge hW hp x)
  refine (D.consistent_iff hc hB (Nat.add_pos_right h ht) hm (.inl ht)).trans
    ((and_iff_left ?_).trans (forall_congr' fun i => forall_congr' fun k => ?_))
  · exact (congrArg _ (map_zero _)).trans (map_zero _)
  · rw [h3 (potentialData_density hW hp).symm hB.homogeneous (hA i k), eq_comm]

end Any

section Even

variable {W : Alg (cotangentOdd (h+r) (t+s) fun _ : β => false) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) fun _ : β => false) (hp : Homogeneous _ (h+r+(t+s)) W)

include hW hp in
/-- **Complexes on defects in theories of chiral multiplets.** Let the fields `X^i` of the bulk be
even, with any superpotential `W`, and let there be a topological direction along the defect. Let
`N(X)` be a matrix of polynomials which maps fields of one parity to fields of the other. The
density `± ∑ b_i N(X)^i_j Y^j` defines a theory with a defect if and only if `N² = 0`. -/
theorem superpotentialDefect_complex_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    {N : Matrix δ δ (MvPolynomial β ℂ)} (hN : ∀ i j, N i j ≠ 0 → o i ≠ o j) :
    Consistent (cotangent (h+r) (t+s) fun _ : β => false) (cotangent h t o) W
      (matrixDensity _ o (N.map (evenPolynomial (h+r) (t+s))) 0) ↔ N * N = 0 := by
  let n : MvPolynomial β ℂ →ₐ[ℂ] Alg (cotangentOdd (h+r) (t+s) fun _ : β => false) (h+r) :=
    evenPolynomial (h+r) (t+s)
  have h1 (w : MvPolynomial β ℂ) : n w ∈ baseJets (h+r) (t+s) fun _ : β => false := by
    refine Algebra.adjoin_mono ?_ (centralEval_mem _ even_commute w)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, 0, rfl⟩
  have h2 (w : MvPolynomial β ℂ) (h0 : n w = 0) : w = 0 := by
    have h3 := toPolynomial_central (H := h+r)
      (odd := cotangentOdd (h+r) (t+s) fun _ : β => false) (x := fun i => (.inl i, 0))
      (fun _ => rfl) (fun i j h => Sum.inl.inj (Prod.ext_iff.mp h).1) w
    exact h3.symm.trans ((congrArg _ h0).trans (map_zero _))
  have h3 (w : MvPolynomial β ℂ) : Homogeneous (cotangentOdd (h+r) (t+s) fun _ : β => false) 0
      (n w) :=
    (fixed_centralEval _ even_commute (reflectFields _ (h+r)) (fun i => (reflect_jet _ _ _).trans
      (one_smul ℂ _)) w).trans (one_smul ℂ _).symm
  have h4 (i j : δ) (h0 : N i j ≠ 0) : (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) = -1 := by
    have h5 := hN i j h0
    cases h6 : o i <;> cases h7 : o j <;> simp_all
  have h5 (i j : δ) : Homogeneous (cotangentOdd (h+r) (t+s) fun _ : β => false)
      ((o i).toNat + (o j).toNat + 1) (n (N i j)) := by
    by_cases h0 : N i j = 0
    · rw [h0, map_zero]
      exact Homogeneous.zero
    · exact (h3 _).congr (by rw [pow_succ, h4 i j h0]; norm_num)
  have h6 (i k : δ) : ∑ j, (-1 : ℂ) ^ ((o i).toNat + (o j).toNat) • (n (N i j) * n (N j k)) =
      -n ((N * N) i k) := by
    rw [Matrix.mul_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : N i j = 0
    · simp [h0]
    · rw [h4 i j h0, neg_one_smul, map_mul]
  refine (superpotentialDefect_iff hW hp hc ht (A := N.map n) (fun i j => h1 _) h5).trans
    ⟨fun h0 => Matrix.ext fun i k => h2 _ ?_, fun h0 i k => (h6 i k).trans ?_⟩
  · exact neg_eq_zero.mp ((h6 i k).symm.trans (h0 i k))
  · rw [h0, Matrix.zero_apply, map_zero, neg_zero]

include hW hp in
/-- **Matrix factorizations.** Let the defect have a topological direction, one even field `Y^0` and
one odd field `Y^1`, and let `f` and `g` be polynomials in the fields `X` of the bulk. The density
`± (b_0 f(X) Y^1 + b_1 g(X) Y^0)` defines a theory with a defect if and only if `f = 0` or `g = 0`.
This holds for every superpotential `W`. So if `W = f g ≠ 0`, this density, with nothing added to
it, does not define a theory with a defect. -/
theorem superpotentialDefect_factorization_iff (hc : 0 < r+s) (ht : 1 ≤ t)
    (f g : MvPolynomial β ℂ) :
    Consistent (cotangent (h+r) (t+s) fun _ : β => false) (cotangent h t ![false, true]) W
      (matrixDensity _ ![false, true] (!![0, f; g, 0].map (evenPolynomial (h+r) (t+s))) 0) ↔
      f = 0 ∨ g = 0 := by
  rw [superpotentialDefect_complex_iff hW hp hc ht]
  · constructor
    · intro h0
      have h1 := congrFun (congrFun h0 0) 0
      simpa [Matrix.mul_apply] using h1
    · intro h0
      have h1 : f * g = 0 := mul_eq_zero.mpr h0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h1, mul_comm g]
  · intro i j h0
    fin_cases i <;> fin_cases j <;> simp_all

end Even

end Superpotentials

end HTProof.Pairing.Examples
end
