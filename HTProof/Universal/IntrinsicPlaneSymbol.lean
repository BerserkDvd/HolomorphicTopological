module

public import HTProof.Universal.IntrinsicPlane
public import HTProof.Universal.GraphIPolynomial

/-!
# The plane-wave integral at fixed times is a polynomial in the momenta

Layer U, for statement U6 of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The momenta of a graph with bulk and defect edges are the tangential momenta of all vertices but the
last and the normal momenta of the bulk vertices (`Modes`). At zero shifts and fixed times the
density `faceDensity` on a face is the value of a homogeneous polynomial in the momenta
(`face_symbol`). Its degree is the number of the derivatives in the shifts plus `h` for each loop of
the tangential graph and `r` for each loop of the normal graph (`degree`). The integral over the
Schwinger times is treated in `IntrinsicProjective.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann MeasureTheory
variable {b k l p : ℕ} (A : Graph (n+1) (m+1)) (B : Graph (p+1) b)
  (j : Fin b ↪ Fin (m+1)) (t s : ℕ)
  (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin b × Fin r)
  (hg : A.Connected) (hb : B.Connected)

/-- The indices of the momenta: a vertex with a tangential holomorphic direction, or a vertex of the
normal graph with a normal holomorphic direction. The last vertex of each graph is at the origin and
has no momentum. -/
abbrev Modes (n p h r : ℕ) := (Fin n × Fin h) ⊕ (Fin p × Fin r)

/-- The values `lam` of the tangential and `mu` of the normal momenta as one function. -/
def momenta (lam : Fin n → Fin h → ℂ) (mu : Fin p → Fin r → ℂ) : Modes n p h r → ℂ :=
  Sum.elim (Function.uncurry lam) (Function.uncurry mu)

/-- The degree in the momenta for `k` tangential and `l` normal derivatives in the shifts. The
tangential graph has `n + 1` vertices and `m` edges, and the normal graph has `p + 1` vertices and
`b` edges. -/
def degree (n p m b h r k l : ℕ) :=
  (k + h*m - h*n) + (l + r*b - r*p)

include hg hb in
/-- **The density on a face is a homogeneous polynomial in the momenta**, at zero shifts and fixed
times, for connected graphs. -/
theorem face_symbol (e : Fin (m+1)) {x : Times m} (hx : x ∈ timeCube m) :
    ∃ P : MvPolynomial (Modes n p h r) ℂ, P.IsHomogeneous (degree n p (m+1) b h r k l) ∧
      ∀ lam mu, faceDensity A B j lam mu 0 0 q u t s e x =
        MvPolynomial.eval (momenta lam mu) P := by
  let y := faceTimes e x
  have hy : ∀ i, 0 < y i := faceTimes_pos e hx
  have hv : ∀ i, 0 < (y ∘ j) i := fun i => hy _
  choose P hP hp using fun K => A.coeff_omegaD_polynomial hg t K q hy
  choose Q hQ hq using fun U => B.coeff_omegaD_polynomial hb s U u hv
  let c := fun K U => coeff Finset.univ (θ e * (monomial K * Grassmann.ext j (monomial U)))
  let f : Fin n × Fin h → Modes n p h r := Sum.inl
  let g : Fin p × Fin r → Modes n p h r := Sum.inr
  refine ⟨∑ K, ∑ U, MvPolynomial.C (c K U) * (MvPolynomial.rename f (P K) *
    MvPolynomial.rename g (Q U)),?_,fun lam mu => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun K _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun U _ => ?_
    have h1 := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := f) (hP K)
    have h2 := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := g) (hQ U)
    simpa [degree] using (MvPolynomial.isHomogeneous_C (Modes n p h r) (c K U)).mul (h1.mul h2)
  · have hex {a : ℕ} (w : Grassmann (Fin a)) : w = ∑ I, coeff I w • monomial I :=
      (monomial.sum_repr w).symm
    rw [faceDensity,omega,hex (A.omegaD t lam 0 q y),hex (B.omegaD s mu 0 u (y ∘ j))]
    simp only [map_sum,Finset.sum_mul,Finset.mul_sum,map_smul,smul_mul_assoc,mul_smul_comm,
      smul_eq_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_rename]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun U _ => ?_
    rw [hp K lam,hq U mu,mul_left_comm,← mul_assoc,mul_comm]
    rfl

end HTProof.Graph.Defect.Intrinsic
end
