module

public import HTProof.Universal.IntrinsicPlaneRank
public import HTProof.Universal.IntrinsicPlaneSymbol
public import HTProof.Universal.IntrinsicTest

/-!
# The plane-wave integral is a polynomial in the momenta

Layer U, for statement U6 of `SPEC.md` with a defect (section 7).

At zero shifts the plane-wave integral `planeWeight` of a graph with bulk and defect edges is the
value of a homogeneous polynomial in the tangential and the normal momenta, of the degree `degree`.
The theorem `polynomial` proves this if the tangential and the normal graph are connected, the
normal graph has an edge, and the inequality `Rank` holds. At fixed times the integrand is such a
polynomial, and it can be integrated over the Schwinger times because the integrals converge
absolutely for all momenta.

For a connected graph with vertices on the defect and in the bulk, and for a positive codimension of
the defect, the inequality `Rank` need not be assumed (`projective`): it holds if the product of the
propagators is not identically zero.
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

include hg hb in
/-- **The plane-wave integral is a homogeneous polynomial in the momenta**, at zero shifts, for
connected graphs which satisfy the inequality `Rank`, if the normal graph has an edge. -/
theorem polynomial (hp : 0 < b) (hr : Rank A B j (h+t) (r+s)) :
    ∃ P : MvPolynomial (Modes n p h r) ℂ, P.IsHomogeneous (degree n p (m+1) b h r k l) ∧
      ∀ lam mu, planeWeight A B j lam mu 0 0 q u t s =
        MvPolynomial.eval (momenta lam mu) P := by
  have hface (e : Fin (m+1)) : ∃ P : MvPolynomial (Modes n p h r) ℂ,
      P.IsHomogeneous (degree n p (m+1) b h r k l) ∧
      ∀ lam mu, ∫ x in timeCube m, faceDensity A B j lam mu 0 0 q u t s e x =
        MvPolynomial.eval (momenta lam mu) P := by
    let f := fun x : Times m => if hx : x ∈ timeCube m then
      (face_symbol A B j t s q u hg hb e hx).choose else 0
    have hh (x : Times m) : (f x).IsHomogeneous (degree n p (m+1) b h r k l) := by
      unfold f
      split
      · rename_i hx
        exact (face_symbol A B j t s q u hg hb e hx).choose_spec.1
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have he (x) (hx : x ∈ timeCube m) (lam mu) :
        faceDensity A B j lam mu 0 0 q u t s e x = MvPolynomial.eval (momenta lam mu) (f x) := by
      simp only [f,hx,↓reduceDIte]
      exact (face_symbol A B j t s q u hg hb e hx).choose_spec.2 lam mu
    have hi (v : Modes n p h r → ℂ) :
        Integrable (fun x => MvPolynomial.eval v (f x)) (volume.restrict (timeCube m)) := by
      let lam := fun i a => v (.inl (i,a))
      let mu := fun i a => v (.inr (i,a))
      have hv : momenta lam mu = v := by funext i; cases i <;> rfl
      refine (u6 A B j lam mu 0 0 q u hg hb hp hr e).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_timeCube] with x hx
      exact (he x hx lam mu).trans (by rw [hv])
    obtain ⟨P,hP,hv⟩ := exists_integral_polynomial (volume.restrict (timeCube m)) _ f hh hi
    refine ⟨P,hP,fun lam mu => ?_⟩
    rw [← hv]
    exact setIntegral_congr_fun measurableSet_timeCube fun x hx => he x hx lam mu
  choose P hP hv using hface
  refine ⟨∑ e, P e,MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => hP e,fun lam mu => ?_⟩
  rw [planeWeight,map_sum]
  exact Finset.sum_congr rfl fun e _ => hv e lam mu

/-- At zero shifts the plane-wave integral of a connected graph with vertices on the defect and in
the bulk is a homogeneous polynomial in the momenta, if the codimension of the defect is positive
and the product of the propagators is not identically zero. -/
theorem projective {D : Finset (Fin (n+1))} {A : Graph (n+1) (m+1)}
    {E : Finset (Fin (m+1))} (had : E ⊆ A.edgeSet D) (hc : 0 < r+s)
    (ha : A.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    {x : X (n+1) (m+1) h t r s} (hx : On D x) (hp : ∀ e, 0 < x.2 e)
    {z : Fin (m+1) → Fin (h+r) → ℂ} (hn : product D A E h t r s z x ≠ 0)
    (v : Fin l → Fin (A.edgeSet D)ᶜ.card × Fin r) :
    ∃ P : MvPolynomial (Modes n Dᶜ.card h r) ℂ,
      P.IsHomogeneous (degree n Dᶜ.card (m+1) (A.edgeSet D)ᶜ.card h r k l) ∧
      ∀ lam mu, planeWeight A (A.contract D) (clocks D A) lam mu 0 0 q v t s =
        MvPolynomial.eval (momenta lam mu) P := by
  rw [selection D A hx hp hc z had hn] at hn
  exact polynomial A (A.contract D) (clocks D A) t s q v ha (A.connected_contract D ha hd)
    (bulk_edges D A ha hd hu) (plane_rank (rank D hx hp hn))

end HTProof.Graph.Defect.Intrinsic
end
