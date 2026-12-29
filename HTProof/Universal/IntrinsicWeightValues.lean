module

public import HTProof.Universal.IntrinsicWeightWhole

/-!
# Values of the weights of the graphs with a defect

Layer U, for statement D8 of `SPEC.md`. At fixed times the integral of the plane waves over the
positions converges absolutely (`waveDensity_integrable`), and the weight of a graph which is not
tight is zero (`planeWeight_zero`). The weights in the order of `SPEC.md` are compared with the
integrals in separated directions (`relativeWeight_eq`), and they are the values of a unique
polynomial in the momenta (`relativePoly_unique`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic

open Grassmann GraphDir MeasureTheory MvPolynomial
open scoped Classical

section Wave

variable {n m k l h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m)
variable (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ) (q : Fin k → Fin m × Fin h)
  (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
variable (hg : G.Connected) (hd : D.Nonempty) (K : Finset (Fin m)) {τ : Times m} (hτ : ∀ e, 0 < τ e)
include hg hd hτ

/-- At fixed times the integral of the plane waves over all positions converges absolutely. -/
theorem waveDensity_integrable :
    Integrable (fun z => waveDensity D G h t r s lam mu q w K z τ) volume :=
  ((integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    insert_product D G lam mu q w hg hd hτ _ _ _).const_mul _).congr
      (.of_forall fun z => (waveDensity_sum D G lam mu q w K z hτ).symm)

end Wave

variable {n m k l h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) (m+1))
variable (hg : G.Connected) (hd : D.Nonempty)

section Values

variable (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ) (q : Fin k → Fin (m+1) × Fin h)
  (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
include hg hd

/-- The integral vanishes if the graph is not tight. -/
theorem planeWeight_zero (hl : ¬ Laman D G (G.edgeSet D) h t r s) :
    planeWeight G (G.contract D) (clocks D G) lam mu 0 0 q w t s = 0 := by
  by_contra hn
  refine hl ⟨tight G t s q hd w lam mu 0 0 hn, rfl, ?_⟩
  rcases point_or_zero D G (t := t) (s := s) hg hd q w with ⟨z, hz, hp⟩ | hz
  · exact sparse D G _ hz 0 (on_ambient D z) hp
  · exact absurd (Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      hz e x hx lam mu) hn

end Values

end HTProof.Graph.Defect.Intrinsic

namespace HTProof.Graph.Defect.Intrinsic

open Grassmann GraphDir MeasureTheory MvPolynomial
open scoped Classical

variable {n m k h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) (m+1))
variable (hg : G.Connected) (hd : D.Nonempty)

section Compare

include hg hd

/-- The integral in the order of `SPEC.md` and the integral with separated directions differ by an
explicit sign. -/
theorem relativeWeight_eq {u : Fin k → Fin (m+1) × Fin (h+r)}
    (hx : ProperShifts D G (List.ofFn u)) (lam : Fin (n+1) → Fin (h+r) → ℂ) :
    vertexFactor h * wholeSign D h t r s * relativeWeight D G u lam t s =
      weightConst D G h t r s * planeWeight G (G.contract D) (clocks D G) (tangentMomenta lam)
        (normalMomenta D lam) 0 0 (tangentShifts (List.ofFn u)).get
          (normalShifts D G (List.ofFn u)).get t s := by
  rw [relativeWeight, planeWeight, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_timeCube fun x hy =>
    relativeDensity_eq D G hg hd hx lam e hy

end Compare

variable (hu : Dᶜ.Nonempty) (u : Fin k → Fin (m+1) × Fin (h+r))
include hg hd hu

/-- The values of the operator `integralPoly` at the momenta of all vertices, for every connected
graph with both kinds of vertices. -/
theorem eval_relative (lam : Fin (n+1) → Fin (h+r) → ℂ) :
    eval (fun i => lam i.1 i.2) (integralPoly D G (G.edgeSet D) u t s) =
      vertexFactor h * wholeSign D h t r s * relativeWeight D G u lam t s := by
  by_cases hx : ProperShifts D G (List.ofFn u)
  swap
  · rw [integralPoly, ite_eq_right fun hh => hx hh.2, map_zero, relativeWeight]
    simp only [relativeOmega_improper D G hx, mul_zero, map_zero, integral_zero,
      Finset.sum_const_zero]
  rw [relativeWeight_eq D G hg hd hx]
  by_cases hl : Laman D G (G.edgeSet D) h t r s
  · have hm : (fun i : Fin (n+1) × Fin (h+r) => lam i.1 i.2) ∘ modeIndex D h r =
        momenta (tangentMomenta lam) (normalMomenta D lam) := by
      funext i
      rcases i with i | i <;> rfl
    rw [integralPoly, ite_eq_left ⟨hl, hx⟩, smul_eval, eval_rename, hm,
      eval_weightPoly D G hg hd hu]
  · rw [integralPoly_zero u hl, map_zero, planeWeight_zero D G hg hd _ _ _ _ hl, mul_zero]

include hg hd hu

/-- The values of the polynomial are the integrals of the plane waves. -/
theorem eval_relativePoly (lam : Fin (n+1) → Fin (h+r) → ℂ) :
    eval (fun i => lam i.1 i.2) (relativePoly D G u t s) = relativeWeight D G u lam t s := by
  rw [relativePoly, smul_eval, eval_relative D G hg hd hu, inv_mul_cancel_left₀ (wholeFactor_ne D)]

/-- It is the only polynomial with these values. -/
theorem relativePoly_unique {P : Momenta (n+1) h r} (hP : ∀ lam : Fin (n+1) → Fin (h+r) → ℂ,
    eval (fun i => lam i.1 i.2) P = relativeWeight D G u lam t s) :
    P = relativePoly D G u t s :=
  MvPolynomial.funext fun v => (hP fun i a => v (i, a)).trans
    (eval_relativePoly D G hg hd hu u fun i a => v (i, a)).symm

end HTProof.Graph.Defect.Intrinsic

end
