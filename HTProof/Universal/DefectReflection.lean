module

public import HTProof.Universal.GraphOddLoops
public import HTProof.Universal.IntrinsicWeightWhole

/-!
# Reflection in a topological direction normal to a defect

Layer U, statement U6 for section 7 of `SPEC.md`. Let there be a topological direction normal to the
defect. The reflection of this direction multiplies the integral `I_Γ` of a graph with `x` bulk
edges and `b` bulk vertices by `(-1)^(x+b)`: each bulk propagator changes its sign, and so does the
volume form of each bulk vertex. So the weights of the graphs with odd `x + b` are zero
(`relativePoly_reflection`).

In the proof the integral over the positions contains, as a factor, the plane-wave integral of the
bulk edges in the normal directions, with all points of the defect at the origin. For odd `x + b`
this factor vanishes by the reflection for graphs without a defect (`Graph.omegaD_odd`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open MvPolynomial MeasureTheory
open scoped Classical

variable {n m k h t r s : ℕ} {D : Finset (Fin (n+1))}

/-- The integral over the times vanishes, because the integral over the normal positions does. -/
theorem planeWeight_reflection {l : ℕ} {Γ : Graph (n+1) (m+1)} (hs : 0 < s)
    (ho : Odd ((Γ.edgeSet D)ᶜ.card + Dᶜ.card)) (lam : Fin n → Fin h → ℂ)
    (mu : Fin Dᶜ.card → Fin r → ℂ) (q : Fin k → Fin (m+1) × Fin h)
    (w : Fin l → Fin (Γ.edgeSet D)ᶜ.card × Fin r) :
    planeWeight Γ (Γ.contract D) (clocks D Γ) lam mu 0 0 q w t s = 0 := by
  refine Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  rw [faceDensity, omega, omegaD_odd (Γ.contract D) hs ho mu 0 w
    (t := faceTimes e y ∘ clocks D Γ) fun i => faceTimes_pos e hy _, map_zero, mul_zero, mul_zero,
    map_zero]

/-- **Reflection.** If the defect has a topological normal direction, the weight of a graph is zero
if the number of bulk edges plus the number of bulk vertices is odd. -/
theorem relativePoly_reflection {Γ : Graph (n+1) m} (hs : 0 < s)
    (ho : Odd ((Γ.edgeSet D)ᶜ.card + Dᶜ.card)) (u : Fin k → Fin m × Fin (h+r)) :
    relativePoly D Γ u t s = 0 := by
  have h1 : integralPoly D Γ (Γ.edgeSet D) u t s = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      refine ite_eq_right_iff.mpr fun _ => ?_
      have hP : weightPoly D Γ t s (tangentShifts (List.ofFn u)).get
          (normalShifts D Γ (List.ofFn u)).get = 0 := by
        refine MvPolynomial.funext fun x => ?_
        have h2 := Classical.epsilon_spec (p := fun P => ∀ lam mu,
          planeWeight Γ (Γ.contract D) (clocks D Γ) lam mu 0 0 (tangentShifts (List.ofFn u)).get
            (normalShifts D Γ (List.ofFn u)).get t s = eval (momenta lam mu) P)
              ⟨0, fun lam mu => (planeWeight_reflection hs ho lam mu _ _).trans (map_zero _).symm⟩
        rw [← momenta_eta x]
        exact ((h2 _ _).symm.trans (planeWeight_reflection hs ho _ _ _ _)).trans (map_zero _).symm
      rw [hP, map_zero, smul_zero]
  rw [relativePoly, h1, smul_zero]

end HTProof.Graph.Defect.Intrinsic
end
