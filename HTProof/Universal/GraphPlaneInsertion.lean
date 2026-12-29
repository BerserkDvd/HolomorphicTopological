module

public import HTProof.Universal.GraphPlaneOperator
public import HTProof.Universal.GraphPlaneWeight

/-!
# Evaluation of the integral for a Laman pair

Layer U, statement U7. Fubini applies to each marked term by absolute
convergence of the limiting corner. First integrate the inner ratios
and sum over the lower mark. The remaining integral is the polynomial
operator applied to the projective weight of the quotient.
-/

@[expose] public section

namespace HTProof.Graph.Split

open MeasureTheory BoxTrace Grassmann Function

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)
  (lam : Fin n → Fin H → ℂ) (l : List (Fin (a + 1) × Fin H)) (w : List (Fin b × Fin H))

theorem scaled_rayDensity (p : ↥E → (Fin m → ℝ) → ℂ) (c : ℂ) (t : ↥(Eᶜ) → ℝ) :
    rayDensity (S := E) (fun e u => c * p e u) t = c * rayDensity p t := by
  simp only [rayDensity, integrateRatios, integral_const_mul, Finset.mul_sum]

include hE

theorem planePair_integral (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (h : S.InBlockOrder) (hin : S.inner.Connected) (hl : S.inner.Laman H T)
    (hout : S.outer.Connected) (c : ℂ) (i : Fin b)
    (hint : ∀ e ∈ E, IntegrableOn (fun u => c * S.planePair T lam 0 l w (S.eout i) e u)
      (cube _ 1)) :
    (∑ e ∈ E, ∫ u in cube _ 1, c * S.planePair T lam 0 l w (S.eout i) e u) =
      c * (-1 : ℂ) ^ pairExponent H T a r E *
        ∫ t in timeCube b, coeff Finset.univ (θ i * S.outer.omegaP T (lam ∘ S.vout) 0
          (S.pairPolynomial T lam l w) (update t i 1)) := by
  let p := fun (e : ↥E) u => S.planePair T lam 0 l w (S.eout i) e u
  have he := (rayDensity_cube (p := fun e u => c * p e u) (fun e => hint e e.prop)).2
  rw [← Finset.sum_attach E, Finset.attach_eq_univ, ← he,
    ← integral_cube_equiv (S.exteriorEquiv hE), ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun t ht => ?_
  rw [scaled_rayDensity]
  have hp : S.exteriorTimes hE t ∈ timeCube b := fun j _ => ht (S.exteriorEquiv hE j) (Set.mem_univ _)
  have hj := S.planePair_inner_I hE T lam 0 l w hi ho h i t
  rw [show ((0 : Fin (m + 1) → Fin H → ℂ) ∘ S.ein) = 0 from rfl,
    S.pairOperator_density hin hl hout lam l w i hp] at hj
  rw [mul_assoc]
  exact congrArg (c * ·) hj

theorem planePair_sum (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (h : S.InBlockOrder) (hin : S.inner.Connected) (hl : S.inner.Laman H T)
    (hout : S.outer.Connected) (c : ℂ)
    (hint : ∀ i ∈ Eᶜ, ∀ e ∈ E, IntegrableOn (fun u => c * S.planePair T lam 0 l w i e u)
      (cube _ 1)) :
    (∑ i ∈ Eᶜ, ∑ e ∈ E, ∫ u in cube _ 1, c * S.planePair T lam 0 l w i e u) =
      c * (-1 : ℂ) ^ pairExponent H T a r E *
        S.outer.projectiveWeight T (lam ∘ S.vout) (S.pairPolynomial T lam l w) := by
  rw [← Finset.sum_attach Eᶜ, Finset.attach_eq_univ, ← (S.exteriorEquiv hE).sum_comp,
    projectiveWeight_box, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    S.planePair_integral hE lam l w hi ho h hin hl hout c i
      (hint _ (Finset.mem_compl.mpr (S.outer_not_mem hE i)))

end HTProof.Graph.Split
