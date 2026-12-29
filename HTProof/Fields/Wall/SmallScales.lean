module

public import HTProof.Fields.Wall.SideIntegral
public import HTProof.Fields.Wall.WallSums

/-!
# The sums for a wall at small scales

Layer D, for statement D13 of `SPEC.md`. For `L → 0` only the graphs without edges contribute to the
sums over graphs for a wall. Let the words of a bulk family `b₀` be integrated over the half space
below the wall and the words of a bulk family `b₁` over the half space above it (`sides`). Then the
action tends to the sum of the integrals of the two families over their half spaces and of the
integral of the family on the wall (`action_small`).
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- The value at scale zero of a graph with step functions: a graph with edges gives zero. -/
def TestIntegral.bareWith {h t : ℕ} (s : Steps) : TestIntegral (h+0) (t+1) → ℂ
  | .vertex a _ => vertexIntegral (stepMap s 1 a)
  | .edges .. => 0

namespace Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData Filter Topology
open Graph.Defect.Intrinsic (Series)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)

/-- **The step functions for two bulk families**: the words of the first family are integrated over
the half space below the wall, and the words of the second one over the half space above it. -/
def sides (b₀ b₁ : Family ι (h+0) R) : (b₀.add b₁).Index → Bool → ℂ :=
  Sum.elim (fun _ r => if r = false then 1 else 0) fun _ r => if r = true then 1 else 0

variable (b₀ b₁ : Family ι (h+0) R)

/-- **The graphs with a single vertex in the bulk** give the integrals of the two families over
their half spaces. Here `I` is the value or another function of graphs which agrees with it for a
single vertex. -/
theorem vertex_sides {I : (Fin 1 → (b₀.add b₁).Index) → TestIntegral (h+0) (t+1) → ℂ}
    (hI : ∀ e a ha, I e (.vertex a ha) =
      vertexIntegral (stepMap (tupleSteps (sides b₀ b₁) e) 1 a)) :
    ∑ i, IntegralSum.value (I fun _ => i)
        (φ.vertexTerm ((b₀.add b₁).coeff i) ((b₀.add b₁).word i)) =
      (G.sideIntegral φ false).rTensor R (b₀.value G) +
        (G.sideIntegral φ true).rTensor R (b₁.value G) := by
  have h1 (i : (b₀.add b₁).Index) := G.stepIntegral_word (sides b₀ b₁ i) φ (I := I fun _ => i)
    (fun a ha => (hI _ a ha).trans (congrArg vertexIntegral (funext fun x => by
      simp [stepMap, weightMap, Steps.weight, tupleSteps]))) ((b₀.add b₁).coeff i)
        ((b₀.add b₁).word i)
  have h2 (u : In G.odd (h+0) →ₗ[ℂ] Grassmann σ) (b : Family ι (h+0) R) :
      u.rTensor R (b.value G) = ∑ k, u (G.wordClass (b.word k)) ⊗ₜ[ℂ] b.coeff k :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => LinearMap.rTensor_tmul _ _ _ _)
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, h2]
  exact Fintype.sum_sum_type _

/-- At scale zero only the graphs with a single vertex contribute to the sum over the graphs with
vertices in the bulk only. -/
theorem graphSum_bare (w : ℕ → ℂ) (N : ℕ) :
    graphSum G φ ℏ (b₀.add b₁)
        (fun _ e => TestIntegral.bareWith (tupleSteps (sides b₀ b₁) e)) w N =
      w 0 • ((G.sideIntegral φ false).rTensor R (b₀.value G) +
        (G.sideIntegral φ true).rTensor R (b₁.value G)) := by
  have h1 := vertex_sides φ b₀ b₁
    (I := fun e => TestIntegral.bareWith (tupleSteps (sides b₀ b₁) e)) fun _ _ _ => rfl
  refine (congrArg₂ (· + ·) (congrArg _ h1) (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _)
  refine (congrArg _ (Finset.sum_eq_zero fun e _ => ?_)).trans (smul_zero _)
  change IntegralSum.value (TestIntegral.bareWith (tupleSteps (sides b₀ b₁) e))
    (tupleSum G φ ℏ (b₀.add b₁) w (n := k+1) e) = 0
  rw [IntegralSum.value_eq, sum_supported (tupleSum_supported G φ ℏ (b₀.add b₁) w (n := k+1) e)
    (f' := fun _ => 0) fun d hd => ?_]
  · exact Finset.sum_eq_zero fun d _ => zero_smul _ _
  cases d with
  | vertex a ha => exact absurd (show 1 = k+1+1 from hd) (by omega)
  | edges => rfl

variable (y : Family (Label ι κ 0) h R) (hd : 0 < h+t)
  {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) (N : ℕ)

include hd

/-- **The action at small scales**: it tends to the integral of the first family over the half space
below the wall, plus the integral of the second family over the half space above the wall, plus the
integral of the third family over the wall. -/
theorem action_small :
    Tendsto (fun L => p (action φ ψ ℏ (b₀.add b₁) (sides b₀ b₁) y N L)) (𝓝[>] 0)
      (𝓝 (p ((G.sideIntegral φ false).rTensor R (b₀.value G) +
        (G.sideIntegral φ true).rTensor R (b₁.value G) +
          (integral G.odd A φ ψ).rTensor R (y.value (theory G.odd A 0))))) := by
  have h1 := ((graphSum_limit G φ ℏ (b₀.add b₁) (wickOrder (h+0+(t+1))) N (l := 𝓝[>] (0 : ℝ))
    (I₀ := fun _ e => TestIntegral.bareWith (tupleSteps (sides b₀ b₁) e)) (fun n e d => by
      cases d <;> exact TestIntegral.step_small _ _) p).add
    (graphSum_limit (theory G.odd A 0) (test G.odd A φ ψ) ℏ y (wickOrder (h+t)) N
      (fun n e d => d.small hd) p)).add
    (mixedSum_limit φ ψ ℏ (b₀.add b₁) y (wickOrientation h t 0 1) N (I₀ := fun _ _ _ => 0)
      (I := fun L _ e d => d.valueWith (stepMap (mixedSteps _ (sides b₀ b₁) y e)) L)
      (fun n e d _ => d.step_small _) p)
  have h2 : mixedSum φ ψ ℏ (b₀.add b₁) y (fun _ _ _ => 0) (wickOrientation h t 0 1) N = 0 := by
    have h4 (x : Series h t 0 1 (Response σ R)) : Series.eval (fun _ => 0) x = 0 :=
      Finset.sum_eq_zero fun d _ => zero_smul ℂ (x d)
    simp only [mixedSum, h4, Finset.sum_const_zero, smul_zero]
  rw [graphSum_bare, graphSum_const, weightedExpansion_bare, wickOrder_zero, wickOrder_zero,
    one_smul, one_smul, h2, map_zero] at h1
  refine (h1.congr fun L => ?_).trans_eq (congrArg 𝓝 ((add_zero _).trans (map_add p _ _).symm))
  rw [← map_add, ← map_add]
  rfl

end Pairing.Defect.Intrinsic.Wall
end HTProof
end
