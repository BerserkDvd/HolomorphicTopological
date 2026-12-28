module

public import HTProof.Analysis.BoxMajorant
public import HTProof.Universal.GraphBoxTrace

/-!
# Pointwise collision limits suffice for the proper traces

Layer U, statements U7 and U8(d). Pull the inner times back to the unit box.
All other times remain in fixed intervals away from zero. The ordered-time
bound supplies an integrable majorant for any set of inner edges.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ} {x y : Fin (m + 1) → ℝ} {e : Fin (m + 1)}
  {a : Form (Fin n → Space H T) (PosDir n H T)}

variable (G : Graph n (m + 1))

/-- Control the pulled-back face without requiring the marked time to
dominate the exterior times. -/
theorem Graph.ray_bound (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (hv : Valid L x y) (e : Fin (m + 1)) :
    ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (ratios x y e) ∧
      ∀ r : ℝ, 0 < r → r ≤ L → ∀ u ∈ ratios x y e, ‖ray (face (G.wD a q)) x e r u‖ ≤ B u := by
  exact BoxTrace.ray_bound _ (G.bound_marked hG hd ha q hL) hL hv e

theorem Graph.tendsto_inner_of_ray (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (hv : Valid L x y)
    (p : Fin (m + 1) → (Fin m → ℝ) → ℂ)
    (hp : ∀ e ∈ zeros x, ∀ u ∈ ratios x y e,
      Tendsto (fun r => ray (face (G.wD a q)) x e r u) (𝓝[>] 0) (𝓝 (p e u))) :
    Tendsto (inner (face (G.wD a q)) x y) (𝓝[>] 0)
      (𝓝 (∑ e ∈ zeros x, ∫ u in ratios x y e, p e u)) := by
  exact BoxTrace.tendsto_inner_of_ray _ (G.bound_marked hG hd ha q hL)
    (fun e _ hr _ => G.continuousOn_face hG ha q e hr) hL hv p hp

end HTProof
