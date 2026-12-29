module

public import HTProof.Universal.GraphPlaneScale
public import HTProof.Universal.GraphSplitOperators

/-!
# Localization with prescribed edge currents

Layer U, statement U7. Express the plane-wave coefficient
using the response matrix. At a split, the quotient sees the original
outer sources and the induced graph sees the inner sources reduced
by the net quotient current at each inner vertex.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology

variable {n M s r a b H T k : ℕ}

noncomputable def edgeCurrent (B : Fin M → Fin n → ℂ) (lam : Fin n → Fin H → ℂ)
    (e : Fin M) (c : Fin H) : ℂ :=
  ∑ v, B e v * lam v c

noncomputable def shiftWeight (z : Fin M → Fin H → ℂ) (q : Fin k → Fin M × Fin H)
    (J : Fin M → Fin H → ℂ) : ℂ :=
  Complex.exp (-(∑ e, ∑ c, z e c * J e c)) * ∏ i, -J (q i).1 (q i).2

noncomputable def currentProduct (D : Finset (Slot M H T)) (J : Fin M → Fin H → ℂ) : ℂ :=
  ∏ j ∈ holPart D, J j.1 j.2

theorem coeff_omegaD_response (G : Graph (n + 1) M) (hg : G.Connected)
    (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ) (z : Fin M → Fin H → ℂ)
    (q : Fin k → Fin M × Fin H) {t : Fin M → ℝ} (ht : ∀ i, 0 < t i)
    {B : Fin M → Fin n → ℂ} (hB : G.IsResponse t B) :
    Grassmann.coeff K (G.omegaD T lam z q t) =
      shiftWeight z q (edgeCurrent B lam) * ∑ D : Finset (Slot M H T),
        (G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n M H T) D * slotWeight D t) *
          (currentProduct D (edgeCurrent B lam) * G.sMoment H (realPart D) t) := by
  obtain ⟨x,hx,hk⟩ := G.exists_kirchhoff (T := T) hg lam ht
  rw [G.coeff_omegaD_localized hg K lam z q ht x hx hk]
  simp only [zDot, zFactor, hB.yCoord_eq, hk]
  rfl

theorem continuous_shiftWeight (z : Fin M → Fin H → ℂ) (q : Fin k → Fin M × Fin H) :
    Continuous (shiftWeight z q) := by
  unfold shiftWeight
  fun_prop

theorem continuous_currentProduct (D : Finset (Slot M H T)) :
    Continuous (currentProduct D) := by
  unfold currentProduct
  fun_prop

namespace Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)
  {u : Fin a → ℝ} {τ : Fin b → ℝ}
  {B : Fin a → Fin s → ℂ} {D : Fin b → Fin r → ℂ}

/-- The shift of the inner sources by the exterior currents. -/
noncomputable def effectiveMomentum (D : Fin b → Fin r → ℂ)
    (lam : Fin n → Fin H → ℂ) (v : Fin s) (c : Fin H) : ℂ :=
  lam (S.vin v) c - ∑ j, (G.incidence (S.eout j) (S.vin v) : ℂ) *
    edgeCurrent D (lam ∘ S.vout) j c

noncomputable def splitCurrent (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (lam : Fin n → Fin H → ℂ) : Fin M → Fin H → ℂ :=
  S.mergeT (edgeCurrent B (S.effectiveMomentum D lam)) (edgeCurrent D (lam ∘ S.vout))

theorem tendsto_edgeCurrent (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hg : G.Connected) (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    {A : ℝ → Fin M → Fin n → ℂ}
    (hA : ∀ ε : ℝ, 0 < ε → G.IsResponse (S.mergeT (ε ^ 2 • u) τ) (A ε))
    (lam : Fin n → Fin H → ℂ) :
    Tendsto (fun ε => edgeCurrent (A ε) lam) (𝓝[>] 0)
      (𝓝 (S.splitCurrent B D lam)) := by
  refine tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun c => ?_
  have he : S.splitCurrent B D lam e c =
      ∑ v, S.limitResponse B D e v * lam v c := by
    rw [S.sum_limitResponse B D e (fun v => lam v c)]
    unfold splitCurrent mergeT limitCurrent
    cases S.edge e <;> rfl
  rw [he]
  exact tendsto_finsetSum _ fun v _ =>
    (S.tendsto_response hin hout hg hu hτ hB hD hA e v).mul_const _

end Split

end HTProof.Graph
