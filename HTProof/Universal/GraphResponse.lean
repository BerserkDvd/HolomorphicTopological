module

public import HTProof.Universal.GraphSplitKirchhoff
public import HTProof.Universal.GraphTestLift

/-!
# From edge factors to relative holomorphic derivatives

Layer U, statement U8(d). Holding the ratios of the times fixed, express each
current as a linear combination of the net currents at all but the last vertex.
The same coefficients express the insertion of a function `y` as a linear
combination of Wirtinger derivatives on the test, at every overall scale.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ} {t : Fin m → ℝ} {B : Fin m → Fin n → ℂ}

variable (G : Graph (n + 1) m)

/-- The matrix sending net currents at the non-root vertices to edge currents. -/
def Graph.IsResponse (t : Fin m → ℝ) (B : Fin m → Fin n → ℂ) : Prop :=
  ∀ (p : Fin n → ℂ) e, G.current t p e = ∑ v, B e v * G.kirchhoff t p v

theorem Graph.exists_response (hG : G.Connected) (ht : ∀ e, 0 < t e) :
    ∃ B, G.IsResponse t B := by
  let A := LinearEquiv.ofBijective (G.kirchhoff t)
    ⟨G.kirchhoff_injective hG ht, LinearMap.surjective_of_injective (G.kirchhoff_injective hG ht)⟩
  let J : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ := fun e =>
    { toFun := fun p => G.current t p e
      map_add' := fun p q => G.current_add t p q e
      map_smul' := fun c p => G.current_smul t c p e }
  let L := fun e => (J e).comp A.symm.toLinearMap
  refine ⟨fun e v => L e (Pi.basisFun ℂ (Fin n) v), fun p e => ?_⟩
  have h := congrArg (L e) ((Pi.basisFun ℂ (Fin n)).sum_repr (A p))
  rw [map_sum] at h
  have he : L e (A p) = G.current t p e := by
    unfold L
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, A.symm_apply_apply]
    rfl
  rw [he] at h
  rw [← h]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

variable {G : Graph (n + 1) m}

/-- The response only depends on the ratios of the Schwinger times. -/
theorem Graph.IsResponse.scale (hB : G.IsResponse t B) (L : ℝ) :
    G.IsResponse (L • t) B := by
  have hc (p : Fin n → ℂ) (e : Fin m) :
      G.current (L • t) p e = G.current t p e / (L : ℂ) := by
    rw [Graph.current, Graph.current, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      mul_comm (L : ℂ), div_mul_eq_div_div]
  intro p e
  rw [hc, hB p e, Finset.sum_div]
  simp only [Graph.kirchhoff_eq_sum_current, hc, ← mul_div_assoc, ← Finset.sum_div]

theorem Graph.yCoord_current (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x : Fin n → Space H T) (t : Fin m → ℝ) :
    yCoord a (G.anchoredEdgeMap e (x, t)) =
      G.current t (fun v => (starRingEnd ℂ) ((x v).1 a)) e := by
  rw [G.yCoord_anchored, Graph.current, map_sum]
  simp only [map_mul, Complex.conj_ofReal]

theorem Graph.IsResponse.yCoord_eq (hB : G.IsResponse t B) (e : Fin m) (a : Fin H)
    (x : Fin n → Space H T) :
    yCoord a (G.anchoredEdgeMap e (x, t)) = ∑ v, B e v * G.shiftFun v a (x, t) := by
  simp only [Graph.shiftFun, G.yCoord_current]
  exact hB _ e

theorem Graph.IsResponse.lift_yCoord (hB : G.IsResponse t B) (e : Fin m) (a : Fin H)
    (x : Fin (n + 1) → Space H T) :
    yCoord a (G.lift.anchoredEdgeMap e (x, t)) =
      ∑ v : Fin n, B e v * G.lift.shiftFun v.castSucc a (x, t) := by
  let y := fun v : Fin n => x v.castSucc - x (Fin.last n)
  have hpos (v : Fin (n + 1)) : anchorPos n H T y v = x v - x (Fin.last n) := by
    refine Fin.lastCases ?_ (fun i => anchorPos_castSucc y i) v
    rw [anchorPos_last, sub_self]
  have he (i : Fin m) : G.lift.anchoredEdgeMap i (x, t) = G.anchoredEdgeMap i (y, t) := by
    rw [G.lift_anchoredEdgeMap, G.edgeMap_apply]
    refine Prod.ext ?_ rfl
    rw [Graph.anchoredEdgeMap_fst, Graph.anchoredDiff_apply, hpos, hpos]
    simp only [sub_sub_sub_cancel_right]
  have hi (i : Fin m) (v : Fin n) : G.lift.incidence i v.castSucc = G.incidence i v := by
    simp [Graph.incidence, Graph.lift]
  simp only [Graph.shiftFun, he, hi]
  exact hB.yCoord_eq e a y

/-- **Exact current identity under the integral.** A factor on an edge becomes
a derivative at a non-root vertex. All shift and topological factors in the
weight are spectators. -/
theorem Graph.IsResponse.integral_yCoord (hB : G.IsResponse t B)
    {a : Fin H} {Ψ : GraphSpace (n + 1) m H T → ℂ} (hΨ : G.lift.IsWeight t a Ψ)
    {f : (Fin (n + 1) → Space H T) → ℂ} (hf : G.lift.Tame t f) (e : Fin m) :
    ∫ x, f x * (yCoord a (G.lift.anchoredEdgeMap e (x, t)) * Ψ (x, t)) =
      ∑ v : Fin n, B e v * ∫ x, wirt v.castSucc a f x * Ψ (x, t) := by
  have hi (v : Fin n) : Integrable
      (fun x => f x * (G.lift.shiftFun v.castSucc a (x, t) * Ψ (x, t))) volume := by
    simp only [Graph.shiftFun, Finset.sum_mul, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    refine ((hΨ.integrable_mul_yCoord hf i).const_mul
      (G.lift.incidence i v.castSucc : ℂ)).congr (.of_forall fun x => ?_)
    ring
  simp only [← hΨ.integral_shiftFun hf, ← integral_const_mul]
  rw [← integral_finsetSum _ fun v _ => (hi v).const_mul (B e v)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hB.lift_yCoord, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

end HTProof
