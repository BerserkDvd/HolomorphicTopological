module

public import HTProof.Universal.GraphPlaneOperator

/-!
# Quotient weights with a redundant integration variable

Layer U, statement U7. For a graph with at least one edge the weight
is IP, the action of a polynomial in the shift derivatives on I. The
coordinate of the fixed mark can be integrated over a unit interval.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Grassmann Function

variable {n m M H T : ℕ}

theorem integral_dummy_unit (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → ℂ) :
    (∫ t in timeCube (m + 1), F (update t i 1)) =
      ∫ v in timeCube m, F (faceTimes i v) := by
  let φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hφ (p : ℝ × (Fin m → ℝ)) : φ p = i.insertNth p.1 p.2 := rfl
  have hpre : φ ⁻¹' timeCube (m + 1) = Set.Ioc (0 : ℝ) 1 ×ˢ timeCube m := by
    ext p
    simp only [Set.mem_preimage, hφ, Set.mem_prod, timeCube, Set.mem_pi, Set.mem_univ, true_implies]
    rw [Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hmp : MeasurePreserving φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  rw [← hmp.setIntegral_preimage_emb φ.measurableEmbedding (fun t => F (update t i 1))
    (timeCube (m + 1)), hpre]
  have h := integral_fun_snd (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (ν := volume.restrict (timeCube m)) (fun v => F (faceTimes i v))
  rw [Measure.prod_restrict] at h
  simpa only [Function.comp_def, hφ, Fin.update_insertNth, faceTimes, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul] using! h

/-- IP with the edge count packaged as a natural number. -/
noncomputable def projectiveWeight (G : Graph (n + 1) M) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (P : MvPolynomial (Fin M × Fin H) ℂ) : ℂ :=
  match M, G, P with
  | 0, _, _ => 0
  | _ + 1, G, P => G.IP T lam 0 P

theorem projectiveWeight_eq_IP (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (P : MvPolynomial (Fin (m + 1) × Fin H) ℂ) :
    G.projectiveWeight T lam P = G.IP T lam 0 P := rfl

theorem projectiveWeight_box (G : Graph (n + 1) M) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (P : MvPolynomial (Fin M × Fin H) ℂ) :
    G.projectiveWeight T lam P = ∑ i : Fin M, ∫ t in timeCube M,
      coeff Finset.univ (θ i * G.omegaP T lam 0 P (update t i 1)) := by
  cases M with
  | zero => simp [projectiveWeight]
  | succ m =>
    rw [projectiveWeight_eq_IP, Graph.IP]
    exact Finset.sum_congr rfl fun i _ =>
      (integral_dummy_unit i (fun t => coeff Finset.univ (θ i * G.omegaP T lam 0 P t))).symm

end HTProof.Graph
