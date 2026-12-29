module

public import HTProof.Analysis.DefectDiagonal
public import HTProof.Universal.DefectCurrents

/-!
# Gaussian moments of two graphs for small times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The function `moment` of the
Schwinger times is the integral of a function `f` of the positions times two Gaussians with
polynomial factors, that of a graph `G` along the defect and that of a graph `B` in the normal
directions. The polynomial factors contain the functions `y = x̄/t` of the edges and holomorphic
directions in the words `q` and `w`.

Let the times be `a² u` with `a → 0`. The Gaussians concentrate where all vertices are at the same
point of the defect. The moment, divided by `a ^ dimension`, converges to an integral `jointJet`
over the defect of holomorphic derivatives of `f`, times the two Gaussian moments without `f`
(`moment_limit`). By integration by parts (`DefectCurrents.lean`) each function `y` becomes a
derivative of `f`. The coefficients form the matrices `C` and `E` (`Graph.IsResponse`), which depend
only on the ratios of the times. The number `dimension` is the real dimension of the space of the
positions of all vertices modulo their common translations along the defect (`dimension_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
variable {n p m h t r s k l : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) m}
  {u : Times m} {C : Fin m → Fin n → ℂ} {E : Fin m → Fin p → ℂ}

/-- The word `w` consists of pairs of an edge `e` and a normal holomorphic direction. For every pair
`f` is replaced by the sum over `j` of `E e j` times its derivative in this direction in the normal
position of the point `j`. The result is integrated over the defect, with all vertices at the same
point. -/
def normalJet (E : Fin m → Fin p → ℂ) :
    (l : ℕ) → (Fin l → Fin m × Fin r) → (JointSpace (n+1) p h t r s → ℂ) → ℂ
  | 0, _, f => ∫ z, f (fun _ => z,0)
  | l+1, w, f => ∑ j, E (w 0).1 j *
      normalJet E l (Fin.tail w) (normalDeriv j (w 0).2 f)

/-- The word `q` consists of pairs of an edge `e` and a holomorphic direction along the defect. For
every pair `f` is replaced by the sum over `j` of `C e j` times its derivative in this direction in
the position of the vertex `j` along the defect, where `j` runs over all vertices but the last one.
To the result `normalJet` is applied, with the coefficients `E` and the word `w`. -/
def jointJet (C : Fin m → Fin n → ℂ) (E : Fin m → Fin p → ℂ) (w : Fin l → Fin m × Fin r) :
    (k : ℕ) → (Fin k → Fin m × Fin h) → (JointSpace (n+1) p h t r s → ℂ) → ℂ
  | 0, _, f => normalJet E l w f
  | k+1, q, f => ∑ j : Fin n, C (q 0).1 j *
      jointJet C E w k (Fin.tail q) (tangential j.castSucc (q 0).2 f)

/-- The real dimension of the positions of `n` points along the defect and of `p` points in the
normal directions. -/
def dimension (n p h t r s : ℕ) := n * (2*h+t) + p * (2*r+s)

/-- The number `dimension` is the sum of the dimensions of the two spaces of positions. -/
theorem dimension_eq :
    dimension n p h t r s =
      Module.finrank ℝ (Positions n h t) + Module.finrank ℝ (Positions p r s) := by
  simp only [dimension,Positions,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,finrank_space]

/-- If the positions are multiplied by `a` and the times by `a²`, the difference along an edge is
multiplied by `a` and its time by `a²`. -/
theorem pinned_scaled_edge (e : Fin m) (y : Positions p r s) (a : ℝ) :
    B.anchoredEdgeMap e (a • y, a ^ 2 • u) =
      scaleST a (B.anchoredEdgeMap e (y,u)) :=
  DFunLike.congr_fun (B.anchoredEdgeMap_comp_scaleG e a) (y,u)

variable {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin m × Fin s))
include hg hb hu hf

/-- The limit for small times of the moments without functions `y`: the integral over the defect of
the value of `f` where all vertices are at the same point, times the two Gaussian moments without
`f`. -/
theorem moment_nil (q : Fin 0 → Fin m × Fin h) (w : Fin 0 → Fin m × Fin r) :
    Tendsto (fun a : ℝ => (a ^ dimension n p h t r s)⁻¹ •
      moment G.lift B q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (((∫ z, f (fun _ => z,0)) * G.sMoment h R u) * B.sMoment r S u)) := by
  obtain ⟨D,hD⟩ := hf.exists_norm_le
  have hi : Integrable (fun z : Space h t => D * Real.exp (-Space.esq z)) volume := by
    simpa using (integrable_exp_esq (H := h) (T := t) (t := 1 / 2) (by norm_num)).const_mul D
  have hbound (x : Positions (n+1) h t) (y : Positions p r s) :
      ‖f (x,y)‖ ≤ D * Real.exp (-Space.esq (x v)) := by
    simpa only [envelope,quad_pin,Pi.one_apply,div_one] using hD (x,y)
  let F := fun (a : ℝ) y x => integrandMoment G.lift B q w R S f (a ^ 2 • u) (x,y)
  have hp (a : ℝ) (ha : 0 < a) : ∀ i, 0 < (a ^ 2 • u) i :=
    fun i => mul_pos (pow_pos ha _) (hu i)
  have hI (a : ℝ) (ha : 0 < a) (y) : Integrable (F a y) volume := by
    have ha' := (G.lift_tame hg (hp a ha) (v₀ := v) (first_slice hf y)).integrable_mul_ysProd
      (hp a ha) Finset.univ q R
    exact (ha'.mul_const (kernel B w S (a ^ 2 • u) y)).congr
      (.of_forall fun _ => mul_right_comm _ _ _)
  rw [dimension_eq]
  refine (tendsto_defect_diagonal v hf.1.continuous hi hbound (G.integrable_sMoment hg hu R)
    (B.integrable_sMoment hb hu S) F hI ?_).congr'
      (eventually_nhdsWithin_of_forall fun a ha => ?_)
  swap
  · simp only [moment,inner_tangent (fibre hg hb (hp a ha) hf R S q w),F]
  · intro a ha y x z
    simp [-scaleST_apply,F,integrandMoment,kernel,ysProd,sProd,anchoredWeight,planeWave,
      G.lift_edge_fromOrigin,pinned_scaled_edge,sCoord_scaleST ha,weightAt_scaleST ha]
    ring

/-- The limit for small times of the moments with functions `y` in the normal directions only. -/
theorem moment_normal_limit (hB : B.IsResponse u E)
    (q : Fin 0 → Fin m × Fin h) (w : Fin l → Fin m × Fin r) :
    Tendsto (fun a : ℝ => (a ^ dimension n p h t r s)⁻¹ •
      moment G.lift B q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (normalJet E l w f * G.sMoment h R u * B.sMoment r S u)) := by
  induction l generalizing f with
  | zero =>
    rw [normalJet]
    exact moment_nil hg hb hu hf R S q w
  | succ l ih =>
    rw [normalJet,Finset.sum_mul,Finset.sum_mul]
    have ht := tendsto_finsetSum Finset.univ (fun j _ =>
      (ih (f := normalDeriv j (w 0).2 f) (holo_test _ hf) (Fin.tail w)).const_mul (E (w 0).1 j))
    simp only [mul_assoc] at ht ⊢
    refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    simp only [moment_normal hg hb hp hf R S (hB.scale (a ^ 2)) q w,
      Finset.smul_sum,mul_smul_comm]

/-- **The limit of the moments for small times**, with functions `y` in all directions: the integral
`jointJet` over the defect of holomorphic derivatives of `f`, times the two Gaussian moments without
`f`. -/
theorem moment_limit (hG : G.IsResponse u C) (hB : B.IsResponse u E)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r) :
    Tendsto (fun a : ℝ => (a ^ dimension n p h t r s)⁻¹ •
      moment G.lift B q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (jointJet C E w k q f * G.sMoment h R u * B.sMoment r S u)) := by
  induction k generalizing f with
  | zero =>
    rw [jointJet]
    exact moment_normal_limit hg hb hu hf R S hB q w
  | succ k ih =>
    rw [jointJet,Finset.sum_mul,Finset.sum_mul]
    have ht := tendsto_finsetSum Finset.univ (fun j : Fin n => fun _ =>
      (ih (f := tangential j.castSucc (q 0).2 f) (holo_test _ hf) (Fin.tail q)).const_mul
        (C (q 0).1 j))
    simp only [mul_assoc] at ht ⊢
    refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    simp only [moment_tangent hg hb hp hf R S (hG.scale (a ^ 2)) q w,
      Finset.smul_sum,mul_smul_comm]

end HTProof.Graph.Defect
end
