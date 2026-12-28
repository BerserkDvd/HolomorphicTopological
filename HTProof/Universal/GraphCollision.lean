module

public import HTProof.Universal.GraphFaceScale
public import HTProof.Universal.GraphCollisionForms
public import HTProof.Universal.GraphIPolynomial

/-!
# The whole-graph collision in U8(d)

Layer U of `SPEC.md`. First take the limit of the sum of the lower fluxes as the
cutoff goes to zero, then let the upper time go to zero. The first limit exists by
Stokes. The second kills the box term by U8(b). It also kills the upper fluxes
unless the graph is Laman. For a Laman graph we reduce the second limit to the
remainder estimate at fixed positive ratios of times. The estimate is proved
in `Graph.tendsto_lowerFlux_I` in `GraphCollisionSymbol.lean`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T k : ℕ}

section Lower

variable (G : Graph n (m + 1)) {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- The limit at fixed upper time. Only the sum over marked edges is taken to the limit. -/
noncomputable def Graph.lowerFlux (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) (L : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => ∑ e, G.boxFaceD a q ε L e ε)

theorem Graph.lowerFlux_eq (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    G.lowerFlux a q L = (∑ e, G.upperFace a q L e)
      - (-1 : ℂ) ^ ((H + T) * n) * G.WL (Form.d (posFrame n H T) a) q L :=
  (G.tendsto_lowerFaces hG hd ha q hL).limUnder_eq

theorem Graph.tendsto_lowerFlux_of_upper (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) {p : Fin (m + 1) → ℂ}
    (hp : ∀ e, Tendsto (fun L => G.upperFace a q L e) (𝓝[>] 0) (𝓝 (p e))) :
    Tendsto (G.lowerFlux a q) (𝓝[>] 0) (𝓝 (∑ e, p e)) := by
  have h := (tendsto_finsetSum Finset.univ (fun e _ => hp e)).sub
    ((G.u8b hG hd ha.d q).const_mul ((-1 : ℂ) ^ ((H + T) * n)))
  rw [mul_zero, sub_zero] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun L hL =>
    (G.lowerFlux_eq hG hd ha q hL).symm)

/-- **The whole-graph term of U8(d) vanishes off the Laman locus.** This makes no
assertion that the lower flux at fixed positive upper time vanishes. -/
theorem Graph.tendsto_lowerFlux_of_not_laman (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hn : ¬ G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) :
    Tendsto (G.lowerFlux a q) (𝓝[>] 0) (𝓝 0) := by
  simpa using G.tendsto_lowerFlux_of_upper hG hd ha q (p := fun _ => 0)
    (G.tendsto_upperFace_of_not_laman hG hd ha hn q)

end Lower

variable (G : Graph (n + 1) (m + 1))
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The diagonal identification of the differentials on a Laman graph holds
separately on every marked face, at positive cutoffs. -/
theorem Graph.boxFaceD_diag (hl : G.Laman H T)
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) {ε L : ℝ} (hε : 0 < ε) (e : Fin (m + 1))
    {c : ℝ} (hc : 0 < c) :
    G.boxFaceD a q ε L e c =
      G.boxFaceD (fun x => Grassmann.identify diagDir (a x)) q ε L e c := by
  unfold Graph.boxFaceD
  refine setIntegral_congr_fun (show MeasurableSet (timeBox m ε L) from measurableSet_Icc)
    fun u hu => ?_
  rw [Grassmann.coeff_univ_θ_mul_eq, Grassmann.coeff_univ_θ_mul_eq,
    G.coeff_wD_diag hl e a q (insertNth_pos e hc fun i => hε.trans_le (hu.1 i))]

/-- In the lower flux the differentials can be identified before taking either limit. -/
theorem Graph.lowerFlux_diag (hl : G.Laman H T)
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (L : ℝ) :
    G.lowerFlux a q L =
      G.lowerFlux (fun x => Grassmann.identify diagDir (a x)) q L := by
  unfold Graph.lowerFlux Filter.limUnder
  refine congrArg Filter.lim (Filter.map_congr ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Finset.sum_congr rfl fun e _ => G.boxFaceD_diag hl a q hε e hε

/-- In the plane-wave comparison the Jacobian cancels the dilation of the time form
exactly, including the orientation of the marked edge. -/
theorem Graph.faceDensity_scale (hG : G.Connected) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) {u : Fin m → ℝ} (hu : u ∈ timeCube m) {L : ℝ} (hL : 0 < L) :
    L ^ m • Grassmann.coeff Finset.univ (Grassmann.θ e *
      G.omegaD T lam z q (L • faceTimes e u)) = G.faceDensity T lam z q e u := by
  rw [G.faceDensity_eq, Grassmann.coeff_univ_θ_mul_eq,
    ← G.omegaD_dilate T hG lam z q (faceTimes_pos e hu) hL,
    Grassmann.coeff_dilate, Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Complex.real_smul,
    Complex.ofReal_pow, mul_left_comm]

/-- A finite plane-wave comparison at fixed ratios suffices. No bound on the error
uniform in the ratios is required. -/
theorem Graph.tendsto_lowerFlux_of_waves {ι : Type*} (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (s : Finset ι) (c : ι → ℂ) (lam : ι → Fin n → Fin H → ℂ)
    (herr : ∀ e u, u ∈ timeCube m → Tendsto (fun L : ℝ =>
      L ^ m • (Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q (L • faceTimes e u))
        - ∑ i ∈ s, c i * Grassmann.coeff Finset.univ
          (Grassmann.θ e * G.omegaD T (lam i) 0 q (L • faceTimes e u)))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (G.lowerFlux a q) (𝓝[>] 0) (𝓝 (∑ i ∈ s, c i * G.I T (lam i) 0 q)) := by
  simp only [Graph.I, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine G.tendsto_lowerFlux_of_upper hG hd ha q fun e => ?_
  let p := fun u => ∑ i ∈ s, c i * G.faceDensity T (lam i) 0 q e u
  have hInt : (∫ u in timeCube m, p u) =
      ∑ i ∈ s, c i * ∫ u in timeCube m, G.faceDensity T (lam i) 0 q e u := by
    unfold p
    rw [integral_finsetSum _ fun i _ => (G.u6 hG hl (lam i) 0 q e).const_mul (c i)]
    simp only [integral_const_mul]
  rw [← hInt]
  refine G.tendsto_upperFace_of_density hG hd ha hl q e p fun u hu => ?_
  have h := (herr e u hu).add_const (p u)
  rw [zero_add] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Graph.upperDensity, insertNth_scale, smul_sub, Finset.smul_sum,
    ← mul_smul_comm, G.faceDensity_scale hG T _ _ q e hu hL, p, sub_add_cancel]

/-- **Reduction of the Laman whole-graph term to the fixed-ratio jet remainder.**
For a shift word of length `k` the comparison need only match the jet functional on
homogeneous polynomials of degree `k + H b₁`. The same finite interpolation works
for all ratios of the Schwinger times. The differentials in the remainder are
already identified. `Graph.tendsto_lowerFlux_I` applies this with the integrated
diagonal jet and proves `herr` using the Kirchhoff response. -/
theorem Graph.tendsto_lowerFlux_of_jet (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (jet : Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ))
    (herr : ∀ (s : Finset (Fin n × Fin H → ℂ)) (c : (Fin n × Fin H → ℂ) → ℂ),
      (∀ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) →
        jet P = ∑ x ∈ s, c x * MvPolynomial.eval x P) →
      ∀ e u, u ∈ timeCube m → Tendsto (fun L : ℝ =>
        L ^ m • (Grassmann.coeff (Finset.univ.erase e)
          (G.wD (fun x => Grassmann.identify diagDir (a x)) q (L • faceTimes e u))
          - ∑ x ∈ s, c x * Grassmann.coeff (Finset.univ.erase e)
            (G.omegaD T (fun v i => x (v, i)) 0 q (L • faceTimes e u)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      (∀ lam : Fin n → Fin H → ℂ, G.I T lam 0 q = MvPolynomial.eval (fun i => lam i.1 i.2) P) ∧
      Tendsto (G.lowerFlux a q) (𝓝[>] 0) (𝓝 (jet P)) := by
  obtain ⟨P, hP, heval⟩ := G.I_polynomial hG hl q
  obtain ⟨s, c, hc⟩ := exists_eval_sum_homogeneous (k + H * (m + 1) - H * n) jet
  refine ⟨P, hP, heval, ?_⟩
  have h : jet P = ∑ x ∈ s, c x * G.I T (fun v i => x (v, i)) 0 q := by
    rw [hc P hP]
    exact Finset.sum_congr rfl fun x _ => by rw [heval]
  rw [h]
  refine G.tendsto_lowerFlux_of_waves hG hd ha hl q s c (fun x v i => x (v, i)) fun e u hu => ?_
  have ht := (herr s c hc e u hu).const_mul ((-1 : ℂ) ^ e.val)
  rw [mul_zero] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  have hp : ∀ i, 0 < (L • faceTimes e u) i := fun i => mul_pos hL (faceTimes_pos e hu i)
  simp only [Grassmann.coeff_univ_θ_mul_eq, G.coeff_wD_diag hl e a q hp,
    mul_smul_comm, mul_sub, Finset.mul_sum,
    mul_left_comm ((-1 : ℂ) ^ e.val)]

end HTProof
