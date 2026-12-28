module

public import HTProof.Universal.FaceDensities
public import HTProof.Universal.GraphOneEdge
public import HTProof.Universal.GraphCycle

/-!
# The weight of a closed loop without topological directions

Layer U of `SPEC.md`, statement U6. No field appears here.

Let `T = 0`. All weights here are at zero shift. The weight of the cycle with the edges
`0 → 1 → ⋯ → H → 0` is `det λ / H!`, where `λ` is the matrix of the momenta of all vertices but the
last (`Graph.I_cycle`). Its density on the face `t_e = 1` of the cube of times is
`det λ / (∑ t)^(H+1)` (`Graph.omega_cycle`). The integrals of `1 / (∑ t)^(H+1)` over the faces add
up to `1 / H!`, the volume of a simplex (`sum_faces_euler`).

By the covariance of the weights under permutations of the vertices and of the edges and under
reversals of edges the weight of any closed loop through all `H + 1` vertices is `± det λ / H!`,
with an explicit sign (`Graph.ClosedLoop.I_eq`). For `H = 1` and two edges from the first vertex to
the second it is `-λ` (`Graph.I_twoEdge`).
-/

@[expose] public section

noncomputable section

namespace HTProof

open MeasureTheory

section Simplex

/-- The densities `t_e / (∑ i, t i)^(m+1)` on the faces `t_e = 1` of the cube define a form in the
`m + 1` times modulo scaling. -/
theorem projective_euler (m : ℕ) : Projective fun (e : Fin (m + 1)) (τ : Fin (m + 1) → ℝ) =>
    ((τ e / (∑ i, τ i) ^ (m + 1) : ℝ) : ℂ) where
  euler _ e e' := by push_cast; ring
  scaling {τ} hτ c hc e := by
    have hS : 0 < ∑ i, τ i := Finset.sum_pos (fun i _ => hτ i) Finset.univ_nonempty
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow]
    norm_cast
    field_simp
    ring
  integrable e := by
    have h (x : Fin m → ℝ) : faceTimes e x e / (∑ i, faceTimes e x i) ^ (m + 1) =
        ((1 + ∑ i, x i) ^ (m + 1))⁻¹ := by
      rw [Fin.sum_univ_succAbove _ e, faceTimes_same, one_div]
      simp only [faceTimes_succAbove]
    have hi : IntegrableOn (fun x : Fin m → ℝ => ((1 + ∑ i, x i) ^ (m + 1))⁻¹) (timeCube m) := by
      refine (ContinuousOn.integrableOn_compact (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1))
        (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)).mono_set fun x hx => ?_
      · have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
        positivity
      · exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2⟩
    simp only [h]
    exact hi.ofReal

/-- `∫_0^∞ dv / (S + v)^(m+2) = 1 / ((m+1) S^(m+1))`. -/
theorem integral_inv_pow {S : ℝ} (hS : 0 < S) (m : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), ((S + v) ^ (m + 2))⁻¹ = ((m + 1) * S ^ (m + 1))⁻¹ := by
  have hp (v : ℝ) (hv : v ∈ Set.Ici (0 : ℝ)) : 0 < S + v := add_pos_of_pos_of_nonneg hS hv
  have hd (v : ℝ) (hv : v ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt (fun v => -((m + 1) * (S + v) ^ (m + 1))⁻¹) ((S + v) ^ (m + 2))⁻¹ v := by
    have h := hp v hv
    refine ((((hasDerivAt_id v).const_add S).fun_pow (m + 1)).const_mul ((m : ℝ) + 1)
      |>.fun_inv (mul_pos (by positivity) (pow_pos h _)).ne').fun_neg.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hl : Filter.Tendsto (fun v : ℝ => ((m : ℝ) + 1) * (S + v) ^ (m + 1)) Filter.atTop
      Filter.atTop := ((Filter.tendsto_pow_atTop (Nat.succ_ne_zero m)).comp
        (Filter.tendsto_atTop_add_const_left _ S Filter.tendsto_id)).const_mul_atTop (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun v hv => by have := hp v hv.le; positivity)
    (by simpa using hl.inv_tendsto_atTop.neg)]
  simp

/-- **The volume of the simplex**: the sum over the faces of the cube of the integrals of the
densities `t_e / (∑ i, t i)^(m+1)` in `m + 1` times is `1 / m!`. -/
theorem sum_faces_euler (m : ℕ) : ∑ e : Fin (m + 1), ∫ x in timeCube m,
    ((faceTimes e x e / (∑ i, faceTimes e x i) ^ (m + 1) : ℝ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
  induction m with
  | zero =>
    have h (x : Fin 0 → ℝ) :
        ((faceTimes 0 x 0 / (∑ i, faceTimes 0 x i) ^ (0 + 1) : ℝ) : ℂ) = 1 := by
      simp [faceTimes_same]
    rw [Fin.sum_univ_one]
    simp only [h]
    rw [Graph.integral_timeCube_zero, Nat.factorial_zero, Nat.cast_one, inv_one]
  | succ m ih =>
    rw [(projective_euler (m + 1)).sum_last, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← ih,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_timeCube fun x hx => ?_
    have hS : 0 < ∑ i, faceTimes e x i :=
      Finset.sum_pos (fun i _ => faceTimes_pos e hx i) Finset.univ_nonempty
    simp only [Fin.sum_univ_castSucc (n := m + 1), Fin.snoc_castSucc, Fin.snoc_last, div_eq_mul_inv]
    rw [integral_complex_ofReal, integral_const_mul, integral_inv_pow hS]
    push_cast
    field_simp

end Simplex

namespace Graph

variable {n H d : ℕ}

/-- **The weight of the cycle** with `H + 1` vertices in `H = d + 1` holomorphic directions, at zero
shift, is the determinant of the momenta of all vertices but the last, divided by `H!`. -/
theorem I_cycle (lam : Fin (d + 1) → Fin (d + 1) → ℂ) (q : Fin 0 → Fin (d + 2) × Fin (d + 1)) :
    (cycle d).I 0 lam 0 q = (Matrix.of lam).det / ((d + 1).factorial : ℂ) := by
  have h (e₀ : Fin (d + 2)) : ∫ s in timeCube (d + 1), (cycle d).faceDensity 0 lam 0 q e₀ s =
      (Matrix.of lam).det * ∫ s in timeCube (d + 1),
        ((faceTimes e₀ s e₀ / (∑ e, faceTimes e₀ s e) ^ (d + 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_timeCube fun s hs => by
      rw [faceDensity_nil, omega_cycle lam (faceTimes_pos e₀ hs)]
  rw [I, Finset.sum_congr rfl fun e _ => h e, ← Finset.mul_sum, sum_faces_euler, div_eq_mul_inv]

/-- The determinant of the momenta of all vertices but the last is alternating in all vertices. -/
theorem det_permLam (π : Equiv.Perm (Fin (n + 1))) (lam : Fin n → Fin n → ℂ) :
    (Matrix.of (permLam π lam)).det = ((Equiv.Perm.sign π : ℤ) : ℂ) * (Matrix.of lam).det := by
  have h := det_conserved (extLam lam) (fun a => by simpa using congrFun (sum_extLam lam) a) π.symm
  simp only [extLam_castSucc, Equiv.Perm.sign_symm] at h
  exact h

/-- **The weight of a closed loop** through `H + 1` vertices in `H` holomorphic directions. Let the
edge `J v` join `v` and `σ v`, where `σ` is a cyclic permutation of all vertices. The weight at zero
shift is `± det λ / H!`, with the momenta `λ` of all vertices but the last. The sign is the product
of `sign(J)^(H+1)` and of a factor `(-1)^H` for each edge which goes from `σ v` to `v`. (For `H = 0`
there is no such graph.) -/
theorem ClosedLoop.I_eq {G : Graph (H + 1) (H + 1)} {σ J : Equiv.Perm (Fin (H + 1))}
    (h : G.ClosedLoop σ J) (lam : Fin H → Fin H → ℂ) (q : Fin 0 → Fin (H + 1) × Fin H) :
    G.I 0 lam 0 q = ((Equiv.Perm.sign J : ℤˣ) : ℤ) ^ (H + 1) *
      (∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ H) *
        ((Matrix.of lam).det / (H.factorial : ℂ)) := by
  cases H with
  | zero => exact absurd (Subsingleton.elim (α := Fin 1) _ _) (G.src_ne_tgt 0)
  | succ d =>
    obtain ⟨τ, hG⟩ := h.eq_cycle
    let ρ := (J * τ)⁻¹
    let B := Finset.univ.filter fun e => G.src e ≠ J.symm e
    have h1 := I_orient (((cycle d).permVertices τ).permEdges ρ) B 0 lam 0 q
    have h2 := ((cycle d).permVertices τ).I_permEdges ((cycle_connected d).permVertices τ) 0 ρ
      lam 0 q
    have h3 := (cycle d).I_permVertices 0 τ (permLam τ⁻¹ lam) 0 (Prod.map ρ id ∘ q)
    rw [← permLam_mul, mul_inv_cancel, permLam_one, I_cycle, det_permLam] at h3
    have hz : (fun e => if e ∈ B then -(0 : Fin (d + 2) → Fin (d + 1) → ℂ) e else
        (0 : Fin (d + 2) → Fin (d + 1) → ℂ) e) = 0 := by
      funext e
      simp
    have hB : orientation B (d + 1 + 0) =
        ∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ (d + 1) := by
      rw [orientation, ← Equiv.prod_comp J]
      exact Finset.prod_congr rfl fun v _ => by simp [B, ite_not]
    have hq : reflectWord B q = 1 := by simp [reflectWord]
    have hs : (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (d + 2) *
        (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (d + 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, ← mul_pow]
    have hρ : (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign J : ℤˣ) : ℤ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
      simp [ρ, Equiv.Perm.sign_mul, mul_comm]
    rw [hz, hB, hq, mul_one] at h1
    conv_lhs => rw [hG]
    refine h1.trans ((congrArg _ h2).trans ?_)
    rw [h3, hρ, Equiv.Perm.sign_inv]
    linear_combination (((Equiv.Perm.sign J : ℤˣ) : ℤ) : ℂ) ^ (d + 2) *
      (∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ (d + 1)) *
        ((Matrix.of lam).det / ((d + 1).factorial : ℂ)) * hs

/-- **The weight of a closed loop** as the value on constants of the formal series in the shifts. -/
theorem ClosedLoop.Iz_eq {G : Graph (H + 1) (H + 1)} {σ J : Equiv.Perm (Fin (H + 1))}
    (h : G.ClosedLoop σ J) (lam : Fin H → Fin H → ℂ) :
    G.Iz h.connected h.laman lam 0 1 = ((Equiv.Perm.sign J : ℤˣ) : ℤ) ^ (H + 1) *
      (∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ H) *
        ((Matrix.of lam).det / (H.factorial : ℂ)) := by
  rw [Iz_one, h.I_eq]

end Graph

end HTProof
