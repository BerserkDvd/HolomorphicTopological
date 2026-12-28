module

public import HTProof.Universal.GraphTest
public import HTProof.Universal.TestData
public import HTProof.Analysis.BoxStokes

/-!
# Statement U8(c): Stokes on the box of Schwinger times

Layer U of `SPEC.md`, section 3.3. No field appears here.

For test data `a` and `0 < ε ≤ L`:

* `Graph.W`: the integral `W^(ε,L)_Γ[a](z)` over the box
  `[ε, L]^(Γ_1)` of the top component of `w_Γ[a](z)`. The box is oriented by the order of the
  edges.
* `Graph.boxFace`: the flux of `w_Γ[a](z)` through the face `t_e = c` of the box: the integral
  over the face of the coefficient of `dt_0 ⋯ dt_m` in `dt_e w_Γ[a]`, which is `(-1)^e` times
  the coefficient of the product of the other `dt` (`Grassmann.coeff_univ_θ_mul_eq`).
* `Graph.u8c`: the sum over the edges of the fluxes through the upper faces `t_e = L`, minus
  the sum of the fluxes through the lower faces `t_e = ε`, is
  `(-1)^((H+T) n) W^(ε,L)_Γ[𝐝a](z)`. The sign written `±` in `SPEC.md` is that of U1.

The identity is exact. It is Stokes' theorem on the box (`Form.integral_box_d`) with statement
U1 for test data (`Graph.u1b`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The box `[ε, L]^m` of Schwinger times. -/
def timeBox (m : ℕ) (ε L : ℝ) : Set (Fin m → ℝ) := Set.Icc (fun _ => ε) (fun _ => L)

/-- The integral `W^(ε,L)_Γ[a](z)` of `SPEC.md`, section 3.2, of the top component of `w_Γ[a](z)`
over the box. For a connected graph, test data `a`, `0 < ε` and `z = 0`, the integral over the
positions of the propagators `P_ε^L` times `a` is `χ(m)` times it (`Wick.wickOrder_WD` for the empty
word, with `Graph.WD_nil`). -/
noncomputable def Graph.W (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) (ε L : ℝ) : ℂ :=
  ∫ t in timeBox m ε L, Grassmann.coeff Finset.univ (G.w a z t)

/-- The flux of `w_Γ[a](z)` through the face `t_e = c` of the box `[ε, L]^(m+1)`. -/
noncomputable def Graph.boxFace (G : Graph n (m + 1))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (z : Fin (m + 1) → Fin H → ℂ) (ε L : ℝ)
    (e : Fin (m + 1)) (c : ℝ) : ℂ :=
  ∫ t' in timeBox m ε L, Grassmann.coeff Finset.univ
    (Grassmann.θ e * G.w a z (Fin.insertNth (α := fun _ => ℝ) e c t'))

/-- **Statement U8(c) of `SPEC.md`: Stokes on the box.** For a connected graph, test data `a`
and `0 < ε ≤ L`, the fluxes through the upper faces minus the fluxes through the lower faces
are `(-1)^((H+T) n)` times `W^(ε,L)_Γ[𝐝a]`. -/
theorem Graph.u8c (G : Graph n (m + 1)) (hG : G.Connected)
    {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a)
    (z : Fin (m + 1) → Fin H → ℂ) {ε L : ℝ} (hε : 0 < ε) (hεL : ε ≤ L) :
    (∑ e, G.boxFace a z ε L e L) - ∑ e, G.boxFace a z ε L e ε
      = (-1 : ℂ) ^ ((H + T) * n) * G.W (Form.d (posFrame n H T) a) z ε L := by
  have hpos : ∀ t ∈ Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L), ∀ e, 0 < t e :=
    fun t ht e => lt_of_lt_of_le hε (ht.1 e)
  have hframe : timeFrame (m + 1) = coordFrame (Fin (m + 1)) := rfl
  have hd : ∀ t ∈ Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L),
      Grassmann.coeff Finset.univ (Form.d (coordFrame (Fin (m + 1))) (G.w a z) t)
        = (-1 : ℂ) ^ ((H + T) * n)
          * Grassmann.coeff Finset.univ (G.w (Form.d (posFrame n H T) a) z t) := by
    intro t ht
    rw [← hframe, G.u1b H T hG a ha z t (hpos t ht), map_smul, smul_eq_mul]
  have hcont : ContinuousOn
      (fun t => Grassmann.coeff Finset.univ (G.w (Form.d (posFrame n H T) a) z t))
      (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) :=
    fun t ht =>
      ((G.w_diffAt hG ha.d z (hpos t ht)) Finset.univ).continuousAt.continuousWithinAt
  have hint : IntegrableOn
      (fun t => Grassmann.coeff Finset.univ (Form.d (coordFrame (Fin (m + 1))) (G.w a z) t))
      (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) volume := by
    have h1 : IntegrableOn (fun t => (-1 : ℂ) ^ ((H + T) * n)
        * Grassmann.coeff Finset.univ (G.w (Form.d (posFrame n H T) a) z t))
        (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) volume :=
      (continuousOn_const.mul hcont).integrableOn_Icc
    exact h1.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have h := Form.integral_box_d (G.w a z) (fun _ => ε) (fun _ => L) (fun _ => hεL)
    (fun t ht => G.w_diffAt hG ha z (hpos t ht)) hint
  rw [setIntegral_congr_fun measurableSet_Icc hd, integral_const_mul] at h
  rw [Graph.W, timeBox, h, Finset.sum_sub_distrib]
  rfl

end HTProof
