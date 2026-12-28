module

public import HTProof.Universal.GraphBoxLimit
public import HTProof.Universal.GraphTestClosed

/-!
# Statement U8(c), coefficient by coefficient in the shifts

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.u8c` is Stokes' theorem on the box for `w_Γ[a](z)` at a complex shift `z`. Here it is
proved for the coefficients along words in the shifts (`Graph.wD`), which are the objects of
statements U8(a) and U8(b) (`Graph.u8a`, `Graph.u8b`). For a connected graph and test data `a`,
where all Schwinger times are positive:

* `Graph.wD_diffAt`: the coefficients of `Graph.wD` are differentiable;
* `Graph.d_wD`: `d_t wD[a] = (-1)^((H+T) n) wD[𝐝a]` (statement U1 for these coefficients);
* `Graph.boxFaceD`: the flux through the face `t_e = c` of the box;
* `Graph.u8c_word`: the fluxes through the upper faces minus the fluxes through the lower
  faces are `(-1)^((H+T) n)` times `W^(ε,L)_Γ[𝐝a]`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- For a connected graph and test data, the coefficients of `w_Γ[a]` along a word in the
shifts are differentiable where all Schwinger times are positive. -/
theorem Graph.wD_diffAt (G : Graph n m) (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.DiffAt (G.wD a q) t₀ := by
  obtain ⟨v₀, henv⟩ := ha.exists_enveloped
  rw [G.wD_eq_wA]
  exact G.lift.wA_diffAt (Graph.pin v₀) (hG.lift_append_pin v₀) (fun _ => one_pos) henv q ht₀

/-- **Statement U1 of `SPEC.md` for test data, coefficient by coefficient in the shifts.** For
a connected graph and test data `a`, `d_t wD[a] = (-1)^((H+T) n) wD[𝐝a]` where all Schwinger
times are positive. -/
theorem Graph.d_wD (G : Graph n m) (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.d (timeFrame m) (G.wD a q) t₀
      = (-1 : ℂ) ^ ((H + T) * n) • G.wD (Form.d (posFrame n H T) a) q t₀ := by
  obtain ⟨v₀, henv⟩ := ha.exists_enveloped
  rw [G.wD_eq_wA, G.wD_eq_wA]
  exact G.lift.d_wA (Graph.pin v₀) (hG.lift_append_pin v₀) (fun _ => one_pos) henv q ht₀

/-- The flux of the coefficient of `w_Γ[a]` along the word `q` through the face `t_e = c` of
the box `[ε, L]^(m+1)`. -/
noncomputable def Graph.boxFaceD (G : Graph n (m + 1))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H) (ε L : ℝ)
    (e : Fin (m + 1)) (c : ℝ) : ℂ :=
  ∫ t' in timeBox m ε L, Grassmann.coeff Finset.univ
    (Grassmann.θ e * G.wD a q (Fin.insertNth (α := fun _ => ℝ) e c t'))

/-- **Statement U8(c) of `SPEC.md`, coefficient by coefficient in the shifts.** For a connected
graph, test data `a` and `0 < ε ≤ L`, the fluxes through the upper faces minus the fluxes
through the lower faces are `(-1)^((H+T) n)` times `W^(ε,L)_Γ[𝐝a]`. -/
theorem Graph.u8c_word (G : Graph n (m + 1)) (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {ε L : ℝ} (hε : 0 < ε) (hεL : ε ≤ L) :
    (∑ e, G.boxFaceD a q ε L e L) - ∑ e, G.boxFaceD a q ε L e ε
      = (-1 : ℂ) ^ ((H + T) * n) * G.WD (Form.d (posFrame n H T) a) q ε L := by
  have hpos : ∀ t ∈ Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L), ∀ e, 0 < t e :=
    fun t ht e => lt_of_lt_of_le hε (ht.1 e)
  have hframe : timeFrame (m + 1) = coordFrame (Fin (m + 1)) := rfl
  have hd : ∀ t ∈ Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L),
      Grassmann.coeff Finset.univ (Form.d (coordFrame (Fin (m + 1))) (G.wD a q) t)
        = (-1 : ℂ) ^ ((H + T) * n)
          * Grassmann.coeff Finset.univ (G.wD (Form.d (posFrame n H T) a) q t) := by
    intro t ht
    rw [← hframe, G.d_wD hG ha q (hpos t ht), map_smul, smul_eq_mul]
  have hcont : ContinuousOn
      (fun t => Grassmann.coeff Finset.univ (G.wD (Form.d (posFrame n H T) a) q t))
      (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) :=
    fun t ht =>
      ((G.wD_diffAt hG ha.d q (hpos t ht)) Finset.univ).continuousAt.continuousWithinAt
  have hint : IntegrableOn
      (fun t => Grassmann.coeff Finset.univ (Form.d (coordFrame (Fin (m + 1))) (G.wD a q) t))
      (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) volume := by
    have h1 : IntegrableOn (fun t => (-1 : ℂ) ^ ((H + T) * n)
        * Grassmann.coeff Finset.univ (G.wD (Form.d (posFrame n H T) a) q t))
        (Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)) volume :=
      (continuousOn_const.mul hcont).integrableOn_Icc
    exact h1.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have h := Form.integral_box_d (G.wD a q) (fun _ => ε) (fun _ => L) (fun _ => hεL)
    (fun t ht => G.wD_diffAt hG ha q (hpos t ht)) hint
  rw [setIntegral_congr_fun measurableSet_Icc hd, integral_const_mul] at h
  rw [Graph.WD, timeBox, h, Finset.sum_sub_distrib]
  rfl

end HTProof
