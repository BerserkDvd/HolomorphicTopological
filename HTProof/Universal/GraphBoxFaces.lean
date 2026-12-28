module

public import HTProof.Universal.GraphBoxWord
public import HTProof.Universal.GraphTestFaceLimit

/-!
# Statement U8(d): the limits of both face sums exist

Layer U of `SPEC.md`, section 3.3. No field appears here.

For a connected graph with at least one edge, test data `a`, `L > 0` and `d = H + T ≥ 1`,
coefficient by coefficient in the shifts:

* `Graph.upperFace`: the flux of `w_Γ[a]` through the face `t_e = L` of the cube
  `(0, L]^(Γ₁)`;
* `Graph.tendsto_boxFaceD_upper`: the flux through the upper face `t_e = L` of the box
  `[ε, L]^(Γ₁)` tends to it as `ε → 0`;
* `Graph.tendsto_upperFaces`: so the sum of the fluxes through the upper faces has a limit;
* `Graph.tendsto_lowerFaces`: the sum of the fluxes through the lower faces `t_e = ε` has a
  limit, the limit of the upper sum minus `(-1)^((H+T) n) W^L_Γ[𝐝a]`. This is statement U8(c)
  (`Graph.u8c_word`) with statement U8(a) for `𝐝a` (`Graph.tendsto_WD`).

`Graph.u8d` in `GraphInsertionTheorem.lean` identifies the limit of the lower sum, which is the rest
of U8(d).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T k : ℕ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- The flux of the coefficient of `w_Γ[a]` along the word `q` through the face `t_e = L` of
the cube `(0, L]^(m+1)`. -/
noncomputable def Graph.upperFace (G : Graph n (m + 1))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H) (L : ℝ)
    (e : Fin (m + 1)) : ℂ :=
  ∫ t' in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L, Grassmann.coeff Finset.univ
    (Grassmann.θ e * G.wD a q (Fin.insertNth (α := fun _ => ℝ) e L t'))

variable (G : Graph n (m + 1))

/-- **The flux through an upper face has a limit as `ε → 0`.** -/
theorem Graph.tendsto_boxFaceD_upper (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => G.boxFaceD a q ε L e L) (𝓝[>] 0) (𝓝 (G.upperFace a q L e)) := by
  by_cases hτ : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v₀, henv⟩ := ha.exists_enveloped
    have h := (G.lift.tendsto_face_wA (Graph.pin v₀) (hG.lift_append_pin v₀)
      (fun _ => one_pos) henv (G.tau_lift_nonneg hd hτ) q e hL).const_mul ((-1 : ℂ) ^ e.val)
    have hfun : ∀ t' : Fin m → ℝ, Grassmann.coeff Finset.univ
          (Grassmann.θ e * G.wD a q (Fin.insertNth (α := fun _ => ℝ) e L t'))
        = (-1 : ℂ) ^ e.val * Grassmann.coeff (Finset.univ.erase e)
          (G.lift.wA a q (Fin.insertNth (α := fun _ => ℝ) e L t')) := fun t' => by
      rw [Grassmann.coeff_univ_θ_mul_eq, G.wD_eq_wA]
    simp only [Graph.boxFaceD, Graph.upperFace, hfun, integral_const_mul]
    exact h
  · push Not at hτ
    obtain ⟨S, hS, hneg⟩ := hτ
    have hz : ∀ t' : Fin m → ℝ, (∀ j, 0 < t' j) → Grassmann.coeff Finset.univ
        (Grassmann.θ e * G.wD a q (Fin.insertNth (α := fun _ => ℝ) e L t')) = 0 :=
      fun t' ht' => by
        rw [G.wD_eq_zero hd S hS hneg a q (insertNth_pos e hL ht'), mul_zero, map_zero]
    have hU : G.upperFace a q L e = 0 := by
      rw [Graph.upperFace]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t' ht' =>
        hz t' fun j => (ht' j (Set.mem_univ j)).1
    have hB : ∀ ε : ℝ, 0 < ε → G.boxFaceD a q ε L e L = 0 := fun ε hε => by
      rw [Graph.boxFaceD]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t' ht' =>
        hz t' fun j => lt_of_lt_of_le hε (ht'.1 j)
    rw [hU]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε => (hB ε hε).symm)

/-- **The sum of the fluxes through the upper faces has a limit as `ε → 0`.** -/
theorem Graph.tendsto_upperFaces (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD a q ε L e L) (𝓝[>] 0)
      (𝓝 (∑ e, G.upperFace a q L e)) :=
  tendsto_finsetSum _ fun e _ => G.tendsto_boxFaceD_upper hG hd ha q e hL

/-- **Statement U8(d) of `SPEC.md`: the limit exists for the lower faces.** The sum of the
fluxes through the lower faces `t_e = ε` has a limit as `ε → 0`: the limit of the upper sum
minus `(-1)^((H+T) n) W^L_Γ[𝐝a]`, coefficient by coefficient in the shifts. -/
theorem Graph.tendsto_lowerFaces (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD a q ε L e ε) (𝓝[>] 0)
      (𝓝 ((∑ e, G.upperFace a q L e)
        - (-1 : ℂ) ^ ((H + T) * n) * G.WL (Form.d (posFrame n H T) a) q L)) := by
  have hU := G.tendsto_upperFaces hG hd ha q hL
  have hW := (G.tendsto_WD hG hd ha.d q hL).const_mul ((-1 : ℂ) ^ ((H + T) * n))
  refine (hU.sub hW).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  have h := G.u8c_word hG ha q hε.1 hε.2
  rw [← h]
  ring

end HTProof
