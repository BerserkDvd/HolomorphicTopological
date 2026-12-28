module

public import HTProof.Universal.GraphTestFace
public import HTProof.Universal.GraphTestIntegrable
public import HTProof.Analysis.BoxLimit
public import HTProof.Analysis.BoxMajorant

/-!
# The integral of test data over a face where one Schwinger time is fixed and the largest

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(d). No field appears here.

The graph has its last vertex at the origin, `τ(Γ[S]) ≥ 0` for every set `S` of at least two
vertices, and the test form has a Gaussian envelope along auxiliary edges which, with the
graph, are connected. On the face `t_(e₀) = L` of the cube `(0, L]^(Γ₁)`:

* `Graph.norm_face_wA_le`: the coefficient of the `dt` of the other edges is at most
  `C ∏ t_e ^ (-1 + 1 / (2 m))`, the product over the `m` other edges;
* `Graph.integrableOn_face_wA`: it is integrable on the face;
* `Graph.tendsto_face_wA`: its integral over `[ε, L]^m` tends to its integral over `(0, L]^m`
  as `ε → 0`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m mA H T k : ℕ}

/-- **The bound on a face**, for a graph with at least two edges. -/
theorem Graph.norm_face_wA_le (G : Graph (n + 1) (m + 2)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 2) × Fin H) {L : ℝ} (hL0 : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e₀ : Fin (m + 2),
      ∀ t' ∈ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L,
        ‖Grassmann.coeff (Finset.univ.erase e₀)
            (G.wA a q (Fin.insertNth (α := fun _ => ℝ) e₀ L t'))‖
          ≤ C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := G.face_bound_wA_le A hGA hτ ha hL q hL0
  refine ⟨C, hC0, fun e₀ t' ht' => ?_⟩
  have ht'pos : ∀ j, 0 < t' j := fun j => (ht' j (Set.mem_univ j)).1
  have htpos := insertNth_pos e₀ hL0 ht'pos
  have hmax : ∀ e, Fin.insertNth (α := fun _ => ℝ) e₀ L t' e
      ≤ Fin.insertNth (α := fun _ => ℝ) e₀ L t' e₀ := by
    rw [Fin.forall_iff_succAbove e₀]
    refine ⟨le_rfl, fun j => ?_⟩
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    exact (ht' j (Set.mem_univ j)).2
  refine le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) hC0 t' ht'pos fun j => ?_
  have h := hC e₀ _ htpos hmax (Fin.insertNth_apply_same (α := fun _ => ℝ) e₀ L t')
    (e₀.succAbove j)
  rw [prod_erase_insertNth, Fin.insertNth_apply_succAbove] at h
  exact h

/-- **The coefficient of the `dt` of the other edges is integrable on a face**, for a graph
with at least two edges. -/
theorem Graph.integrableOn_face_wA (G : Graph (n + 1) (m + 2)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 2) × Fin H) {L : ℝ} (hL0 : 0 < L) (e₀ : Fin (m + 2)) :
    IntegrableOn (fun t' : Fin (m + 1) → ℝ => Grassmann.coeff (Finset.univ.erase e₀)
        (G.wA a q (Fin.insertNth (α := fun _ => ℝ) e₀ L t')))
      (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L) volume := by
  obtain ⟨C, hC0, hC⟩ := G.norm_face_wA_le A hGA hτ ha hL q hL0
  have hρ : (-1 : ℝ) < -1 + 1 / (2 * ((m : ℝ) + 1)) := by
    have h : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hmeas : MeasurableSet (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hg : Integrable (fun t' : Fin (m + 1) → ℝ =>
      C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))))
      (volume.restrict (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L)) :=
    (integrableOn_prod_rpow_Ioc (m + 1) hρ hL0.le).const_mul C
  have hins : Continuous fun t' : Fin (m + 1) → ℝ =>
      Fin.insertNth (α := fun _ => ℝ) e₀ L t' :=
    Continuous.finInsertNth (A := fun _ => ℝ) e₀ continuous_const continuous_id
  have hcont : ContinuousOn (fun t' : Fin (m + 1) → ℝ =>
      Grassmann.coeff (Finset.univ.erase e₀)
        (G.wA a q (Fin.insertNth (α := fun _ => ℝ) e₀ L t')))
      (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L) := fun t' ht' => by
    have h1 := G.continuousAt_coeff_wA A hGA hτ ha (Finset.univ.erase e₀) q
      (insertNth_pos e₀ hL0 fun j => (ht' j (Set.mem_univ j)).1)
    exact (h1.comp hins.continuousAt).continuousWithinAt
  refine Integrable.mono' hg (hcont.aestronglyMeasurable hmeas) ?_
  exact (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall fun t' ht' => hC e₀ t' ht')

/-- **The integral over a face has a limit as `ε → 0`.** -/
theorem Graph.tendsto_face_wA (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1)) {L : ℝ} (hL0 : 0 < L) :
    Tendsto (fun ε : ℝ => ∫ t' in timeBox m ε L, Grassmann.coeff (Finset.univ.erase e₀)
        (G.wA a q (Fin.insertNth (α := fun _ => ℝ) e₀ L t'))) (𝓝[>] 0)
      (𝓝 (∫ t' in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L,
        Grassmann.coeff (Finset.univ.erase e₀)
          (G.wA a q (Fin.insertNth (α := fun _ => ℝ) e₀ L t')))) := by
  cases m with
  | zero =>
    have hbox : ∀ ε' : ℝ, timeBox 0 ε' L = Set.univ := fun ε' =>
      Set.eq_univ_of_forall fun t => ⟨fun e => e.elim0, fun e => e.elim0⟩
    have hcube : (Set.pi Set.univ fun _ : Fin 0 => Set.Ioc (0 : ℝ) L) = Set.univ :=
      Set.eq_univ_of_forall fun t e => e.elim0
    simp only [hbox, hcube]
    exact tendsto_const_nhds
  | succ m =>
    exact tendsto_setIntegral_Icc_const (G.integrableOn_face_wA A hGA hτ ha hL q hL0 e₀)

end HTProof
