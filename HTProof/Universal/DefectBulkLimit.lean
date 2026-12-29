module

public import HTProof.Universal.DefectBulkOrder
public import HTProof.Universal.GraphBoxTrace

/-!
# Small scales for a graph with or without vertices on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). For a connected graph let
`probeFlux` be the sum of the integrals over the upper faces `{t_e = L}`, for a test form. (Test
forms are called *probes* in the names of the declarations.) It has a limit `localValue` as `L → 0`
(`probe_limit`). For a graph with a vertex on the defect this is `local_marked` in
`DefectInducedLimit.lean`. This file adds the graphs with all vertices in the bulk, since they occur
as subgraphs.

If no vertex lies on the defect, the faces are those of the graph in the bulk (`bulk_flow`,
`bulk_probe`), and the limit is the term of the whole graph in U8(d) for the bulk (`bulk_limit`).
For a Laman graph it is the action of the polynomial of U6 on the test form (`local_bulk`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology GraphDir
open scoped Classical
variable {n m h t r s k : ℕ}

/-- If no vertex lies on the defect, the flux in the direction of `t_e` is, with its sign, the
integrand of the graph in the bulk on the face where `t_e` is fixed. -/
theorem bulk_flow (G : Graph n (m+1)) (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Probe n h t r s) (e : Fin (m+1)) (τ : Times (m+1)) :
    (-1 : ℂ)^((h+t)*n + (r+s)*(emptySet n)ᶜ.card) * flow (emptySet n) G u a.a e τ =
      Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a.a u τ) := by
  have he : (h+t)*n + (r+s)*(emptySet n)ᶜ.card = (h+r+(t+s))*n := by
    simp [emptySet]
    ring
  have hF : flow (emptySet n) G u a.a e τ = ∫ x,
      current (emptySet n) (m+1) h t r s (time e) (source G u a.a (x,τ)) :=
    bulk_integral (h := h) (r := r) (t := t) (s := s)
      (fun x => current (emptySet n) (m+1) h t r s (time e) (source G u a.a (x,τ)))
  rw [he,hF,← integral_const_mul,wD_eq_wA,wA,fibreIntegral_eq_fibre,Form.fibre,marked_integral]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [time_fibre,map_smul,smul_eq_mul,current,LinearMap.comp_apply,top_empty]
  rfl

/-- If no vertex lies on the defect, the sum of the upper faces is that of the graph in the bulk. -/
theorem bulk_probe (G : Graph n (m+1)) (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Probe n h t r s) {L : ℝ} (hL : 0 < L) :
    probeFlux (emptySet n) G u a L = ∑ e, G.upperFace a.a u L e := by
  rw [probeFlux,rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.upperFace_eq_integral _ _ hL]
  apply setIntegral_congr_fun measurableSet_timeCube
  intro z _
  dsimp only
  rw [bulk_flow,upperDensity,Complex.real_smul,Complex.ofReal_pow]

/-- **If no vertex lies on the defect**, the sum of the upper faces tends for `L → 0` to the term of
the whole graph for the bulk. -/
theorem bulk_limit (G : Graph (n+1) (m+1)) (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Probe (n+1) h t r s) (hg : G.Connected) (hd : 0 < h+r+(t+s)) :
    Tendsto (probeFlux (emptySet (n+1)) G u a) (𝓝[>] 0) (𝓝 (G.wholeTerm a.a u)) := by
  have h := (G.tendsto_wholeTerm hg hd a.test u).add
    ((G.u8b hg hd a.test.d u).const_mul ((-1 : ℂ)^((h+r+(t+s))*(n+1))))
  rw [mul_zero,add_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  rw [bulk_probe G u a hL,G.lowerFlux_eq hg hd a.test u hL,sub_add_cancel]

/-- For a Laman graph without vertices on the defect, the limit is the action of the polynomial of
U6 on the test form. -/
theorem local_bulk (G : Graph (n+1) (m+1)) (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Probe (n+1) h t r s) (hg : G.Connected) (hd : 0 < h+r+(t+s))
    (hl : G.Laman (h+r) (t+s)) :
    localValue (emptySet (n+1)) G u a = diagonalAction a.a (G.momentumPoly (t+s) u) := by
  rw [localValue,(bulk_limit G u a hg hd).limUnder_eq,wholeTerm,ite_eq_left hl]

/-- **The sum of the upper faces of a connected graph has a limit** as the scale `L` tends to zero,
with or without vertices on the defect. -/
theorem probe_limit (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : Probe n h t r s) (hg : G.Connected) (hc : 0 < r+s) :
    Tendsto (probeFlux D G u a) (𝓝[>] 0) (𝓝 (localValue D G u a)) := by
  by_cases hd : D.Nonempty
  · exact (local_marked D G u hg hd hc).2 a
  rw [Finset.not_nonempty_iff_eq_empty.mp hd]
  cases m with
  | zero =>
    have hz : Tendsto (probeFlux (∅ : Finset (Fin n)) G u a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds
    rwa [localValue,hz.limUnder_eq]
  | succ m =>
    cases n with
    | zero => exact Fin.elim0 (G.src 0)
    | succ n =>
      have hh := bulk_limit G u a hg (by omega)
      change Tendsto (probeFlux (emptySet _) G u a) _ (𝓝 (localValue (emptySet _) G u a))
      rwa [localValue,hh.limUnder_eq]

end HTProof.Graph.Defect
end
