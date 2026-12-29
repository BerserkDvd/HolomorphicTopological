module

public import HTProof.Universal.Wall.WickOrder
public import HTProof.Universal.FaceMajorants

/-!
# The kernels of graphs are regular

Layer U, for statement D13 of `SPEC.md`. Let `G` be a connected graph with vertices `D` on the wall
and with at least one vertex in the bulk. For test data the integrals of its value and of its upper
faces converge absolutely, and the integrals over the positions have an integrable bound: the
kernels are `Regular` (`value_regular`, `face_regular`). There may be no vertices on the wall and no
edges.

There is no new estimate. For a graph with edges and with vertices of both kinds this is the
convergence theorem `test_converges` of the library, and for a graph with bulk vertices only it is
`Decay.bound` and `Decay.upper_bound`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Grassmann
open scoped Classical

/-- The coordinates along the wall of all vertices and the normal coordinates of the vertices in the
bulk. -/
def splitPositions {n : ℕ} (D : Finset (Fin n)) (h t r s : ℕ) :
    Positions n (h+r) (t+s) →L[ℝ] JointSpace n Dᶜ.card h t r s := LinearMap.toContinuousLinearMap
  { toFun := fun x => (fun v => ((x v).1 ∘ Fin.castAdd r, (x v).2 ∘ Fin.castAdd s),
      fun i => ((x (outerVertex D i)).1 ∘ Fin.natAdd h, (x (outerVertex D i)).2 ∘ Fin.natAdd t))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem splitPositions_merge {n h t r s : ℕ} (D : Finset (Fin n))
    (z : JointSpace n Dᶜ.card h t r s) : splitPositions D h t r s (merge D h t r s z) = z := by
  have h1 := congrArg Prod.fst (tangent_ambient (m := 0) D (z, 0))
  have h2 := congrArg Prod.fst (normal_ambient (m := 0) D (z, 0))
  exact Prod.ext h1 h2

theorem insertNth_cube {m : ℕ} {L : ℝ} (hL : 0 < L) (e : Fin (m+1)) {x : Times m}
    (hx : x ∈ cube m L) : Fin.insertNth (α := fun _ => ℝ) e L x ∈ cube (m+1) L := by
  change ∀ i, i ∈ Set.univ → Fin.insertNth (α := fun _ => ℝ) e L x i ∈ Set.Ioc (0 : ℝ) L
  rw [Fin.forall_iff_succAbove e]
  refine ⟨fun _ => by simp [hL], fun j _ => ?_⟩
  rw [Fin.insertNth_apply_succAbove]
  exact hx j trivial

/-- The bound for graphs with bulk vertices only is a product of powers of the times. -/
theorem heatMajorant_eq (m : ℕ) :
    ∃ s : ℝ, -1 < s ∧ ∀ x : Times m, heatMajorant x = ∏ i, x i ^ s := by
  cases m with
  | zero => exact ⟨0, by norm_num, fun x => by simp [heatMajorant]⟩
  | succ m => exact ⟨_, lt_add_of_pos_right _ (by positivity), fun x => rfl⟩

variable {n m k h t : ℕ} {D : Finset (Fin n)} {L : ℝ} (hL : 0 < L)
include hL

/-- **The kernel of the value is regular**, for every connected graph with a vertex in the bulk. -/
theorem value_regular {G : Graph n m} {E : Finset (Fin m)} (u : Fin k → Fin m × Fin (h+0))
    (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (hu : Dᶜ.Nonempty) :
    Regular L (merge D h t 0 1) (wickKernel D G u (propagatorPart D G E h t 0 1)) := by
  have h0 {a : TestForm n (h+0) (t+1)} (ha : IsTestData a) {x : Times m} (hx : x ∈ cube m L) :=
    (wickDensity_integrable (u := u) hg hE ha (cube_pos hx)).1
  cases m with
  | zero =>
    refine .of_eq (s := 0) (by norm_num) (splitPositions_merge D) fun {a} ha =>
      ⟨1, fixedValue D G E u a, fun x hx => ⟨h0 ha hx, (one_mul _).symm⟩, Integrable.of_finite,
        ‖fixedValue D G E u a 0‖, fun x _ => ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  | succ m =>
    rcases D.eq_empty_or_nonempty with rfl | hd
    · obtain rfl : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
        Finset.notMem_empty _ ((G.mem_edgeSet ∅ e).mp (hE he)).1
      obtain ⟨s, hs, hm⟩ := heatMajorant_eq (m+1)
      refine .of_eq hs (splitPositions_merge _) fun {a} ha =>
        ⟨_, _, fun x hx => ⟨h0 ha hx, bulk_value u a G (cube_pos hx)⟩,
          G.integrableOn_wD hg (by omega) ha u hL, ?_⟩
      simp only [← hm]
      exact (hg.decay ha).bound u (by omega) hL
    · refine .of_eq (exponent_gt m) (splitPositions_merge D) fun {a} ha => ?_
      have h1 := test_converges hg hd hu hE one_pos u ha Finset.univ
      obtain ⟨C, -, hC⟩ := scaled_bound hL (h1.bound hL)
      let d : Diagram h t 0 1 := ⟨n, m, k, D, hd, hu, G, hg, E, hE, a, ha, u⟩
      exact ⟨mixedOrder D E h t 0 1, _, fun x hx =>
        ⟨h0 ha hx, (d.fixed_value a (cube_pos hx)).symm⟩, h1.absolute hL, C, hC⟩

/-- **The kernel of an upper face is regular**, for every connected graph with a vertex in the
bulk. -/
theorem face_regular {G : Graph n (m+1)} {E : Finset (Fin (m+1))}
    (u : Fin k → Fin (m+1) × Fin (h+0)) (hg : G.Connected) (hE : E ⊆ G.edgeSet D)
    (hu : Dᶜ.Nonempty) (e : Fin (m+1)) :
    Regular L (merge D h t 0 1) fun x => wickKernel D G u (facePart D G E h t 0 1 e)
      (Fin.insertNth (α := fun _ => ℝ) e L x) := by
  have h0 {x : Times m} (hx : x ∈ cube m L) := insertNth_pos e hL (cube_pos hx)
  have h1 {a : TestForm n (h+0) (t+1)} (ha : IsTestData a) {x : Times m} (hx : x ∈ cube m L) :=
    (wickDensity_integrable (u := u) hg hE ha (h0 hx)).2 e
  -- the signs are moved to the other side
  have h2 {N i : ℕ} {c y y' : ℂ} (hy : c * y = (-1) ^ N * ((-1) ^ i * y')) :
      y' = (-1) ^ i * (-1) ^ N * c * y := by
    have hs (j : ℕ) : (-1 : ℂ) ^ j * (-1) ^ j = 1 := pow_mul_pow_eq_one j (by simp)
    linear_combination -(-1 : ℂ) ^ i * (-1) ^ N * hy - y' * ((-1 : ℂ) ^ i * (-1) ^ i * hs N + hs i)
  rcases D.eq_empty_or_nonempty with rfl | hd
  · obtain rfl : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      Finset.notMem_empty _ ((G.mem_edgeSet ∅ e).mp (hE he)).1
    obtain ⟨s, hs, hm⟩ := heatMajorant_eq m
    refine .of_eq hs (splitPositions_merge _) fun {a} ha =>
      ⟨_, _, fun x hx => ⟨h1 ha hx, h2 (bulk_face a G u e (h0 hx))⟩, ?_⟩
    simp only [← hm]
    exact ⟨Decay.rectFace_upper_integrable G u (hg.decay ha) (by omega) e hL,
      (hg.decay ha).upper_bound G u e (by omega) hL⟩
  · refine .of_eq (exponent_gt m) (splitPositions_merge D) fun {a} ha => ?_
    have h3 := test_converges hg hd hu hE one_pos u ha (Finset.univ.erase e)
    obtain ⟨C, -, hC⟩ := scaled_bound hL (h3.bound hL)
    let d : Diagram h t 0 1 := ⟨n, m, k, D, hd, hu, G, hg, E, hE, a, ha, u⟩
    refine ⟨_, _, fun x hx => ⟨h1 ha hx, h2 (d.fixed_face a e (h0 hx))⟩,
      h3.face_integrable (d.faceSign e) e hL, ‖d.faceSign e‖ * (C * L ^ exponent m),
        fun x hx => ?_⟩
    have h4 := hC _ (insertNth_cube hL e hx)
    rw [Fin.prod_univ_succAbove _ e] at h4
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h4
    rw [norm_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

end HTProof.Graph.Defect.Intrinsic
end
