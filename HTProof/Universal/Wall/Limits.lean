module

public import HTProof.Universal.Wall.BulkLimits
public import HTProof.Universal.Wall.LeafConverges
public import HTProof.Universal.Wall.LeafLimits

/-!
# The limits of the test functions and of the cut-offs, for one graph

Layer U, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate `u` is zero.

* The test functions `plateau L j m k` are smooth with compact support. If the letters `P(∂) e` of
  the vertices are evaluated on them, and joined to the sources on the wall, then for `k → ∞` the
  value and the anomaly of a graph tend to those with the function `P(0) (m + ½ j sign u)` for every
  letter (`Diagram.letters_tendsto`, `TestIntegral.letters_tendsto`).
* The regulated value and anomaly with step functions converge if the cut-off is removed
  (`Diagram.step_cutoff`, `TestIntegral.step_cutoff`).
* The value with step functions of a graph with edges tends to zero with the scale
  (`Diagram.step_small`, `TestIntegral.step_small`).

The first statement is proved for the value and the anomaly in the order of Wick's theorem of any
connected graph with a vertex in the bulk (`IsWick.letters`). Both kinds of graphs are of this form.
The other two follow from the absolute convergence of the integrals with step functions
(`value_steps`, `face_steps`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology Graph Graph.Defect
open Graph.Defect.Intrinsic (Diagram)
open scoped Classical

/-! ### The heights of the vertices -/

/-- Almost everywhere the heights of all bulk vertices are not zero. -/
theorem TestIntegral.allPositions_onWall {h t : ℕ} (n : ℕ) :
    OnWall (allPositions n (h+0) (t+1)) ∅ := by
  refine ⟨fun v hv => absurd hv (Finset.notMem_empty v), fun v _ => ?_⟩
  let f := ((heightMap (h := h) (t := t)).comp (positionOf v)).toLinearMap
  refine measure_mono_null (t := LinearMap.ker f) (fun z hz => not_not.mp hz)
    (Measure.addHaar_submodule _ _ fun ht => ?_)
  have h1 : (fun _ => (0, fun _ => 1) : Fin n → Space (h+0) (t+1)) ∈ LinearMap.ker f :=
    ht ▸ Submodule.mem_top
  exact one_ne_zero (show (1 : ℝ) = 0 from h1)

namespace Graph.Defect.Intrinsic
attribute [local instance] jointBorel jointHaar

/-- The vertices in `D` are on the wall, and almost everywhere the others are not. -/
theorem merge_onWall {n h t : ℕ} (D : Finset (Fin n)) :
    OnWall (h := h) (t := t) (merge D h t 0 1) D := by
  refine ⟨fun v hv z => (on_ambient (m := 0) D (z, 0) v hv).2 0, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := (outerVertex D).surjective ⟨v, Finset.mem_compl.mpr hv⟩
  obtain rfl : (outerVertex D i).val = v := congrArg Subtype.val hi
  let f := (heightMap.comp ((positionOf (outerVertex D i).val).comp
    (merge D h t 0 1))).toLinearMap
  refine measure_mono_null (t := LinearMap.ker f) (fun z hz => not_not.mp hz)
    (Measure.addHaar_submodule _ _ fun ht => ?_)
  have h1 : ((0, fun _ => (0, fun _ => 1)) : JointSpace n Dᶜ.card h t 0 1) ∈ LinearMap.ker f :=
    ht ▸ Submodule.mem_top
  have h2 : f (0, fun _ => (0, fun _ => 1)) = 1 := by
    change (Fin.append _ (anchorPos _ 0 1 _ (collapse D (outerVertex D i).val)).2 :
      Fin (t+1) → ℝ) (Fin.natAdd t 0) = 1
    rw [Fin.append_right, collapse_outer, anchorPos_castSucc]
  exact one_ne_zero (h2.symm.trans h1)

/-! ### Any connected graph with a vertex in the bulk -/

section Wick

variable {n m k h t : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)} {L : ℝ}
  (hL : 0 < L) {a : TestForm n (h+0) (t+1)} (ha : IsTestData a)
include hL ha

/-- **Absolute convergence of the value with step functions**, and of the term with the
differential. -/
theorem value_steps {u : Fin k → Fin m × Fin (h+0)} (hg : G.Connected) (hE : E ⊆ G.edgeSet D)
    (hu : Dᶜ.Nonempty) (s : Steps) : ValueConverges D G E u (stepMap s n a) L ∧
      ValueConverges D G E u (stepDifferential s n a) L :=
  (value_jumpRegular hL u hg hE hu).steps hL (merge_onWall D) s ha

/-- **Absolute convergence of the upper faces with step functions.** -/
theorem face_steps {G : Graph n (m+1)} {E : Finset (Fin (m+1))} {u : Fin k → Fin (m+1) × Fin (h+0)}
    (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (hu : Dᶜ.Nonempty) (e : Fin (m+1)) (s : Steps) :
    FaceConverges D G E u (stepMap s n a) L e :=
  ((face_jumpRegular hL u hg hE hu e).steps hL (merge_onWall D) s ha).1

/-- **The limit of the test functions of the letters.** -/
theorem IsWick.letters {V : TestForm n (h+0) (t+1) → ℂ}
    {A : TestForm n (h+0) (t+1) → TestForm n (h+0) (t+1) → ℂ} (hV : IsWick L V A) (m j : ℂ)
    (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    Tendsto (fun k => V (lettersMap L j (plateau L j m k) S n a)) atTop
        (𝓝 (V (weightMap (limitWeight j m S) n a))) ∧
      Tendsto (fun k => A (lettersMap L j (plateau L j m k) S n a)
          (lettersDifferential L j (plateau L j m k) S n a)) atTop
        (𝓝 (A (weightMap (limitWeight j m S) n a)
          (weightDifferential (limitWeight j m S) 0 n a))) := by
  obtain ⟨M, _, D, G, E, u, c, c', hg, hE, hu, hV, hA⟩ := hV
  have h1 := LeafLimit.letters (n := n) (t := t) (L := L) j (plateau_limit hL j m) S
  have h2 := h1.integral (value_jumpRegular hL u hg hE hu) hL ha
  simp only [onForms_letters, lettersMap_plateauLimit j m S hL,
    lettersDifferential_plateauLimit j m S hL] at h2
  simp only [hV, hA]
  refine ⟨h2.2.2.1.const_mul c, Tendsto.const_mul c' (Tendsto.add ?_ (h2.2.2.2.const_mul _))⟩
  cases M with
  | zero => exact tendsto_const_nhds
  | succ M =>
    refine tendsto_finsetSum _ fun e _ => Tendsto.const_mul _ ?_
    have h3 := h1.integral (face_jumpRegular hL u hg hE hu e) hL ha
    simp only [onForms_letters, lettersMap_plateauLimit j m S hL] at h3
    exact h3.2.2.1

end Wick

/-! ### Graphs with vertices of both kinds -/

namespace Diagram
variable {h t : ℕ} (d : Diagram h t 0 1) {L : ℝ} (hL : 0 < L)
include hL

/-- **The limit of the test functions of the letters**, for a graph with vertices on the wall and in
the bulk. -/
theorem letters_tendsto (m j : ℂ) (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    Tendsto (fun k => d.valueWith (lettersMap L j (plateau L j m k) S) L) atTop
        (𝓝 (d.valueWith (weightMap (limitWeight j m S)) L)) ∧
      Tendsto (fun k => d.anomalyWith (lettersMap L j (plateau L j m k) S)
          (lettersDifferential L j (plateau L j m k) S) L) atTop
        (𝓝 (d.anomalyWith (weightMap (limitWeight j m S))
          (weightDifferential (limitWeight j m S) 0) L)) :=
  (d.isWick hL).letters hL d.test m j S

/-- The integrals over the positions with step functions are integrable in the times. -/
theorem steps_integrable (s : Steps) :
    IntegrableOn (integratePos (d.densityWith (stepMap s))) (cube (d.m+1) L) ∧
      IntegrableOn (integratePos (d.densityWith (stepDifferential s))) (cube (d.m+1) L) ∧
        ∀ e, IntegrableOn (d.upperWith (stepMap s) L e) (cube d.m L) := by
  have h1 : mixedOrder d.D d.E h t 0 1 ≠ 0 := by simp [mixedOrder, wickPhase]
  have h2 : mixedMaster d.D d.E h t 0 1 ≠ 0 := by simp [mixedMaster, wickPhase]
  have h3 := value_steps (u := d.q) hL d.test d.connected d.allowed d.unmarked s
  refine ⟨integrableOn_of_mul h1 h3.1.times fun x hx =>
      (d.fixed_value _ (cube_pos hx)).trans (one_mul _).symm,
    integrableOn_of_mul h1 h3.2.times fun x hx =>
      (d.fixed_value _ (cube_pos hx)).trans (one_mul _).symm, fun e =>
    integrableOn_of_mul h2 (face_steps hL d.test d.connected d.allowed d.unmarked e s).times
      fun x hx => (d.fixed_face _ e (insertNth_pos e hL (cube_pos hx))).trans
        (mul_assoc _ _ _).symm⟩

/-- **The regulated values with step functions converge**, for vertices of both kinds. -/
theorem step_cutoff (s : Steps) :
    Tendsto (fun ε => d.regulatedWith (stepMap s) ε L) (𝓝[>] 0) (𝓝 (d.valueWith (stepMap s) L)) ∧
      Tendsto (fun ε => d.regulatedAnomalyWith (stepMap s) (stepDifferential s) ε L) (𝓝[>] 0)
        (𝓝 (d.anomalyWith (stepMap s) (stepDifferential s) L)) := by
  obtain ⟨h1, h2, h3⟩ := d.steps_integrable hL s
  exact ⟨tendsto_box_cube h1, (tendsto_finsetSum _ fun e _ => tendsto_box_cube (h3 e)).sub
    ((tendsto_box_cube h2).const_mul _)⟩

omit hL in
/-- **At small scales** the values of the graphs with edges vanish, for vertices of both kinds. -/
theorem step_small (s : Steps) :
    Tendsto (fun L => d.valueWith (stepMap s) L) (𝓝[>] 0) (𝓝 0) :=
  tendsto_cube_zero (d.steps_integrable one_pos s).1

end Diagram
end Graph.Defect.Intrinsic

/-! ### Graphs with bulk vertices only -/

namespace TestIntegral
open Graph.Defect.Intrinsic Grassmann
variable {h t : ℕ} (d : TestIntegral (h+0) (t+1)) {L : ℝ} (hL : 0 < L)
include hL

/-- **The limit of the test functions of the letters**, for a graph with bulk vertices only. -/
theorem letters_tendsto (m j : ℂ) (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    Tendsto (fun k => d.valueWith (lettersMap L j (plateau L j m k) S) L) atTop
        (𝓝 (d.valueWith (weightMap (limitWeight j m S)) L)) ∧
      Tendsto (fun k => d.anomalyWith (lettersMap L j (plateau L j m k) S)
          (lettersDifferential L j (plateau L j m k) S) L) atTop
        (𝓝 (d.anomalyWith (weightMap (limitWeight j m S))
          (weightDifferential (limitWeight j m S) 0) L)) := by
  simp only [valueWith_eq, anomalyWith_eq]
  exact (isWick hL d).letters hL d.form_test m j S

section Edges
variable {n m l : ℕ} (G : Graph (n+1) (m+1)) (hG : G.Connected) (q : Fin l → Fin (m+1) × Fin (h+0))
  {a : TestForm (n+1) (h+0) (t+1)} (ha : IsTestData a)
include hG ha

/-- The integrals over the positions with step functions are integrable in the times. -/
theorem steps_integrable (s : Steps) :
    IntegrableOn (fun u => coeff Finset.univ (G.wD (stepMap s _ a) q u)) (cube (m+1) L) ∧
      IntegrableOn (fun u => coeff Finset.univ (G.wD (stepDifferential s _ a) q u))
        (cube (m+1) L) ∧
      ∀ e, IntegrableOn (fun u => coeff Finset.univ (θ e * G.wD (stepMap s _ a) q
        (Fin.insertNth (α := fun _ => ℝ) e L u))) (cube m L) := by
  have h0 : (emptySet (n+1))ᶜ.Nonempty := ⟨0, by simp [emptySet]⟩
  have h1 : wickOrder (h+0+(t+1)) (m+1) ≠ 0 := by simp [wickOrder]
  have h2 : masterOrder (h+0+(t+1)) (m+1) ≠ 0 := by simp [masterOrder]
  have h3 := value_steps (u := q) hL ha hG (Finset.empty_subset _) h0 s
  refine ⟨integrableOn_of_mul h1 h3.1.times fun x hx =>
      (bulk_value q _ G (cube_pos hx)).symm.trans (one_mul _).symm,
    integrableOn_of_mul h1 h3.2.times fun x hx =>
      (bulk_value q _ G (cube_pos hx)).symm.trans (one_mul _).symm, fun e =>
    integrableOn_of_mul h2 (face_steps hL ha hG (Finset.empty_subset _) h0 e s).times
      fun x hx => (bulk_face _ G q e (insertNth_pos e hL (cube_pos hx))).trans
        (mul_assoc _ _ _).symm⟩

end Edges

/-- **The regulated values with step functions converge**, for bulk vertices only. -/
theorem step_cutoff (s : Steps) :
    Tendsto (fun ε => d.regulatedWith (stepMap s) ε L) (𝓝[>] 0) (𝓝 (d.valueWith (stepMap s) L)) ∧
      Tendsto (fun ε => d.regulatedAnomalyWith (stepMap s) (stepDifferential s) ε L) (𝓝[>] 0)
        (𝓝 (d.anomalyWith (stepMap s) (stepDifferential s) L)) := by
  cases d with
  | vertex a ha => exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | edges G hG a ha q =>
    obtain ⟨h1, h2, h3⟩ := steps_integrable hL G hG q ha s
    exact ⟨tendsto_box_cube h1, (tendsto_finsetSum _ fun e _ => tendsto_box_cube (h3 e)).sub
      ((tendsto_box_cube h2).const_mul _)⟩

omit hL in
/-- **At small scales** only the graphs without edges contribute, for bulk vertices only. -/
theorem step_small (s : Steps) : Tendsto (fun L => d.valueWith (stepMap s) L) (𝓝[>] 0)
    (𝓝 (match d with | .vertex a _ => vertexIntegral (stepMap s 1 a) | .edges .. => 0)) := by
  cases d with
  | vertex a ha => exact tendsto_const_nhds
  | edges G hG a ha q => exact tendsto_cube_zero (steps_integrable one_pos G hG q ha s).1

end TestIntegral
end HTProof
end
