module

public import HTProof.Analysis.GrassmannIdentify
public import HTProof.Universal.GraphCollisionSlots

/-!
# Pullback of the test differentials to the diagonal

Layer U, towards U8(d). This step takes place before integrating the positions.
The scalar coefficients of the test are still evaluated at the original positions.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- Identify the differential at every vertex with the corresponding differential
at the last vertex. This is pullback by the map sending every vertex to the last. -/
def diagDir (j : PosDir (n + 1) H T) : PosDir (n + 1) H T :=
  toLex (Fin.last n, (ofLex j).2)

/-- The ordered product of the differentials of a term in the slot expansion. -/
noncomputable def Graph.slotForm (G : Graph (n + 1) m) (D : Finset (Slot m H T)) :
    Grassmann (GraphDir n m H T) :=
  ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ
    (if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2)).prod

variable (G : Graph (n + 1) (m + 1))

/-- A surviving term already contains a full set of relative differentials in
each direction. Wedging it with another difference gives zero. -/
theorem Graph.lift_slotForm_θ (hl : G.Laman H T) (e : Fin (m + 1))
    (I : Finset (PosDir (n + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hD : G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0)
    (j : PosDir (n + 1) H T) :
    posEmbed (Grassmann.θ j) * G.lift.slotForm D =
      posEmbed (Grassmann.θ (diagDir j)) * G.lift.slotForm D := by
  classical
  let c := ofLex (ofLex j).2
  let p : Fin (n + 1) → (GraphDir (n + 1) (m + 1) H T → ℂ) := fun v => posVec v (toLex c)
  obtain ⟨W, hr, hm⟩ := exists_relative_span (n := n) (m := m + 1) c
  let w : Slot (m + 1) H T → (GraphDir (n + 1) (m + 1) H T → ℂ) :=
    fun i => if i ∈ D then timeVec i.1 else G.lift.posE i.1 i.2
  let Q := Dᶜ.filter fun i => i.2 = c
  let l := slotList (m + 1) H T
  let l' := (l.filter fun i => i ∈ Q).map w
  have hlen : l'.length = n := by
    have heq : (l.filter fun i => i ∈ Q).toFinset = Q := by
      ext i
      simp [l, mem_slotList]
    unfold l'
    rw [List.length_map,
      ← List.toFinset_card_of_nodup (slotList_nodup.filter _), heq]
    exact G.lift_slot_saturation hl e I D hD c
  have hw : ∀ x ∈ l', x ∈ W := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hQ : i ∈ Q := by simpa using (List.mem_filter.mp hi).2
    obtain ⟨hnot, hi'⟩ := Finset.mem_filter.mp hQ
    rw [show w i = G.lift.posE i.1 i.2 from ite_eq_right (Finset.mem_compl.mp hnot),
      hi', G.lift_posE]
    simpa only [sub_sub_sub_cancel_right] using W.sub_mem (hm (G.src i.1)) (hm (G.tgt i.1))
  let d := p (ofLex j).1 - p (Fin.last n)
  have hsub : (d :: l').Sublist (d :: l.map w) :=
    List.Sublist.cons_cons _ (List.filter_sublist.map w)
  have hz := Grassmann.prod_map_ι_eq_zero_of_sublist hsub W
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · exact hm _
      · exact hw x h)
    (by rw [List.length_cons, hlen]; omega)
  rw [posEmbed_θ, posEmbed_θ, ← sub_eq_zero, ← sub_mul]
  change (ExteriorAlgebra.ι ℂ (p (ofLex j).1) - ExteriorAlgebra.ι ℂ (p (Fin.last n))) *
    G.lift.slotForm D = 0
  rw [← map_sub]
  simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, d, l, w,
    Graph.slotForm] using hz

/-- Evaluate the position differentials against a fixed term of the graph form. -/
noncomputable def testAgainst (K : Finset (Fin m)) (η : Grassmann (GraphDir n m H T)) :
    Grassmann (PosDir n H T) →ₗ[ℂ] ℂ :=
  (Grassmann.coeff K ∘ₗ fibreMap n m H T) ∘ₗ
    (LinearMap.mulRight ℂ η ∘ₗ posEmbed.toLinearMap)

theorem Graph.lift_slotForm_diag (hl : G.Laman H T) (e : Fin (m + 1))
    (D : Finset (Slot (m + 1) H T)) (a : Grassmann (PosDir (n + 1) H T)) :
    testAgainst (Finset.univ.erase e) (G.lift.slotForm D) a =
      testAgainst (Finset.univ.erase e) (G.lift.slotForm D) (Grassmann.identify diagDir a) := by
  by_cases hx : ∃ I, G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0
  · obtain ⟨I, hD⟩ := hx
    refine Grassmann.apply_identify _ _ (fun x j => ?_) a
    simp only [testAgainst, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, map_mul, mul_assoc]
    rw [G.lift_slotForm_θ hl e I D hD j]
  · push Not at hx
    have hz : testAgainst (Finset.univ.erase e) (G.lift.slotForm D) = 0 :=
      Grassmann.monomial.ext fun I => hx I
    rw [hz]
    rfl

/-- The diagonal identification on the test differentials can be made under
the integral, without changing the coefficient functions. -/
theorem Graph.lift_anchoredForm_diag (hl : G.Laman H T) (e : Fin (m + 1))
    (a : Grassmann (PosDir (n + 1) H T)) (x : Fin (n + 1) → Space H T)
    {t : Fin (m + 1) → ℝ} (ht : ∀ i, 0 < t i) :
    testAgainst (Finset.univ.erase e) (G.lift.anchoredForm 0 0 (x, t)) a =
      testAgainst (Finset.univ.erase e) (G.lift.anchoredForm 0 0 (x, t))
        (Grassmann.identify diagDir a) := by
  let F := fun b : Grassmann (PosDir (n + 1) H T) =>
    (Grassmann.coeff (Finset.univ.erase e) ∘ₗ fibreMap (n + 1) (m + 1) H T)
      ∘ₗ LinearMap.mulLeft ℂ (posEmbed b)
  change F a _ = F (Grassmann.identify diagDir a) _
  rw [G.lift.apply_anchoredForm_eq_sum (F a) 0 0 ht,
    G.lift.apply_anchoredForm_eq_sum (F (Grassmann.identify diagDir a)) 0 0 ht]
  refine Finset.sum_congr rfl fun D _ => ?_
  have heq : G.lift.slotConst (F a) D =
      G.lift.slotConst (F (Grassmann.identify diagDir a)) D := G.lift_slotForm_diag hl e D a
  rw [heq]

/-- **Diagonal pullback of the differentials in a Laman face of U8(d).**
This equality holds at every positive choice of times, for every shift word.
There is no small-scale limit or analytic hypothesis on the test in this step. -/
theorem Graph.coeff_wD_diag (hl : G.Laman H T) (e : Fin (m + 1))
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) {t : Fin (m + 1) → ℝ} (ht : ∀ i, 0 < t i) :
    Grassmann.coeff (Finset.univ.erase e) (G.wD a q t) =
      Grassmann.coeff (Finset.univ.erase e)
        (G.wD (fun x => Grassmann.identify diagDir (a x)) q t) := by
  rw [G.wD_eq_wA, G.wD_eq_wA, Graph.wA, Graph.wA, fibreIntegral_eq_fibre,
    fibreIntegral_eq_fibre, Form.fibre, Form.fibre, Grassmann.coeff_integral,
    Grassmann.coeff_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul]
  exact congrArg (fun b : ℂ => G.lift.zFactor q (x, t) • b) (G.lift_anchoredForm_diag hl e (a x) x ht)

end HTProof
