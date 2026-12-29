module

public import HTProof.Universal.IntrinsicPureLimit
public import HTProof.Universal.IntrinsicWeightLimit
public import HTProof.Universal.IntrinsicWeightWave

/-!
# The weight of a mixed graph is the convergent integral of statement U6

Layer U, for D8 in section 7 of `SPEC.md`. A tight graph with bulk and defect vertices contributes
to the vector field of the coupling on the defect by the limit of its boundary terms at small
scales, `localValue`. This limit is the action of a polynomial in the momenta on the test form. In
`IntrinsicPolynomial.lean` such a polynomial, `mixedPoly`, is only shown to exist. Here it is
computed (`local_integral`):

  `localValue D G E u a = action a (integralPoly D G E u t s)`   for every test form `a`.

The value of `integralPoly` at tangential momenta `lam` of the vertices other than the last one and
normal momenta `mu` of the bulk vertices is, for a tight graph `G` (`eval_integralPoly`),

  `weightConst D G h t r s * planeWeight G (G.contract D) (clocks D G) lam mu 0 0 q w t s`.

Here `planeWeight` is the absolutely convergent integral of the plane waves over the positions,
modulo translations along the defect, and over the times, modulo scaling. The words `q` and `w` are
the derivatives in the tangential and in the normal shifts. The constant is a sign times `π^(-h)`,
given in `weightConst_eq`. A derivative in a normal shift of an edge of the defect gives zero.

The momentum of the last vertex in the directions of the defect is set to zero. This is no
restriction: the action is integrated over the defect, so a polynomial matters only modulo the total
tangential momentum. For the same reason `mixedPoly` need not be equal to `integralPoly`; their
actions agree (`action_mixedPoly`).

The proof computes the limit at fixed ratios of the times (`density_limit`), whose values at the
momenta are those of the integrand of `planeWeight`, and integrates over the ratios by dominated
convergence (`Diagram.critical_limit`). In `planeWeight` the tangential positions come before the
normal ones. The integral with the positions in the order of `SPEC.md` and the sign `σ(Γ)` are in
`IntrinsicWeightWhole.lean`.

**Sources.** Graphs with vertices in the bulk and on a defect, and their weights, are in
Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Defect Integrals"). For `H = 0` see Kontsevich
(q-alg/9709040, section 6.2) for a half plane and its boundary line, and Idrissi (arXiv:1809.07667,
section 4.2) for `ℝ^t` in `ℝ^(t+s)`, `t ≥ 1` and `s ≥ 2`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory MvPolynomial Filter Topology
open scoped Classical

section Value

variable {n m k l h t r s : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}

/-- The limit of the boundary terms, when the derivatives `x` in the shifts split into a word `q` in
the tangential and a word `w` in the normal directions. -/
theorem local_weight (hl : Laman D G (G.edgeSet D) h t r s) (hg : G.Connected) (hd : D.Nonempty)
    (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (q : Fin k → Fin (m+1) × Fin h)
    (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r) {c : ℕ} (x : Fin c → Fin (m+1) × Fin (h+r))
    (hx : ∀ z : Points D h t r s (m+1), G.lift.zFactor x (ambient D z) =
      G.lift.zFactor q (z.1.1, z.2) * (G.contract D).zFactor w (z.1.2, z.2 ∘ clocks D G))
    (a : Probe (n+1) h t r s) :
    localValue D G (G.edgeSet D) x a = action a (weightConst D G h t r s •
      rename (modeIndex D h r) (weightPoly D G t s q w)) := by
  let b := a.scalarize (Fin.last n)
  let d : Diagram h t r s :=
    ⟨n+1, m, c, D, hd, hu, G, hg, G.edgeSet D, Finset.Subset.refl _, b.a, b.test, x⟩
  have hb := G.connected_contract D hg hd
  let A := fun (e : Fin (m+1)) (y : Times m) => Classical.epsilon (G.IsResponse (faceTimes e y))
  let E := fun (e : Fin (m+1)) (y : Times m) =>
    Classical.epsilon ((G.contract D).IsResponse (faceTimes e y ∘ clocks D G))
  let Q := fun (e : Fin (m+1)) (y : Times m) => jointPoly D G (G.contract D) (clocks D G)
    (faceTimes e y) (A e y) (E e y) h t r s q w (Finset.univ.erase e)
  let κ := phase D G h t r s (List.finRange (m+1)) * rootFactor n h t
  let p := fun (e : Fin (m+1)) (y : Times m) => (-1 : ℂ) ^ e.val * (κ * action a
    (normalization D h r • rename (modeIndex D h r) (Q e y)))
  have hA (e y) (hy : y ∈ timeCube m) : G.IsResponse (faceTimes e y) (A e y) :=
    Classical.epsilon_spec (G.exists_response hg (faceTimes_pos e hy))
  have hE (e y) (hy : y ∈ timeCube m) :
      (G.contract D).IsResponse (faceTimes e y ∘ clocks D G) (E e y) :=
    Classical.epsilon_spec ((G.contract D).exists_response hb fun i => faceTimes_pos e hy _)
  -- the limit of the boundary terms as the sum over the faces of integrals over the ratios
  have hlim (e y) (hy : y ∈ timeCube m) :
      Tendsto (fun L => d.rescaled e L y) (𝓝[>] 0) (𝓝 (p e y)) := by
    change Tendsto (fun L : ℝ => L ^ m • (d.faceSign e * integratePos
      (Intrinsic.density D G (G.edgeSet D) h t r s x b.a (Finset.univ.erase e))
      (Fin.insertNth (α := fun _ => ℝ) e L (L • y)))) _ _
    simp only [insertNth_scale, ← mul_smul_comm, d.faceSign_eq]
    exact (density_limit hg hd hl (by simp) (faceTimes_pos e hy) (hA e y hy) (hE e y hy) q w x hx
      a).2.const_mul _
  have hcrit (e) := d.critical_limit hc hl e (p e) (hlim e)
  have hval : localValue D G (G.edgeSet D) x a = ∑ e, ∫ y in timeCube m, p e y := by
    rw [local_volume x hg hd hu (Finset.Subset.refl _) hc a (Fin.last n)]
    refine (d.localValue_eq hc b).trans (tendsto_nhds_unique (d.collapse hc) ?_)
    have h1 := (tendsto_finsetSum Finset.univ fun e _ => (hcrit e).2).sub
      ((d.kinetic_converges hc).small.const_mul ((-1 : ℂ) ^ d.positionDegree))
    rwa [mul_zero, sub_zero] at h1
  -- on polynomials of the degree of the weight the action is a finite sum of evaluations
  let J : Module.Dual ℂ (MvPolynomial (Modes n Dᶜ.card h r) ℂ) :=
    action a ∘ₗ (rename (modeIndex D h r)).toLinearMap
  obtain ⟨S, c', hJ⟩ := exists_eval_sum_homogeneous
    (degree n Dᶜ.card (m+1) (G.edgeSet D)ᶜ.card h r k l) J
  let F := fun (v : Modes n Dᶜ.card h r → ℂ) (e : Fin (m+1)) (y : Times m) =>
    faceDensity G (G.contract D) (clocks D G) (fun i a => v (.inl (i, a)))
      (fun i a => v (.inr (i, a))) 0 0 q w t s e y
  have hp (e y) (hy : y ∈ timeCube m) :
      p e y = ∑ v ∈ S, c' v * (weightConst D G h t r s * F v e y) := by
    have h1 : action a (normalization D h r • rename (modeIndex D h r) (Q e y)) =
        ∑ v ∈ S, c' v * (normalization D h r * eval v (Q e y)) := by
      rw [map_smul, smul_eq_mul, show action a (rename (modeIndex D h r) (Q e y)) = J (Q e y) from
        rfl, hJ _ (jointPoly_homogeneous D G _ _ q w _ _ _ hg hb (faceTimes_pos e hy) (hA e y hy)
          (hE e y hy) _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [p, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 := eval_jointPoly (t := t) (s := s) D G (G.contract D) (clocks D G) q w _ _ _ hg hb
      (faceTimes_pos e hy) (hA e y hy) (hE e y hy) (Finset.univ.erase e)
      (fun i a => v (.inl (i, a))) fun i a => v (.inr (i, a))
    rw [momenta_eta] at h2
    rw [show normalization D h r * eval v (Q e y) = _ from h2]
    simp only [F, faceDensity_coeff, weightConst, κ]
    ring
  have hi (v e) : IntegrableOn (F v e) (timeCube m) volume :=
    weight_integrable D G hg hd _ _ q w hu e
  have hw (v) : ∑ e, ∫ y in timeCube m, F v e y = eval v (weightPoly D G t s q w) := by
    conv_rhs => rw [← momenta_eta v]
    exact (eval_weightPoly D G hg hd hu _ _ q w).symm
  rw [hval, map_smul, smul_eq_mul,
    show action a (rename (modeIndex D h r) (weightPoly D G t s q w)) = J (weightPoly D G t s q w)
      from rfl, hJ _ (weightPoly_homogeneous D G hg hd hu q w)]
  calc ∑ e, ∫ y in timeCube m, p e y
    _ = ∑ e, ∑ v ∈ S, c' v * (weightConst D G h t r s * ∫ y in timeCube m, F v e y) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [setIntegral_congr_fun measurableSet_timeCube (hp e),
        integral_finsetSum _ fun v _ => ((hi v e).const_mul _).const_mul _]
      simp only [integral_const_mul]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hw v, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring

end Value

section Words

theorem zFactor_get {n m H T : ℕ} (G : Graph (n+1) m) (l : List (Fin m × Fin H))
    (p : GraphSpace n m H T) :
    G.zFactor l.get p = (l.map fun i => -yCoord i.2 (G.anchoredEdgeMap i.1 p)).prod := by
  let f := fun i : Fin m × Fin H => -yCoord i.2 (G.anchoredEdgeMap i.1 p)
  change ∏ i, f (l.get i) = _
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem zFactor_ofFn {n m k H T : ℕ} (G : Graph (n+1) m) (u : Fin k → Fin m × Fin H)
    (p : GraphSpace n m H T) : G.zFactor (List.ofFn u).get p = G.zFactor u p := by
  rw [zFactor_get, zFactor, List.map_ofFn, List.prod_ofFn]
  rfl

variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)

/-- The derivatives in the tangential shifts, in their order. -/
def tangentShifts (x : List (Fin m × Fin (h+r))) : List (Fin m × Fin h) :=
  x.filterMap fun i => Fin.addCases (fun a => some (i.1, a)) (fun _ => none) i.2

/-- The derivatives in the normal shifts of the bulk edges, in their order. A bulk edge is given by
its number among the bulk edges. -/
def normalShifts (x : List (Fin m × Fin (h+r))) : List (Fin (G.edgeSet D)ᶜ.card × Fin r) :=
  x.filterMap fun i => Fin.addCases (fun _ => none) (fun a => if he : i.1 ∈ (G.edgeSet D)ᶜ then
    some ((G.outerEdge D).symm ⟨i.1, he⟩, a) else none) i.2

/-- There is no derivative in a normal shift of an edge of the defect. -/
def ProperShifts (x : List (Fin m × Fin (h+r))) : Prop :=
  ∀ i ∈ x, i.1 ∈ G.edgeSet D → i.2.val < h

variable {D G}

/-- The derivatives in the shifts split into the tangential and the normal ones. -/
theorem zFactor_shifts {x : List (Fin m × Fin (h+r))} (hx : ProperShifts D G x)
    (z : Points D h t r s m) : G.lift.zFactor x.get (ambient D z) =
      G.lift.zFactor (tangentShifts x).get (z.1.1, z.2) *
        (G.contract D).zFactor (normalShifts D G x).get (z.1.2, z.2 ∘ clocks D G) := by
  simp only [zFactor_get]
  induction x with
  | nil => simp [tangentShifts, normalShifts]
  | cons i x ih =>
    have hi := ih fun j hj => hx j (List.mem_cons_of_mem _ hj)
    obtain ⟨e, a⟩ := i
    rw [List.map_cons, List.prod_cons, hi]
    induction a using Fin.addCases with
    | left a =>
      simp only [tangentShifts, normalShifts, List.filterMap_cons, Fin.addCases_left, List.map_cons,
        List.prod_cons, shift_left, mul_assoc]
    | right a =>
      have he : e ∈ (G.edgeSet D)ᶜ := Finset.mem_compl.mpr fun h' => by
        have := hx _ List.mem_cons_self h'
        simp at this
      have hc : clocks D G ((G.outerEdge D).symm ⟨e, he⟩) = e := by
        change ((G.outerEdge D) ((G.outerEdge D).symm ⟨e, he⟩)).val = e
        rw [OrderIso.apply_symm_apply]
      have hs := shift_right D G ((G.outerEdge D).symm ⟨e, he⟩) a z
      rw [hc] at hs
      simp only [tangentShifts, normalShifts, List.filterMap_cons, Fin.addCases_right, he,
        ↓reduceDIte, List.map_cons, List.prod_cons, hs]
      ring

theorem zFactor_improper {x : List (Fin m × Fin (h+r))} (hx : ¬ ProperShifts D G x)
    (z : Points D h t r s m) : G.lift.zFactor x.get (ambient D z) = 0 := by
  unfold ProperShifts at hx
  push Not at hx
  obtain ⟨⟨e, a⟩, hi, he, ha⟩ := hx
  rw [zFactor_get]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hi, ?_⟩)
  induction a using Fin.addCases with
  | left a => exact absurd a.isLt (not_lt.mpr ha)
  | right a => rw [shift_zero D G he, neg_zero]

end Words

section Polynomial

variable {n k h t r s : ℕ}

/-- The momenta of the letters: tangential momenta `lam` at the vertices except the last one, and
normal momenta `mu` at the bulk vertices. -/
def ambientMomenta (D : Finset (Fin (n+1))) (lam : Fin n → Fin h → ℂ)
    (mu : Fin Dᶜ.card → Fin r → ℂ) (i : Fin (n+1) × Fin (h+r)) : ℂ :=
  Fin.addCases (fun a => Fin.lastCases (motive := fun _ => ℂ) 0 (fun v => lam v a) i.1)
    (fun a => if hv : i.1 ∈ Dᶜ then mu ((outerVertex D).symm ⟨i.1, hv⟩) a else 0) i.2

theorem ambientMomenta_mode (D : Finset (Fin (n+1))) (lam : Fin n → Fin h → ℂ)
    (mu : Fin Dᶜ.card → Fin r → ℂ) :
    ambientMomenta D lam mu ∘ modeIndex D h r = momenta lam mu := by
  funext i
  rcases i with ⟨v, a⟩ | ⟨v, a⟩
  · simp [ambientMomenta, modeIndex, momenta]
  · simp [ambientMomenta, modeIndex, momenta]

/-- **The weight of a mixed graph as an operator on the letters.** For a tight graph it is the
polynomial in the momenta whose values are the integrals of the plane waves, times `weightConst`;
otherwise it is zero. The word `u` lists the derivatives in the shifts. -/
def integralPoly {m : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+r)) (t s : ℕ) : Momenta (n+1) h r :=
  match m with
  | 0 => 0
  | _+1 => if Laman D G E h t r s ∧ ProperShifts D G (List.ofFn u) then
      weightConst D G h t r s • rename (modeIndex D h r) (weightPoly D G t s
        (tangentShifts (List.ofFn u)).get (normalShifts D G (List.ofFn u)).get)
    else 0

theorem mode_allowed (D : Finset (Fin (n+1))) (P : MvPolynomial (Modes n Dᶜ.card h r) ℂ) :
    rename (modeIndex D h r) P ∈ allowedSpan D h r := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial d c =>
    rw [show MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, ← variablesOf_list, rename_variablesOf]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    intro i hi hD
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rcases j with ⟨v, a⟩ | ⟨v, a⟩
    · exact a.isLt
    · exact absurd hD (Finset.mem_compl.mp (outerVertex D v).prop)

theorem integralPoly_allowed {m : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m)
    (E : Finset (Fin m)) (u : Fin k → Fin m × Fin (h+r)) :
    integralPoly D G E u t s ∈ allowedSpan D h r := by
  cases m with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    rw [integralPoly]
    split
    · exact Submodule.smul_mem _ _ (mode_allowed D _)
    · exact Submodule.zero_mem _

theorem integralPoly_zero {m : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) m} {E : Finset (Fin m)}
    (u : Fin k → Fin m × Fin (h+r)) (hl : ¬ Laman D G E h t r s) :
    integralPoly D G E u t s = 0 := by
  cases m with
  | zero => rfl
  | succ m => exact ite_eq_right fun hh => hl hh.1

/-- **The values of the polynomial** at the momenta are the integrals of the plane waves, up to the
explicit constant `weightConst_eq`. -/
theorem eval_integralPoly {m : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}
    (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (hl : Laman D G (G.edgeSet D) h t r s) {u : Fin k → Fin (m+1) × Fin (h+r)}
    (hx : ProperShifts D G (List.ofFn u)) (lam : Fin n → Fin h → ℂ)
    (mu : Fin Dᶜ.card → Fin r → ℂ) :
    eval (ambientMomenta D lam mu) (integralPoly D G (G.edgeSet D) u t s) =
      weightConst D G h t r s * planeWeight G (G.contract D) (clocks D G) lam mu 0 0
        (tangentShifts (List.ofFn u)).get (normalShifts D G (List.ofFn u)).get t s := by
  rw [integralPoly, ite_eq_left ⟨hl, hx⟩, smul_eval, eval_rename, ambientMomenta_mode,
    eval_weightPoly D G hg hd hu]

variable {m : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) m} {E : Finset (Fin m)}
  (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
  (u : Fin k → Fin m × Fin (h+r)) (a : Probe (n+1) h t r s)

include hg hd hu had hc

/-- **The limit of the boundary terms of the whole graph is the action of the integral of the plane
waves**, on every test form. -/
theorem local_integral : localValue D G E u a = action a (integralPoly D G E u t s) := by
  by_cases hl : Laman D G E h t r s
  swap
  · rw [integralPoly_zero u hl, local_polynomial D G E u hg hd hu had hc,
      poly_zero D G E u hg hd hu had hc hl]
  obtain rfl := hl.2.1
  cases m with
  | zero => exact (tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq.trans (map_zero _).symm
  | succ m =>
    rw [integralPoly]
    by_cases hx : ProperShifts D G (List.ofFn u)
    · rw [ite_eq_left ⟨hl, hx⟩]
      exact local_weight hl hg hd hu hc _ _ u
        (fun z => (zFactor_ofFn _ u _).symm.trans (zFactor_shifts hx z)) a
    · rw [ite_eq_right fun hh => hx hh.2, map_zero]
      refine (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
        ?_)).limUnder_eq
      exact (probe_zero u a had (fun z _ => .inl ((zFactor_ofFn _ u _).symm.trans
        (zFactor_improper hx z))) hL).symm

/-- The polynomial chosen in `IntrinsicPolynomial.lean` and the integral act in the same way. -/
theorem action_mixedPoly : action a (mixedPoly D G E u t hg hd hu had hc) =
    action a (integralPoly D G E u t s) :=
  (local_polynomial D G E u hg hd hu had hc a).symm.trans
    (local_integral hg hd hu had hc u a)

end Polynomial

end HTProof.Graph.Defect.Intrinsic
end
