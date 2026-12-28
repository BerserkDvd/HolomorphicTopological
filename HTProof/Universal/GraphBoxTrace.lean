module

public import HTProof.Universal.GraphInteriorFace
public import HTProof.Universal.GraphCollisionIntegral

/-!
# Reconstructing the lower flux at fixed positive upper time

Layer U, statement U8(d). At a proper face, only the inner upper faces are
needed, and all exterior times range in closed intervals away from zero.
The empty face is handled by Stokes, the deepest face by the diagonal jet.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ}

section Boxes

variable (G : Graph n (m + 1)) {a : Form (Fin n → Space H T) (PosDir n H T)}

noncomputable def Graph.divDensity (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) (t : Fin (m + 1) → ℝ) : ℂ :=
  (-1 : ℂ) ^ ((H + T) * n) *
    Grassmann.coeff Finset.univ (G.wD (Form.d (posFrame n H T) a) q t)

theorem Graph.defect_eq_lowerFlux (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    defect (face (G.wD a q)) (G.divDensity a q) 0 (fun _ => L) = G.lowerFlux a q L := by
  rw [G.lowerFlux_eq hG hd ha q hL]
  simp only [defect, side, Pi.zero_apply, hL, ↓reduceIte, lt_self_iff_false, sub_zero,
    Function.comp_def, face, region, Graph.upperFace, Graph.divDensity, integral_const_mul,
    Graph.WL]

theorem Graph.defect_eq_zero (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (x y : Fin (m + 1) → ℝ)
    (h : Valid L x y) (hz : zeros x = ∅) :
    defect (face (G.wD a q)) (G.divDensity a q) x y = 0 := by
  have hp (t : Fin (m + 1) → ℝ) (ht : t ∈ Set.Icc x y) (i : Fin (m + 1)) : 0 < t i := by
    refine lt_of_lt_of_le ((h i).1.lt_of_ne fun he => ?_) (ht.1 i)
    have := (mem_zeros i).mpr he.symm
    simp [hz] at this
  refine defect_interior _ (fun t ht => G.wD_diffAt hG ha q (hp t ht)) ?_ ?_ h hz
  · intro t ht
    rw [show coordFrame (Fin (m + 1)) = timeFrame (m + 1) from rfl,
      G.d_wD hG ha q (hp t ht), map_smul, smul_eq_mul]
    rfl
  · exact continuousOn_const.mul fun t ht =>
      ((G.wD_diffAt hG ha.d q (hp t ht)) Finset.univ).continuousAt.continuousWithinAt

end Boxes

variable (G : Graph (n + 1) (m + 1))
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The polynomial of U6, defined by its values on plane waves. -/
noncomputable def Graph.momentumPoly (T : ℕ) (q : Fin k → Fin (m + 1) × Fin H) :
    MvPolynomial (Fin n × Fin H) ℂ :=
  Classical.epsilon fun P => ∀ lam : Fin n → Fin H → ℂ,
    G.I T lam 0 q = MvPolynomial.eval (fun i => lam i.1 i.2) P

theorem Graph.momentumPoly_eq (T : ℕ) (q : Fin k → Fin (m + 1) × Fin H)
    {P : MvPolynomial (Fin n × Fin H) ℂ} (he : ∀ lam : Fin n → Fin H → ℂ,
      G.I T lam 0 q = MvPolynomial.eval (fun i => lam i.1 i.2) P) :
    G.momentumPoly T q = P := by
  let p := fun Q : MvPolynomial (Fin n × Fin H) ℂ => ∀ lam : Fin n → Fin H → ℂ,
    G.I T lam 0 q = MvPolynomial.eval (fun i => lam i.1 i.2) Q
  have h := Classical.epsilon_spec (show ∃ Q, p Q from ⟨P, he⟩)
  change Classical.epsilon p = P
  exact MvPolynomial.funext fun x =>
    (h (fun v j => x (v, j))).symm.trans (he (fun v j => x (v, j)))

/-- The full diagonal contribution, extended by zero off the Laman locus. -/
noncomputable def Graph.wholeTerm
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) : ℂ := by
  classical
  exact if G.Laman H T then diagonalAction a (G.momentumPoly T q) else 0

theorem Graph.tendsto_wholeTerm (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) :
    Tendsto (G.lowerFlux a q) (𝓝[>] 0) (𝓝 (G.wholeTerm a q)) := by
  unfold Graph.wholeTerm
  split
  · rename_i hl
    obtain ⟨P, _, he, ht⟩ := G.tendsto_lowerFlux_I hG hd ha hl q
    rwa [G.momentumPoly_eq T q he]
  · exact G.tendsto_lowerFlux_of_not_laman hG hd ha (by assumption) q

private theorem mass_top (z : ℂ) (y : Fin (m + 1) → ℝ) :
    mass Finset.univ (fun _ => z) 0 y = z := by
  have hz : zeros (0 : Fin (m + 1) → ℝ) = Finset.univ := by ext; simp
  have : IsEmpty (↥((Finset.univ : Finset (Fin (m + 1)))ᶜ)) :=
    ⟨fun i => Finset.mem_compl.mp i.prop (Finset.mem_univ _)⟩
  simp [mass, hz, region, Measure.real, volume_pi_pi]

/-- **Fixed-scale reconstruction for U8(d).** It suffices to calculate each
proper trace on intervals of exterior times bounded away from zero. -/
theorem Graph.lowerFlux_of_traces (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (f : ∀ S : Finset (Fin (m + 1)), Density S)
    (hf : ∀ S, IntegrableOn (f S) (cube _ L)) (h0 : f ∅ = 0)
    (htrace : ∀ x y, Valid L x y → (zeros x).Nonempty → zeros x ≠ Finset.univ →
      Tendsto (inner (face (G.wD a q)) x y) (𝓝[>] 0)
        (𝓝 (mass (zeros x) (f (zeros x)) x y))) :
    G.lowerFlux a q L = G.wholeTerm a q +
      ∑ S ∈ Finset.univ.erase Finset.univ, ∫ t in cube (↥(Sᶜ)) L, f S t := by
  classical
  let R : ∀ S : Finset (Fin (m + 1)), Density S :=
    fun S => if S = Finset.univ then fun _ => G.wholeTerm a q else f S
  have hR (S) : IntegrableOn (R S) (cube _ L) := by
    unfold R
    split
    · refine integrableOn_const ?_
      unfold cube region
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun _ _ => measure_Ioc_lt_top.ne
    · exact hf S
  have hR0 : R ∅ = 0 := by
    have hn : (∅ : Finset (Fin (m + 1))) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    simp [R, h0, hn]
  have hF := G.faceIntegrable hG hd ha q hL
  have hg : IntegrableOn (G.divDensity a q) (cube _ L) :=
    (G.integrableOn_wD hG hd ha.d q hL).const_mul _
  rw [← G.defect_eq_lowerFlux hG hd ha q hL]
  have h : Valid L (0 : Fin (m + 1) → ℝ) (fun _ => L) := fun _ => ⟨le_rfl, hL, le_rfl⟩
  refine (eq_total hR (defect_splits hF hg) (G.defect_eq_zero hG ha q) hR0 ?_ h).trans ?_
  · intro x y hv hs
    by_cases he : zeros x = Finset.univ
    · have hx : x = 0 := funext fun i => (mem_zeros i).mp (he ▸ Finset.mem_univ _)
      rw [he, hx, show R Finset.univ = (fun _ => G.wholeTerm a q) by simp [R], mass_top]
      refine (G.tendsto_wholeTerm hG hd ha q).congr'
        (eventually_nhdsWithin_of_forall fun r hr => ?_)
      dsimp only
      rw [show shrink 0 y r = fun _ => r from funext fun i => by simp [shrink]]
      exact (G.defect_eq_lowerFlux hG hd ha q hr).symm
    · simp only [R, ite_eq_right he]
      exact tendsto_defect hF hg hv hs (htrace x y hv hs he)
  · unfold total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
      show R Finset.univ = (fun _ => G.wholeTerm a q) by simp [R], mass_top]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hz : zeros (0 : Fin (m + 1) → ℝ) = Finset.univ := by ext; simp
    simp [R, (Finset.mem_erase.mp hS).1, mass, hz, cube]
    rfl

end HTProof
