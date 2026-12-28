module

public import HTProof.Analysis.BoxTrace
public import HTProof.Analysis.BoxStokes

/-!
# Boundary contributions of a differential form on the positive orthant

Layer A. The flux on positive faces minus the integral of the differential
is additive under every cut at positive height. In a shrinking box only the
faces at the shrinking height can contribute to its limit.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology Function

variable {m : ℕ} {L : ℝ} {a b : Fin (m + 1) → ℝ}
  {F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ} {g : (Fin (m + 1) → ℝ) → ℂ}

def FaceIntegrable (L : ℝ) (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ) : Prop :=
  ∀ e c, 0 < c → c ≤ L → IntegrableOn (F e c) (cube (Fin m) L)

noncomputable def side (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (e : Fin (m + 1)) (c : ℝ) (a b : Fin (m + 1) → ℝ) : ℂ :=
  if 0 < c then ∫ u in region (a ∘ e.succAbove) (b ∘ e.succAbove), F e c u else 0

noncomputable def defect (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (g : (Fin (m + 1) → ℝ) → ℂ) (a b : Fin (m + 1) → ℝ) : ℂ :=
  (∑ e, (side F e (b e) a b - side F e (a e) a b)) - ∫ t in region a b, g t

noncomputable def inner (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (a b : Fin (m + 1) → ℝ) (r : ℝ) : ℂ :=
  ∑ e ∈ zeros a, ∫ u in region (a ∘ e.succAbove) (shrink a b r ∘ e.succAbove), F e r u

theorem side_split (hF : FaceIntegrable L F) (h : Valid L a b)
    {i e : Fin (m + 1)} (hne : i ≠ e) {c : ℝ} (hl : a i < c) (hr : c < b i)
    (t : ℝ) (ht : t ≤ L) :
    side F e t a b = side F e t a (update b i c) + side F e t (update a i c) b := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
  unfold side
  by_cases ht' : 0 < t
  · simp only [ite_eq_left ht', update_comp_eq_of_injective _ Fin.succAbove_right_injective]
    exact integral_split (hF e t ht' ht) (a := a ∘ e.succAbove) (b := b ∘ e.succAbove)
      (fun k => h _) j c hl hr
  · simp [ht']

theorem defect_splits (hF : FaceIntegrable L F) (hg : IntegrableOn g (cube _ L)) :
    Splits L (defect F g) := by
  intro a b h i c hl hr
  have hg' := integral_split hg h i c hl hr
  dsimp only at hg'
  unfold defect
  rw [hg', ← add_sub_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = i
  · subst i
    have hu (d : Fin (m + 1) → ℝ) : update d e c ∘ e.succAbove = d ∘ e.succAbove :=
      funext fun j => update_of_ne (e.succAbove_ne j) _ _
    simp only [side, hu, update_self]
    ring
  · rw [update_of_ne he, update_of_ne he, side_split hF h (Ne.symm he) hl hr _ (h e).2.2,
      side_split hF h (Ne.symm he) hl hr _ ((h e).2.1.le.trans (h e).2.2)]
    ring

theorem side_vanish (hF : FaceIntegrable L F) (h : Valid L a b)
    (hs : (zeros a).Nonempty) (e : Fin (m + 1)) (he : a e ≠ 0) (t : ℝ) (ht : t ≤ L) :
    Tendsto (fun r => side F e t a (shrink a b r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨i, hi⟩ := hs
  have hi' := (mem_zeros i).mp hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ e from fun h => he (h ▸ hi'))
  unfold side
  by_cases hp : 0 < t
  · simp only [ite_eq_left hp]
    exact integral_vanish (hF e t hp ht) (fun _ => a ∘ e.succAbove)
      (fun r => shrink a b r ∘ e.succAbove) (h.shrink.mono fun _ hv j => hv _) j
      (fun _ => ite_eq_left hi')
  · simp [hp]

theorem tendsto_defect (hF : FaceIntegrable L F) (hg : IntegrableOn g (cube _ L))
    (h : Valid L a b) (hs : (zeros a).Nonempty) {z : ℂ}
    (hz : Tendsto (inner F a b) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun r => defect F g a (shrink a b r)) (𝓝[>] 0) (𝓝 z) := by
  let outer := fun r => ∑ e ∈ (zeros a)ᶜ, (side F e (b e) a (shrink a b r) -
    side F e (a e) a (shrink a b r))
  have ho : Tendsto outer (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_finsetSum (zeros a)ᶜ fun e he => by
      have hn : a e ≠ 0 := fun he' => Finset.mem_compl.mp he ((mem_zeros _).mpr he')
      exact (side_vanish hF h hs e hn _ (h e).2.2).sub
        (side_vanish hF h hs e hn _ ((h e).2.1.le.trans (h e).2.2))
    simpa only [sub_self, Finset.sum_const_zero] using ht
  obtain ⟨i, hi⟩ := hs
  have hv := integral_vanish hg (fun _ => a) (shrink a b) h.shrink i
    (fun _ => ite_eq_left ((mem_zeros _).mp hi))
  have ht := (hz.add ho).sub hv
  rw [add_zero, sub_zero] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  dsimp only [defect, inner, outer]
  rw [← Finset.sum_add_sum_compl (zeros a)]
  congr 2
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [side, shrink, (mem_zeros e).mp he, ↓reduceIte, show 0 < r from hr,
      lt_self_iff_false, sub_zero]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [show shrink a b r e = b e from ite_eq_right
      (fun h => Finset.mem_compl.mp he ((mem_zeros _).mpr h))]

theorem integral_region_eq {ι : Type*} [Fintype ι] (a b : ι → ℝ) (f : (ι → ℝ) → ℂ) :
    ∫ t in region a b, f t = ∫ t in Set.Icc a b, f t := by
  rw [volume_pi]
  exact setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc

noncomputable def face (ω : Form (Fin (m + 1) → ℝ) (Fin (m + 1)))
    (e : Fin (m + 1)) (c : ℝ) (u : Fin m → ℝ) :=
  Grassmann.coeff Finset.univ (Grassmann.θ e * ω (e.insertNth c u))

theorem defect_interior (ω : Form (Fin (m + 1) → ℝ) (Fin (m + 1)))
    (hω : ∀ t ∈ Set.Icc a b, Form.DiffAt ω t)
    (hdiv : ∀ t ∈ Set.Icc a b, Grassmann.coeff Finset.univ
      (Form.d (coordFrame (Fin (m + 1))) ω t) = g t)
    (hg : ContinuousOn g (Set.Icc a b)) (h : Valid L a b) (he : zeros a = ∅) :
    defect (face ω) g a b = 0 := by
  have hp (i : Fin (m + 1)) : 0 < a i := (h i).1.lt_of_ne fun hi => by
    have := (mem_zeros i).mpr hi.symm
    simp [he] at this
  have hi : IntegrableOn (fun t => Grassmann.coeff Finset.univ
      (Form.d (coordFrame (Fin (m + 1))) ω t)) (Set.Icc a b) :=
    hg.integrableOn_Icc.congr_fun (fun t ht => (hdiv t ht).symm) measurableSet_Icc
  have hs := Form.integral_box_d ω a b (fun i => (h i).2.1.le) hω hi
  rw [setIntegral_congr_fun measurableSet_Icc hdiv] at hs
  simp only [defect, side, hp, fun i => (hp i).trans (h i).2.1, ↓reduceIte,
    integral_region_eq, face, hs, sub_self]

end HTProof.BoxTrace
