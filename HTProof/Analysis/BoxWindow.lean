module

public import HTProof.Analysis.BoxWeak
public import HTProof.Analysis.BoxSliceLimit

/-!
# The flux through the faces at a small height, for outer variables above this height

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a set of coordinates
which tend to zero together. `slicedInner F S r` is the flux through the faces where one of them is
`r`, integrated over the ratios of the others, as a function of the outer variables. The function
`cut F L S r` is equal to it if all outer variables are in `(r, L]`, and zero otherwise. The box
`(r, L]^(Sᶜ)` is called `window S r L`.

The hypothesis `UniformSlices F L S` is an integrable bound for the integrand of the flux, for all
outer variables above `r` and uniformly in `r`. From it the file proves:

* the functions `cut F L S r` have a common integrable bound (`UniformSlices.dom`),
* for small `r` their integral over the outer variables of a box with the zeros `S` is the flux
  `inner F x y r` through the faces of this box at the height `r` (`UniformSlices.integral`),
* if the flux converges for `r → 0` on every box with the zeros `S`, the functions `cut F L S r`
  satisfy `Weak` (`UniformSlices.weak`). So their integrals converge also over boxes of outer
  variables which touch zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.BoxTrace
open MeasureTheory Filter Topology
open scoped Classical
variable {m : ℕ} {S : Finset (Fin (m+1))} {L : ℝ} {x y : Fin (m+1) → ℝ}
  {F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ}

/-- For every `e ∈ S` the integrand `ray F x e r` of the flux, in terms of the ratios of the inner
variables to `r`, is integrable and bounded by one integrable function, for all boxes with the
zeros `S` and all `r` in `(0, L]` which are not above the lower endpoints of the outer variables. -/
def UniformSlices (F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ) (L : ℝ)
    (S : Finset (Fin (m+1))) : Prop :=
  ∀ e : ↥S, ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (cube _ (max L 1)) ∧
    ∀ x y, Valid L x y → zeros x = S → ∀ r : ℝ, 0 < r → r ≤ L →
      (∀ i ∉ S, r ≤ x i) → IntegrableOn (ray F x e.val r) (ratios x y e.val) ∧
      ∀ u ∈ ratios x y e.val, ‖ray F x e.val r u‖ ≤ B u

/-- The box `(r, L]^(Sᶜ)` of the outer variables. -/
def window (S : Finset (Fin (m+1))) (r L : ℝ) :=
  region (fun _ : ↥(Sᶜ) => r) (fun _ => L)

/-- The flux through the faces at the height `r`, as a function of the outer variables, continued by
zero outside the box `(r, L]^(Sᶜ)`. -/
def cut (F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ) (L : ℝ)
    (S : Finset (Fin (m+1))) (r : ℝ) : Density S :=
  (window S r L).indicator (slicedInner F S r)

/-- The functions `cut F L S r` have a common integrable bound on the cube of the outer
variables. -/
theorem UniformSlices.dom (hd : UniformSlices F L S) (hL : 0 < L) :
    ∃ B, Dom L (cut F L S) B := by
  choose B hi hb using hd
  let b := fun (e : ↥S) (t : ↥(Sᶜ) → ℝ) =>
    ∫ u in cube (↥(S.erase e.val)) 1, B e (joinTimes e (t,u))
  have hbi (e : ↥S) : IntegrableOn (b e) (cube _ L) :=
    (join_cube_integrable e (hi e)).integral_prod_left
  refine ⟨fun t => ∑ e, ‖b e t‖,integrable_finsetSum _ (fun e _ => (hbi e).norm),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hL] with r hr
  let x := fun i => if i ∈ S then (0 : ℝ) else r
  let y := fun _ : Fin (m+1) => L
  have hx : zeros x = S := by
    ext i
    by_cases h : i ∈ S <;> simp [mem_zeros,x,h,hr.1.ne']
  have hv : Valid L x y := by
    intro i
    by_cases h : i ∈ S
    · simpa only [x,y,ite_eq_left h] using And.intro (le_refl (0 : ℝ)) (And.intro hL le_rfl)
    · simpa only [x,y,ite_eq_right h] using And.intro hr.1.le (And.intro hr.2 le_rfl)
  have he : window S r L = exterior S x y := by
    have h : (fun i : ↥(Sᶜ) => x i) = fun _ => r :=
      funext fun i => ite_eq_right (Finset.mem_compl.mp i.prop)
    rw [exterior,h]
    rfl
  have ratios_sub (e : Fin (m+1)) : ratios x y e ⊆ cube (Fin m) (max L 1) := by
    intro u hu j hj
    refine ⟨(hv _).1.trans_lt (hu j hj).1,(hu j hj).2.trans ?_⟩
    unfold shrink
    split
    · exact le_max_right _ _
    · exact (hv (e.succAbove j)).2.2.trans (le_max_left _ _)
  have hh (e : ↥S) := hb e x y hv hx r hr.1 hr.2.le (fun i h => by simp [x,h])
  have hm : MeasurableSet (window S r L) := measurableSet_region _ _
  constructor
  · apply Integrable.integrableOn
    apply (integrable_indicator_iff hm).mpr
    rw [he]
    exact integrable_finsetSum _ fun e _ => (slicedFace_integral e F hx (hh e).1).1
  · have hb' : ∀ᵐ t ∂volume.restrict (window S r L), ∀ e : ↥S,
        ‖slicedFace e F r t‖ ≤ b e t := by
      rw [he]
      exact ae_all_iff.mpr fun e => slicedFace_bound e F hx
        ((hi e).mono_set (ratios_sub e.val)) (hh e).2
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hm).mp hb')] with t ht
    by_cases h : t ∈ window S r L
    · rw [cut,Set.indicator_of_mem h]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (ht h e).trans
        (le_abs_self _))
    · rw [cut,Set.indicator_of_notMem h,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- For small `r` the integral of `cut F L S r` over the outer variables of a box with the zeros `S`
is the flux through its faces at the height `r`. -/
theorem UniformSlices.integral (hd : UniformSlices F L S) (hL : 0 < L)
    (hv : Valid L x y) (hx : zeros x = S) :
    (fun r => ∫ t in exterior S x y, cut F L S r t) =ᶠ[𝓝[>] 0] inner F x y := by
  have hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, i ∉ S → r ≤ x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hp := (hv i).1.lt_of_ne (Ne.symm (fun h => hi (hx ▸ (mem_zeros i).mpr h)))
    filter_upwards [Ioc_mem_nhdsGT hp] with r hr using fun _ => hr.2
  filter_upwards [hf,Ioc_mem_nhdsGT hL] with r hlow hr
  have hh (e : ↥S) := slicedFace_integral e F hx
    ((hd e).choose_spec.2 x y hv hx r hr.1 hr.2 hlow).1
  have he : exterior S x y ⊆ window S r L := fun t ht i hi =>
    ⟨(hlow _ (Finset.mem_compl.mp i.prop)).trans_lt (ht i hi).1,(ht i hi).2.trans (hv _).2.2⟩
  unfold window at he
  rw [cut,window,integral_indicator (measurableSet_region _ _),
    Measure.restrict_restrict (measurableSet_region _ _),Set.inter_eq_right.mpr he]
  unfold slicedInner
  rw [integral_finsetSum _ (fun e _ => (hh e).1),inner_eq F x y hr.1,
    hx,← Finset.sum_attach S,Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun e _ => (hh e).2

/-- **Convergence on all boxes of outer variables.** If the flux through the faces at the height `r`
converges for `r → 0` on every box with the zeros `S`, the functions `cut F L S r` satisfy
`Weak`. -/
theorem UniformSlices.weak (hd : UniformSlices F L S) (hL : 0 < L)
    (ht : ∀ x y, Valid L x y → zeros x = S → ∃ z, Tendsto (inner F x y) (𝓝[>] 0) (𝓝 z)) :
    Weak L (cut F L S) := by
  refine ⟨hd.dom hL,fun a b h ha => ?_⟩
  let x := fun i => if hi : i ∈ Sᶜ then a ⟨i,hi⟩ else 0
  let y := fun i => if hi : i ∈ Sᶜ then b ⟨i,hi⟩ else L
  have hx : zeros x = S := by
    ext i
    by_cases hi : i ∈ Sᶜ
    · simp [mem_zeros,x,(ha ⟨i,hi⟩).ne',Finset.mem_compl.mp hi]
    · simp [mem_zeros,x,Finset.notMem_compl.mp hi]
  have hv : Valid L x y := by
    intro i
    by_cases hi : i ∈ Sᶜ
    · simpa only [x,y,dite_eq_left hi] using h ⟨i,hi⟩
    · simp only [x,y,dite_eq_right hi,le_refl,hL,and_self]
  have he : exterior S x y = region a b := by
    rw [exterior,show (fun i : ↥(Sᶜ) => x i) = a from funext fun i => dite_eq_left i.prop,
      show (fun i : ↥(Sᶜ) => y i) = b from funext fun i => dite_eq_left i.prop]
  obtain ⟨z,hz⟩ := ht _ _ hv hx
  have H := hd.integral hL hv hx
  rw [he] at H
  exact ⟨z,hz.congr' H.symm⟩

end HTProof.BoxTrace
end
