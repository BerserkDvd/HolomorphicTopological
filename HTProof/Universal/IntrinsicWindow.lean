module

public import HTProof.Universal.IntrinsicResidue

/-!
# Two cutoffs, for a subgraph and for the other edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The dimension and the
codimension of the defect are positive.

Let `S` be a set of edges. The Schwinger times of the edges outside `S` stay in `(c, L]` with
`c > 0`, and the times of the edges in `S` go to zero with a scale `a`. The integral over the faces
of the edges in `S` is `separated S L c a`.

* `separated_trace`: for every proper set `S` this integral has a limit for `a → 0`, called
  `traceAt S L c`. It is zero if `S` is not one of the sets in `blocks`.
* `trace_limit`: for `S` in `blocks` the limits `traceAt S L c` converge for `c → 0` to the
  contribution `residue` of `S`, in which the other times are only required to be larger than the
  scale `a`.

So the times of the subgraph can be sent to zero before the cutoff of the other times is removed.
This is used in `IntrinsicCuts.lean` to sum over subgraphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}
  {S : Finset (Fin (d.m+1))} {x y : Times (d.m+1)}

/-- The integral over the faces of the edges in `S` at the scale `a`, and over the times in `(c, L]`
of the edges outside `S`. -/
def separated (S : Finset (Fin (d.m+1))) (L c a : ℝ) :=
  ∫ τ in window S c L, d.fixed S τ a

/-- The limit of `separated` for `a → 0`, with the times of the edges outside `S` in `(c, L]`. -/
def traceAt (S : Finset (Fin (d.m+1))) (L c : ℝ) :=
  limUnder (𝓝[>] (0 : ℝ)) (d.separated S L c)

/-- The densities `cut` are zero if one of the times of the edges outside `S` is at most the scale
`a`. For small `a` their integral over the times in `(c, L]` is `separated`. -/
theorem cut_eq (hc : 0 < c) :
    (fun a => ∫ τ in window S c L, cut d.faces L S a τ) =ᶠ[𝓝[>] 0] d.separated S L c := by
  filter_upwards [Ioc_mem_nhdsGT hc] with a ha
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  have hh : τ ∈ window S a L := fun i hi => ⟨ha.2.trans_lt (hτ i hi).1,(hτ i hi).2⟩
  rw [cut,Set.indicator_of_mem hh,d.fixed_eq τ (fun i => hc.trans (hτ i (Set.mem_univ _)).1) ha.1]

variable (hp₀ : 0 < h+t) (hd : 0 < r+s)
include hp₀ hd

omit hp₀ in
/-- The rescaled densities on the faces are absolutely integrable. -/
theorem ray_integrable (hL : 0 < L) (hv : Valid L x y) (e : Fin (d.m+1))
    {a : ℝ} (ha : 0 < a) (haL : a ≤ L) :
    IntegrableOn (ray d.faces x e a) (ratios x y e) := by
  obtain ⟨B,hi,hb⟩ := BoxTrace.ray_bound d.faces (d.marked_bound hd hL) hL hv e
  have hm : MeasurableSet (ratios x y e) := measurableSet_region _ _
  refine hi.mono' (ContinuousOn.aestronglyMeasurable ?_ hm)
    ((ae_restrict_iff' hm).mpr (.of_forall (hb a ha haL)))
  exact ((d.faces_continuous e a ha haL).comp (continuous_rescale (x ∘ e.succAbove) a).continuousOn
    (fun _ hu => rescale_mem hv ha haL hu)).const_smul (∏ i, BoxTrace.factor (x ∘ e.succAbove) a i)

omit hp₀ in
/-- For small scales the integral over the faces can be computed by integrating first over the
ratios of the times of the edges in `S`. -/
theorem sliced_eq (hL : 0 < L) (hv : Valid L x y) (hx : zeros x = S) :
    (fun a => ∫ τ in exterior S x y, slicedInner d.faces S a τ) =ᶠ[𝓝[>] 0]
      inner d.faces x y := by
  filter_upwards [Ioc_mem_nhdsGT hL] with a ha
  have hh (e : ↥S) := slicedFace_integral e d.faces hx (d.ray_integrable hd hL hv e.val ha.1 ha.2)
  unfold slicedInner
  rw [integral_finsetSum _ (fun e _ => (hh e).1),inner_eq _ _ _ ha.1,
    hx,← Finset.sum_attach S,Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun e _ => (hh e).2

/-- **The limit for a fixed cutoff `c` of the other times.** It exists for every proper set `S` of
edges, and it is zero if `S` is not in `blocks`. -/
theorem separated_trace (hc : 0 < c) (hl : c < L) (hs : S ≠ Finset.univ) :
    Tendsto (d.separated S L c) (𝓝[>] 0) (𝓝 (d.traceAt S L c)) ∧
      (S ∉ d.blocks → d.traceAt S L c = 0) := by
  have hL := hc.trans hl
  let x := fun i => if i ∈ S then (0 : ℝ) else c
  let y := fun _ : Fin (d.m+1) => L
  have hx : zeros x = S := by
    ext i
    by_cases h : i ∈ S <;> simp [mem_zeros,x,h,hc.ne']
  have hv : Valid L x y := by
    intro i
    by_cases h : i ∈ S
    · simpa only [x,y,ite_eq_left h] using And.intro (le_refl (0 : ℝ)) (And.intro hL le_rfl)
    · simpa only [x,y,ite_eq_right h] using And.intro hc.le (And.intro hl le_rfl)
  have he : exterior S x y = window S c L := by
    rw [exterior,show (fun i : ↥(Sᶜ) => x i) = fun _ => c from
      funext fun i => ite_eq_right (Finset.mem_compl.mp i.prop)]
    rfl
  have ht := d.sliced_eq hd hL hv hx
  rw [he] at ht
  have eq : d.separated S L c =ᶠ[𝓝[>] 0] inner d.faces x y := by
    refine EventuallyEq.trans ?_ ht
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
    exact (d.fixed_eq τ (fun i => hc.trans (hτ i (Set.mem_univ _)).1) ha).symm
  unfold traceAt
  by_cases h : S ∈ d.blocks
  · have hh := (d.first_trace hp₀ hd hL hv (hx.symm ▸ h)).congr' eq.symm
    rw [hh.limUnder_eq]
    exact ⟨hh,fun hn => (hn h).elim⟩
  have hh := (d.inner_zero hp₀ hd hL hv (hx ▸ hs)
    (fun hm => h (d.mem_blocks.mpr ⟨hs,hx ▸ hm⟩))).congr' eq.symm
  rw [hh.limUnder_eq]
  exact ⟨hh,fun _ => rfl⟩

/-- **The cutoff of the other times can be removed afterwards.** For `S` in `blocks` the limits
`traceAt` converge for `c → 0` to the contribution `residue` of `S`. -/
theorem trace_limit (hL : 0 < L) (hs : S ∈ d.blocks) :
    Tendsto (d.traceAt S L) (𝓝[>] 0) (𝓝 (d.residue S L)) := by
  have hw := d.weak_cut hp₀ hd hL hs
  refine hw.trim hL ?_ fun c hc hl =>
    ((d.separated_trace hp₀ hd hc hl (d.mem_blocks.mp hs).1).1).congr' (d.cut_eq hc).symm
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  have hz : S ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  have hh := hw.mass_limit hv
  simp only [mass,ite_eq_left hz] at hh
  exact hh

end HTProof.Graph.Defect.Intrinsic.Diagram
end
