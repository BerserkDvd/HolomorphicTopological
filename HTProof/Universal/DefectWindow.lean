module

public import HTProof.Universal.DefectResidue

/-!
# The flux near a face with a fixed lower bound for the other times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a proper subset of
the edges of a connected graph with a vertex on the defect, and let the defect be smaller than the
bulk. Consider the integral of the flux over the times at which the edges in `S` have times at most
`a`, one of them equal to `a`, while the times of the other edges are in `(c,L]` with a fixed
`c > 0` (`separated`).

* `separated_trace`: for `a → 0` this converges, for every proper subset `S`. The limit `traceAt` is
  zero if `S` is not in `blocks`.
* `trace_limit`: for `S` in `blocks` the limit `traceAt` tends to the residue of `S` for `c → 0`.

So the residue can be computed by two successive limits, first `a → 0` and then `c → 0`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}
  {S : Finset (Fin (d.m+1))} {x y : Times (d.m+1)}

/-- The integral of the flux over the times at which the edges in `S` have times at most `a`, one of
them equal to `a`, and the other edges have times in `(c,L]`. -/
def separated (S : Finset (Fin (d.m+1))) (L c a : ℝ) :=
  ∫ τ in window S c L, d.fixed S τ a

/-- The limit of `separated` for `a → 0`. -/
def traceAt (S : Finset (Fin (d.m+1))) (L c : ℝ) :=
  limUnder (𝓝[>] (0 : ℝ)) (d.separated S L c)

/-- For small `a > 0`, `separated` is the integral of the flux `cut` near the face of `S` over the
times in `(c,L]` of the other edges. -/
theorem cut_eq (hc : 0 < c) :
    (fun a => ∫ τ in window S c L, cut d.faces L S a τ) =ᶠ[𝓝[>] 0] d.separated S L c := by
  filter_upwards [Ioc_mem_nhdsGT hc] with a ha
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  have hh : τ ∈ window S a L := fun i hi => ⟨ha.2.trans_lt (hτ i hi).1,(hτ i hi).2⟩
  rw [cut,Set.indicator_of_mem hh,d.fixed_eq τ (fun i => hc.trans (hτ i (Set.mem_univ _)).1) ha.1]

variable (hd : 0 < r+s)
include hd

/-- The flux on a face `t_e = a` is integrable over the ratios of the times in `S` and over the
times of the other edges. -/
theorem ray_integrable (hL : 0 < L) (hv : Valid L x y) (e : Fin (d.m+1))
    {a : ℝ} (ha : 0 < a) (haL : a ≤ L) :
    IntegrableOn (ray d.faces x e a) (ratios x y e) := by
  obtain ⟨B,hi,hb⟩ := BoxTrace.ray_bound d.faces (d.marked_bound hd hL) hL hv e
  have hm : MeasurableSet (ratios x y e) := measurableSet_region _ _
  refine hi.mono' (ContinuousOn.aestronglyMeasurable ?_ hm)
    ((ae_restrict_iff' hm).mpr (.of_forall (hb a ha haL)))
  exact ((d.faces_continuous e a ha haL).comp (continuous_rescale (x ∘ e.succAbove) a).continuousOn
    (fun _ hu => rescale_mem hv ha haL hu)).const_smul (∏ i, BoxTrace.factor (x ∘ e.succAbove) a i)

/-- Let `S` be the set of the edges for whose times the box begins at zero. For small `a > 0`, the
integral of the flux near the face of `S`, first over the ratios of the times in `S` and then over
the times of the other edges in the box, is the integral of the flux over the faces `t_e = a` with
`e ∈ S`. -/
theorem sliced_eq (hL : 0 < L) (hv : Valid L x y) (hx : zeros x = S) :
    (fun a => ∫ τ in exterior S x y, slicedInner d.faces S a τ) =ᶠ[𝓝[>] 0]
      inner d.faces x y := by
  filter_upwards [Ioc_mem_nhdsGT hL] with a ha
  have hh (e : ↥S) := slicedFace_integral e d.faces hx (d.ray_integrable hd hL hv e.val ha.1 ha.2)
  unfold slicedInner
  rw [integral_finsetSum _ (fun e _ => (hh e).1),inner_eq _ _ _ ha.1,
    hx,← Finset.sum_attach S,Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun e _ => (hh e).2

/-- **The limit `a → 0`** exists for every proper subset `S` of the edges, and it is zero if `S` is
not in `blocks`. -/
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
  · have hh := (d.first_trace hd hL hv (hx.symm ▸ h)).congr' eq.symm
    rw [hh.limUnder_eq]
    exact ⟨hh,fun hn => (hn h).elim⟩
  have hh := (d.inner_zero hd hL hv (hx ▸ hs)
    (fun hm => h (d.mem_blocks.mpr ⟨hs,hx ▸ hm⟩))).congr' eq.symm
  rw [hh.limUnder_eq]
  exact ⟨hh,fun _ => rfl⟩

/-- **The limit `c → 0`**: for `S` in `blocks` the limits `traceAt` tend to the residue of `S`. -/
theorem trace_limit (hL : 0 < L) (hs : S ∈ d.blocks) :
    Tendsto (d.traceAt S L) (𝓝[>] 0) (𝓝 (d.residue S L)) := by
  have hw := d.weak_cut hd hL hs
  refine hw.trim hL ?_ fun c hc hl =>
    ((d.separated_trace hd hc hl (d.mem_blocks.mp hs).1).1).congr' (d.cut_eq hc).symm
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  have hz : S ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  have hh := hw.mass_limit hv
  simp only [mass,ite_eq_left hz] at hh
  exact hh

end HTProof.Graph.Defect.Diagram
end
