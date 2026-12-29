module

public import HTProof.Analysis.BerezinProducts
public import HTProof.Universal.EdgePullbackRules
public import HTProof.Universal.ExternalJets
public import HTProof.Universal.IntrinsicWickIntegral
public import HTProof.Universal.NormalPropagator
public import HTProof.Universal.SlabPropagator
public import HTProof.Universal.WickIntegral

/-!
# The graph with one edge between the bulk and a defect

Layer U, for statement D21 of `SPEC.md`. No field appears here. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of
dimension `d`, and the defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`.

**The propagator between two scales.** Let `P_[ε,L]` be the propagator with the times between `ε`
and `L`. The integral of the propagator of the bulk over the defect is the propagator of the normal
directions between the same scales, with the sign `(-1)^(p + r t)` (`integral_slabPropagator`). For
`ε → 0` and `L → ∞` the propagator of the normal directions tends to the form `normalForm`
(`tendsto_slabPropagator`), which is computed in `NormalPropagator.lean`. As a form on the bulk it
is `normalBackground`.

**The graph.** Take one vertex in the bulk, one on the defect, and one edge between them, with a
test form which does not depend on the position on the defect. Its Feynman integral is, up to the
sign `vertexSign`, the integral of `P_[ε,L](x_N)` times the test form over the bulk, where `x_N` are
the coordinates normal to the defect (`integral_edge`). The sign is `(-1)^(p d + r t)` if the vertex
in the bulk is the first one, and `(-1)^(d + r t)` if it is the second one. For the proof the
differentials of the position on the defect are moved to the front (`coeff_edge`), and the form of
the edge is that of the difference of its two ends (`pullForm_edge`).

The sign `sourceSign` is the one with which a source on the defect makes a background in the bulk
(`Fields/SourcedAction.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann MeasureTheory
open scoped Real

/-! ### The propagator between two scales, integrated over the defect -/

section Slab

variable {h t r s : ℕ} {ε : ℝ} (hε : 0 < ε) (L : ℝ)

include hε

/-- **The propagator between two scales, integrated over the defect**, is the propagator of the
normal directions between these scales, up to a sign. This is `integral_source` for finite scales
and for any linear function `F` of the forms. -/
theorem integral_slabPropagator (F : Grassmann (Dir (h+r) (t+s)) →ₗ[ℂ] ℂ) (n : Space r s) :
    ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ∫ y : Space h t,
      F (berezin (tangentList h t r s) (slabPropagator ε L (joinPoint y n))) =
        (-1 : ℂ) ^ (h + t + r * t) * F (ext (normalDir h t r s) (slabPropagator ε L n)) := by
  have h1 : Set.Icc ε L ⊆ Set.Ioi 0 := fun τ hτ => hε.trans_le hτ.1
  have h2 : Integrable (fun p : Space h t × ℝ =>
      F (berezin (tangentList h t r s) (propagatorP (joinPoint p.1 n, p.2))))
        (volume.prod (volume.restrict (Set.Icc ε L))) :=
    integrable_linear F fun I => (integrable_source (h := h) (t := t) n I).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono h1 le_rfl))
  have h4 (y : Space h t) := linear_slabPropagator hε L (F ∘ₗ berezin (tangentList h t r s))
    (joinPoint y n)
  simp only [LinearMap.comp_apply] at h4
  simp only [h4]
  rw [integral_integral_swap h2, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Icc fun τ hτ => integral_defect F n (h1 hτ),
    integral_const_mul]
  exact congrArg _ (linear_slabPropagator hε L
    (F ∘ₗ (ext (normalDir h t r s)).toLinearMap) n).symm

end Slab

open Filter Topology in
/-- **All scales.** For `ε → 0` and `L → ∞` the propagator of the normal directions between the
scales `ε` and `L` tends to the form `normalForm`. -/
theorem tendsto_slabPropagator {r s : ℕ} (F : Grassmann (Dir r s) →ₗ[ℂ] ℂ) (n : Space r s) :
    Tendsto (fun p : ℝ × ℝ => F (slabPropagator p.1 p.2 n)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (F (normalForm n))) := by
  have h1 := ((aecover_Ioi_of_Ici (μ := volume) (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
    (tendsto_fst.mono_right nhdsWithin_le_nhds)).inter
      (aecover_Iic tendsto_snd)).integral_tendsto_of_countably_generated (integral_times n F).1
  rw [(integral_times n F).2] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  have h2 : Set.Icc p.1 p.2 ⊆ Set.Ioi 0 := fun τ hτ => hp.trans_le hτ.1
  rw [linear_slabPropagator hp, Set.Ici_inter_Iic, Measure.restrict_restrict_of_subset h2]

/-! ### The background -/

section Background

variable {H T h t r s : ℕ}

/-- A form on spacetime as a form in the differentials of the position of one vertex. The
differential of the time is mapped to zero. -/
def onVertex : Grassmann (Dir H T) →ₐ[ℂ] Grassmann (PosDir 1 H T) :=
  ExteriorAlgebra.map (LinearMap.pi fun j => LinearMap.proj (Sum.inlₗ (ofLex j).2))

/-- The coordinates of a point of the bulk normal to the defect. -/
def normalCoord (x : Space (h+r) (t+s)) : Space r s := (x.1 ∘ Fin.natAdd h, x.2 ∘ Fin.natAdd t)

/-- The coordinates of a point of the bulk along the defect. -/
def tangentCoord (x : Space (h+r) (t+s)) : Space h t := (x.1 ∘ Fin.castAdd r, x.2 ∘ Fin.castAdd s)

/-- **The propagator of the normal directions** between the scales `ε` and `L`, as a form on the
bulk, in the position of one vertex. It depends only on the coordinates normal to the defect. -/
def normalBackground (h t : ℕ) {r s : ℕ} (ε L : ℝ) : TestForm 1 (h+r) (t+s) := fun x =>
  onVertex (ext (normalDir h t r s) (slabPropagator ε L (normalCoord (x 0))))

/-- **The sign of the background which is made by a source**, `(-1)^(p (r+s-1) + r t)`. Here
`p = h+t` is the dimension of the defect, and `r+s-1` is the degree of the propagator of the normal
directions. -/
def sourceSign (h t r s : ℕ) : ℂ := (-1) ^ ((h+t) * (r+s-1) + r*t)

/-- An interface: one real normal direction. -/
theorem sourceSign_wall (h t : ℕ) : sourceSign h t 0 1 = 1 := by simp [sourceSign]

/-- One complex normal direction. -/
theorem sourceSign_pole (h t : ℕ) : sourceSign h t 1 0 = (-1) ^ t := by simp [sourceSign]

/-- One complex and one real normal direction. -/
theorem sourceSign_monopole (h t : ℕ) : sourceSign h t 1 1 = (-1) ^ h := by
  refine neg_one_pow_congr ?_
  simp only [Nat.add_sub_cancel, Nat.even_add, Nat.even_mul]
  tauto

open Filter Topology in
/-- **All scales.** For `ε → 0` and `L → ∞` the propagator of the normal directions tends to the
form `normalForm` of the normal coordinates. -/
theorem tendsto_normalBackground (F : Grassmann (PosDir 1 (h+r) (t+s)) →ₗ[ℂ] ℂ)
    (x : Fin 1 → Space (h+r) (t+s)) :
    Tendsto (fun p : ℝ × ℝ => F (normalBackground h t p.1 p.2 x)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (F (onVertex (ext (normalDir h t r s) (normalForm (normalCoord (x 0))))))) :=
  tendsto_slabPropagator (F ∘ₗ (onVertex.comp (ext (normalDir h t r s))).toLinearMap) _

open Filter Topology in
/-- **An interface.** Let `u` be the coordinate normal to the interface. For `ε → 0` and `L → ∞`
the propagator of the normal direction, with the sign of `sourceSign`, tends to the function
`-½ sign u`. -/
theorem tendsto_normalBackground_wall (F : Grassmann (PosDir 1 (h+0) (t+1)) →ₗ[ℂ] ℂ)
    (x : Fin 1 → Space (h+0) (t+1)) :
    Tendsto (fun p : ℝ × ℝ => F (sourceSign h t 0 1 • normalBackground h t p.1 p.2 x))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (((-((SignType.sign ((x 0).2 (Fin.natAdd t 0)) : ℤ) : ℝ) / 2 : ℝ) : ℂ) * F 1)) := by
  have h1 : normalCoord (x 0) = (fun _ => 0, fun _ => (x 0).2 (Fin.natAdd t 0)) :=
    Prod.ext (funext fun a => a.elim0) (funext fun b => congrArg _ (Subsingleton.elim b 0))
  have h2 := tendsto_normalBackground F x
  rw [h1, normalForm_wall, map_smul, map_smul, map_smul, map_one, map_one] at h2
  simpa only [sourceSign_wall, one_smul, smul_eq_mul] using h2

end Background

end HTProof

/-! ### The graph with one edge between the bulk and the defect -/

namespace HTProof.Graph.Defect.Intrinsic.Source

open Grassmann GraphDir MeasureTheory
open scoped Classical Real

variable {h t r s : ℕ} {D : Finset (Fin 2)} {v v' : Fin 2}

/-- The directions along the defect, in their order. -/
def alongList (h t : ℕ) : List (Fin h ⊕ₗ Fin t) :=
  (List.ofFn fun a : Fin h => Sum.inlₗ a) ++ List.ofFn fun b : Fin t => Sum.inrₗ b

theorem alongList_pairwise (h t : ℕ) : (alongList h t).Pairwise (· < ·) := by
  rw [alongList, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
  refine ⟨fun i j h => Sum.Lex.inl h, fun i j h => Sum.Lex.inr h, fun a ha b hb => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact Sum.Lex.sep _ _

theorem mem_alongList (u : Fin h ⊕ₗ Fin t) : u ∈ alongList h t := by
  revert u
  refine Lex.rec ?_
  rintro (a | b)
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨b, rfl⟩)

/-- A direction along the defect as a direction of the bulk. -/
def alongDir (h t r s : ℕ) (u : Fin h ⊕ₗ Fin t) : HTProof.Dir (h+r) (t+s) :=
  Sum.inlₗ (toLex (tangent h t r s (ofLex u)))

theorem map_alongList : (alongList h t).map (alongDir h t r s) = tangentList h t r s := by
  rw [alongList, List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

/-- The differentials of the position of the bulk vertex `v`. -/
def bulkDir (hv : v ∉ D) (i : PosDir 1 (h+r) (t+s)) : Dir D 1 h t r s :=
  ⟨pos v (ofLex i).2, fun _ hw _ he => hv ((pos_inj.mp he).1 ▸ hw)⟩

theorem bulkDir_strictMono (hv : v ∉ D) :
    StrictMono (bulkDir (h := h) (t := t) (r := r) (s := s) hv) := fun i j hij =>
  Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,
    (Prod.Lex.lt_iff.mp hij).elim (fun h1 => absurd h1 (by omega)) And.right⟩))

/-- The differentials of the position of the vertex `v'` on the defect. -/
def defectDir (D : Finset (Fin 2)) (v' : Fin 2) (u : Fin h ⊕ₗ Fin t) : Dir D 1 h t r s :=
  leftDir D 1 h t r s (pos v' u)

theorem defectDir_strictMono :
    StrictMono (defectDir (h := h) (t := t) (r := r) (s := s) D v') := by
  intro u w huw
  refine Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, ?_⟩))
  revert u w
  refine Lex.rec fun u => Lex.rec fun w => ?_
  rcases u with a | b <;> rcases w with a' | b' <;> intro h1
  · exact Sum.Lex.inl_lt_inl_iff.mpr (Fin.strictMono_castAdd r (Sum.Lex.inl_lt_inl_iff.mp h1))
  · exact Sum.Lex.sep _ _
  · exact absurd h1 (lt_asymm (Sum.Lex.sep _ _))
  · exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.strictMono_castAdd s (Sum.Lex.inr_lt_inr_iff.mp h1))

/-- There are no other differentials than those of the two positions and of the time. -/
theorem dir_cases (hv : v ∉ D) (hv' : v' ∈ D) (j : Dir D 1 h t r s) :
    j = clockDir D h t r s 0 ∨ (∃ u, defectDir D v' u = j) ∨ ∃ i, bulkDir hv i = j := by
  obtain ⟨j, hj⟩ := j
  rcases GraphDir.cases j with ⟨w, a, rfl⟩ | ⟨e, rfl⟩
  · by_cases hw : w = v
    · subst hw
      exact .inr (.inr ⟨toLex (0, a), rfl⟩)
    · obtain rfl : w = v' := by
        have h1 : v' ≠ v := fun h => hv (h ▸ hv')
        omega
      rcases split_dir (h := h) (t := t) (r := r) (s := s) (ofLex a) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact .inr (.inl ⟨toLex i, Subtype.ext (pos_inj.mpr ⟨rfl, hi⟩)⟩)
      · exact absurd (pos_inj.mpr ⟨rfl, hi.symm⟩) (hj w hv' i)
  · exact .inl (Subtype.ext (congrArg GraphDir.time (Subsingleton.elim e 0)))

theorem bulkDir_ne_clock (hv : v ∉ D) (i : PosDir 1 (h+r) (t+s)) :
    bulkDir hv i ≠ clockDir D h t r s 0 := fun h => pos_ne_time _ _ _ (congrArg Subtype.val h)

theorem defectDir_ne_clock (u : Fin h ⊕ₗ Fin t) :
    defectDir D v' u ≠ clockDir D h t r s 0 := fun h => pos_ne_time _ _ _ (congrArg Subtype.val h)

theorem bulkDir_ne (hv : v ∉ D) (hv' : v' ∈ D) (i : PosDir 1 (h+r) (t+s)) (u : Fin h ⊕ₗ Fin t) :
    bulkDir hv i ≠ defectDir D v' u := fun h =>
  hv ((pos_inj.mp (congrArg Subtype.val h)).1 ▸ hv')

/-- The sign of the vertex `v` in the difference of the positions of the ends of the edge from the
vertex `0` to the vertex `1`. -/
def endSign (v : Fin 2) : ℂ := if v = 0 then 1 else -1

/-- The map of the one-forms for the edge from the vertex `0` to the vertex `1`: the differential
`dx` goes to the difference `dx_0 - dx_1`, restricted to the defect. -/
def edgeLin (D : Finset (Fin 2)) (h t r s : ℕ) :
    (HTProof.Dir (h+r) (t+s) → ℂ) →ₗ[ℂ] (Dir D 1 h t r s → ℂ) :=
  LinearMap.pi fun j => match ofLex j.val with
    | .inl b => endSign (ofLex b).1 • LinearMap.proj (Sum.inlₗ (ofLex b).2)
    | .inr _ => 0

theorem edgeLin_bulk (hv : v ∉ D) (x : HTProof.Dir (h+r) (t+s) → ℂ) (i : PosDir 1 (h+r) (t+s)) :
    edgeLin D h t r s x (bulkDir hv i) = endSign v * x (Sum.inlₗ (ofLex i).2) := rfl

theorem edgeLin_defect (x : HTProof.Dir (h+r) (t+s) → ℂ) (u : Fin h ⊕ₗ Fin t) :
    edgeLin D h t r s x (defectDir D v' u) = endSign v' * x (alongDir h t r s u) := rfl

theorem edgeLin_clock (x : HTProof.Dir (h+r) (t+s) → ℂ) :
    edgeLin D h t r s x (clockDir D h t r s 0) = 0 := rfl

/-- The pull back of a form along the edge. -/
theorem pullForm_edge {B : Graph 2 1} (h0 : B.src 0 = 0) (h1 : B.tgt 0 = 1)
    (x : Grassmann (HTProof.Dir (h+r) (t+s))) :
    pullForm D 1 h t r s (B.parametrixPull 0 x) = ExteriorAlgebra.map (edgeLin D h t r s) x := by
  suffices h2 : (pullForm D 1 h t r s).comp (B.parametrixPull 0) =
      ExteriorAlgebra.map (edgeLin D h t r s) from DFunLike.congr_fun h2 x
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply,
    ExteriorAlgebra.map_apply_ι]
  revert i
  refine Lex.rec ?_
  rintro (i | i)
  · refine (congrArg _ (B.parametrixPull_endpoints 0 i)).trans ?_
    rw [h0, h1, map_sub, pullForm, AlgHom.comp_apply, AlgHom.comp_apply, posEmbed_θ, posEmbed_θ, θ,
      θ, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ← map_sub]
    refine congrArg (ExteriorAlgebra.ι ℂ) (funext fun j => ?_)
    obtain ⟨j, hj⟩ := j
    rcases GraphDir.cases j with ⟨w, a, rfl⟩ | ⟨e, rfl⟩
    · change (Pi.single (pos 0 i) 1 : J 2 1 h t r s → ℂ) (pos w a) -
        (Pi.single (pos 1 i) 1 : J 2 1 h t r s → ℂ) (pos w a) =
          endSign w * (Pi.single (Sum.inlₗ i) 1 : HTProof.Dir (h+r) (t+s) → ℂ) (Sum.inlₗ a)
      have h3 : (Sum.inlₗ a : HTProof.Dir (h+r) (t+s)) = Sum.inlₗ i ↔ a = i :=
        ⟨fun h => Sum.inl_injective (toLex.injective h), congrArg _⟩
      simp only [Pi.single_apply, pos_inj, h3, endSign]
      fin_cases w <;> by_cases h4 : a = i <;> simp [h4]
    · change (Pi.single (pos 0 i) 1 : J 2 1 h t r s → ℂ) (GraphDir.time e) -
        (Pi.single (pos 1 i) 1 : J 2 1 h t r s → ℂ) (GraphDir.time e) = 0
      rw [Pi.single_eq_of_ne (pos_ne_time _ _ _).symm, Pi.single_eq_of_ne (pos_ne_time _ _ _).symm,
        sub_zero]
  · have h2 : B.parametrixPull (H := h+r) (T := t+s) 0
        (ExteriorAlgebra.ι ℂ (Pi.single (toLex (.inr i)) 1)) = 0 := by
      rw [parametrixPull, ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply,
        Module.Basis.constr_basis]
      exact map_zero _
    rw [h2, map_zero, ← map_zero (ExteriorAlgebra.ι ℂ)]
    refine congrArg (ExteriorAlgebra.ι ℂ) (funext fun j => ?_)
    obtain ⟨j, hj⟩ := j
    rcases GraphDir.cases j with ⟨w, a, rfl⟩ | ⟨e, rfl⟩
    · have h3 : (Pi.single (toLex (.inr i)) 1 : HTProof.Dir (h+r) (t+s) → ℂ) (Sum.inlₗ a) = 0 :=
        Pi.single_eq_of_ne (fun h3 => Sum.inl_ne_inr (toLex.injective h3)) _
      exact (mul_eq_zero_of_right (endSign w) h3).symm
    · rfl

/-- The normal directions of the edge are those of the bulk vertex. -/
theorem edge_normal (hv : v ∉ D) (hv' : v' ∈ D) (z : Grassmann (HTProof.Dir r s)) :
    ExteriorAlgebra.map (edgeLin D h t r s) (ext (HTProof.normalDir h t r s) z) =
      ext (bulkDir hv) (onVertex (ext (HTProof.normalDir h t r s) (dilate (endSign v) z))) := by
  simp only [ext, onVertex, dilate, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine congrArg (fun f => ExteriorAlgebra.map f z) (LinearMap.ext fun x => funext fun j => ?_)
  simp only [LinearMap.comp_apply]
  rcases dir_cases hv hv' j with rfl | ⟨u, rfl⟩ | ⟨i, rfl⟩
  · rw [edgeLin_clock, extLin_apply_of_notMem _ _ (bulkDir_ne_clock hv)]
  · rw [edgeLin_defect, extLin_apply_of_notMem _ _ fun i => bulkDir_ne hv hv' i u,
      extLin_apply_of_notMem _ _ fun i hi => ?_, mul_zero]
    exact normalDir_notMem i (hi ▸ map_alongList ▸ List.mem_map_of_mem (mem_alongList u))
  · rw [edgeLin_bulk, extLin_apply (bulkDir_strictMono hv).injective, LinearMap.smul_apply,
      map_smul]
    rfl

/-- The pull back of a form in the position of the bulk vertex. -/
theorem pullForm_bulk (hv : v ∉ D) (z : Grassmann (PosDir 1 (h+r) (t+s))) :
    pullForm D 1 h t r s (partialPull (fun _ => v) z) = ext (bulkDir hv) z := by
  suffices h2 : (pullForm D 1 h t r s).comp (partialPull fun _ => v) = ext (bulkDir hv) from
    DFunLike.congr_fun h2 z
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
  change pullForm D 1 h t r s (partialPull (fun _ => v) (θ i)) = ext (bulkDir hv) (θ i)
  rw [partialPull_θ, ext_θ (bulkDir_strictMono hv).injective, pullForm, AlgHom.comp_apply,
    posEmbed_θ]
  exact (ExteriorAlgebra.map_apply_ι _ _).trans (projected_θ D (bulkDir hv i)).symm

/-- The sign which moves the differentials of the defect vertex to the front. -/
def orderSign (h t r s : ℕ) (v : Fin 2) : ℂ :=
  if v = 0 then (-1) ^ ((h+t) * (h+r+(t+s))) else 1

/-- The differentials of the bulk vertex as an embedding. -/
def bulkEmb (hv : v ∉ D) : PosDir 1 (h+r) (t+s) ↪ Dir D 1 h t r s :=
  ⟨bulkDir hv, (bulkDir_strictMono hv).injective⟩

/-- **The coefficient of the differentials of both positions**, for the form of the edge in front of
a form in the position of the bulk vertex. -/
theorem coeff_edge (hv : v ∉ D) (hv' : v' ∈ D) (y : Grassmann (HTProof.Dir (h+r) (t+s)))
    (z : Grassmann (PosDir 1 (h+r) (t+s))) : coeff (output D h t r s ∅)
      (ExteriorAlgebra.map (edgeLin D h t r s) y * ext (bulkDir hv) z) =
    orderSign h t r s v * endSign v' ^ (h+t) * coeff (Finset.univ.map (bulkEmb hv))
      (ExteriorAlgebra.map (edgeLin D h t r s) (berezin (tangentList h t r s) y) *
        ext (bulkDir hv) z) := by
  have h1 : v' ≠ v := fun h => hv (h ▸ hv')
  let l := (alongList h t).map (defectDir (r := r) (s := s) D v')
  have h2 : (alongList h t).length = h + t := by simp [alongList]
  have h3 (u : Fin h ⊕ₗ Fin t) (i : PosDir 1 (h+r) (t+s)) :
      bulkDir hv i < defectDir D v' u ↔ v = 0 := by
    have h4 : bulkDir hv i < defectDir D v' u ↔ v < v' :=
      Sum.Lex.inl_lt_inl_iff.trans (Prod.Lex.lt_iff.trans
        ⟨fun h => h.resolve_right fun h => h1 h.1.symm, .inl⟩)
    rw [h4]
    omega
  have h4 := coeff_berezin (l := l) ((alongList_pairwise h t).map _ fun _ _ h =>
    defectDir_strictMono h) (S := output D h t r s ∅) (T := Finset.univ.map (bulkEmb hv))
      (c := if v = 0 then h+r+(t+s) else 0) (fun i hi => ?_) (fun j => ?_)
        (ExteriorAlgebra.map (edgeLin D h t r s) y * ext (bulkDir hv) z)
  · rw [h4, berezin_mul_right fun j hj => ?_, berezin_map (edgeLin D h t r s)
      (c := endSign v') (k := alongDir h t r s) fun u x => edgeLin_defect x u, map_alongList,
      List.length_map, h2, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_assoc]
    · congr 2
      unfold orderSign
      split_ifs <;> simp
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hj
      exact contract_ext (fun i => bulkDir_ne hv hv' i u) z
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hi
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
      exact bulkDir_ne hv hv' i u hi
    · split_ifs with h5
      · rw [Finset.filter_true_of_mem fun j hj => ?_, Finset.card_map, Finset.card_univ]
        · simp [← Fintype.card_congr toLex]
        · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
          exact (h3 u i).mpr h5
      · rw [Finset.filter_false_of_mem fun j hj => ?_, Finset.card_empty]
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
        exact fun h => h5 ((h3 u i).mp h)
  · rw [mem_positions]
    rcases dir_cases hv hv' j with rfl | ⟨u, rfl⟩ | ⟨i, rfl⟩
    · refine iff_of_false (fun h => h 0 rfl) (not_or.mpr ⟨fun h => ?_, fun h => ?_⟩)
      · obtain ⟨u, -, hu⟩ := List.mem_map.mp h
        exact defectDir_ne_clock u hu
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
        exact bulkDir_ne_clock hv i hi
    · exact iff_of_true (fun e => Subsingleton.elim 0 e ▸ defectDir_ne_clock u)
        (.inl (List.mem_map_of_mem (mem_alongList u)))
    · exact iff_of_true (fun e => Subsingleton.elim 0 e ▸ bulkDir_ne_clock hv i)
        (.inr (Finset.mem_map_of_mem _ (Finset.mem_univ i)))

/-- The part of the form of the edge which is left after the integration over the defect. -/
theorem coeff_normal (hv : v ∉ D) (hv' : v' ∈ D) (y : Grassmann (HTProof.Dir r s))
    (z : Grassmann (PosDir 1 (h+r) (t+s))) : coeff (Finset.univ.map (bulkEmb hv))
      (ExteriorAlgebra.map (edgeLin D h t r s) (ext (HTProof.normalDir h t r s) y) *
        ext (bulkDir hv) z) =
    coeff Finset.univ (onVertex (ext (HTProof.normalDir h t r s) (dilate (endSign v) y)) * z) := by
  rw [edge_normal hv hv', ← map_mul]
  exact coeff_ext (f := bulkEmb hv) (bulkDir_strictMono hv) _ _

/-! #### The positions of the two vertices -/

theorem card_bulk (hv : v ∉ D) (hv' : v' ∈ D) : Dᶜ.card = 1 := by
  refine Finset.card_eq_one.mpr ⟨v, Finset.ext fun u => ?_⟩
  rw [Finset.mem_compl, Finset.mem_singleton]
  refine ⟨fun hu => ?_, fun hu => hu ▸ hv⟩
  have h1 : u ≠ v' := fun h => hu (h ▸ hv')
  have h2 : v ≠ v' := fun h => hv (h ▸ hv')
  omega

/-- The position of the vertex `v'` on the defect, and the position of the bulk vertex. -/
def positions (h1 : Dᶜ.card = 1) (v' : Fin 2) (h t r s : ℕ) :
    JointSpace 2 Dᶜ.card h t r s ≃ᵐ Space h t × (Fin 1 → Space (h+r) (t+s)) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Space h t) v').prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Space r s) (finCongr h1))).trans
      (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
        (SplitPositions.zip 1 (joinSpace h t r s))))

theorem positions_preserving (h1 : Dᶜ.card = 1) :
    MeasurePreserving (positions h1 v' h t r s) volume volume := by
  have : SFinite (volume : Measure ((Fin 1 → Space h t) × (Fin 1 → Space r s))) :=
    Measure.prod.instSFinite
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Space h t) v').prod
    (volume_measurePreserving_piCongrLeft (fun _ => Space r s) (finCongr h1))).trans
      (volume_preserving_prodAssoc.trans ((MeasurePreserving.id (volume : Measure (Space h t))).prod
        (SplitPositions.zip_volume joinSpace_volume)))

theorem merge_defect (hv' : v' ∈ D) (h1 : Dᶜ.card = 1) (w : JointSpace 2 Dᶜ.card h t r s) :
    merge D h t r s w v' = joinPoint (positions h1 v' h t r s w).1 0 := by
  change (Fin.append (w.1 v').1 (anchorPos _ r s w.2 (collapse D v')).1,
    Fin.append (w.1 v').2 (anchorPos _ r s w.2 (collapse D v')).2) = _
  rw [pinned_zero D _ hv']
  rfl

theorem merge_bulk (hv : v ∉ D) (hv' : v' ∈ D) (h1 : Dᶜ.card = 1)
    (w : JointSpace 2 Dᶜ.card h t r s) :
    merge D h t r s w v = (positions h1 v' h t r s w).2 0 := by
  have h2 : v'.succAbove 0 = v := by
    have h2 : v ≠ v' := fun h => hv (h ▸ hv')
    have h3 := Fin.succAbove_ne v' 0
    omega
  obtain ⟨i, hi⟩ := (outerVertex D).surjective ⟨v, Finset.mem_compl.mpr hv⟩
  have h3 : anchorPos _ r s w.2 (collapse D v) = w.2 i := by
    rw [← show (outerVertex D i).val = v from congrArg Subtype.val hi, collapse_outer,
      anchorPos_castSucc]
  have h4 : MeasurableEquiv.piCongrLeft (fun _ => Space r s) (finCongr h1) w.2 0 = w.2 i := by
    have h5 := MeasurableEquiv.piCongrLeft_apply_apply (finCongr h1) (β := fun _ => Space r s) w.2 i
    rwa [Subsingleton.elim (finCongr h1 i) 0] at h5
  change (Fin.append (w.1 v).1 (anchorPos _ r s w.2 (collapse D v)).1,
    Fin.append (w.1 v).2 (anchorPos _ r s w.2 (collapse D v)).2) =
      joinSpace h t r s (w.1 (v'.succAbove 0),
        MeasurableEquiv.piCongrLeft (fun _ => Space r s) (finCongr h1) w.2 0)
  rw [joinSpace_apply, h2, h3, h4]

/-- A point of the bulk minus a point of the defect, and the same with the opposite sign. -/
theorem sub_joinPoint (x : Space (h+r) (t+s)) (y : Space h t) :
    x - joinPoint y 0 = joinPoint (tangentCoord x - y) (normalCoord x) ∧
      joinPoint y 0 - x = joinPoint (y - tangentCoord x) (-normalCoord x) := by
  constructor <;> refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      simp [joinPoint, tangentCoord, normalCoord]

/-- The normalization of the integral over the two positions. -/
theorem normalization_two (h1 : Dᶜ.card = 1) : normalization D h r =
    ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ((π ^ (-(((h+r) * 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [normalization, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, h1]
  congr 2
  push_cast
  ring

/-! #### The integral over the position of the defect vertex -/

section Integral

variable {B : Graph 2 1} (h0 : B.src 0 = 0) (h1 : B.tgt 0 = 1) {E : Finset (Fin 1)} (hE : 0 ∉ E)
  (u : Fin 0 → Fin 1 × Fin (h+r))

include h0 h1 hE

/-- The form of the edge, without derivatives. -/
theorem edgeKernel_eq (ω : (H T : ℕ) → Form (Space H T) (HTProof.Dir H T))
    (w : JointSpace 2 Dᶜ.card h t r s) : edgeKernel D B E u ω 0 w =
      ExteriorAlgebra.map (edgeLin D h t r s)
        (ω (h+r) (t+s) (merge D h t r s w 0 - merge D h t r s w 1)) := by
  rw [edgeKernel, ite_eq_right hE, ← pullForm_edge h0 h1, h0, h1]
  refine congrArg (pullForm D 1 h t r s) (congrArg (B.parametrixPull 0) ?_)
  exact (Form.eq_sum_coeff (ω (h+r) (t+s)) _).symm

omit h0 h1 hE in
/-- The sign of the graph with the edge from the vertex `0` to the vertex `1`, if `v` is the bulk
vertex. -/
def vertexSign (h t r s : ℕ) (v : Fin 2) : ℂ :=
  if v = 0 then (-1) ^ ((h+t) * (h+r+(t+s)) + r*t) else (-1) ^ (h+r+(t+s) + r*t)

/-- **The graph with one edge between the bulk and the defect**, with a test form which does not
depend on the position of the defect vertex. The integral over this position gives the propagator of
the normal directions in front of the test form. -/
theorem integral_edge {ε : ℝ} (hε : 0 < ε) (L : ℝ) (hc : 0 < r+s) (hv : v ∉ D) (hv' : v' ∈ D)
    {a : TestForm 1 (h+r) (t+s)}
    (hi : Integrable fun w => positionProduct D (fun x => partialPull (fun _ => v) (a fun _ => x v))
      (fun e => edgeKernel D B E u (fun _ _ => slabPropagator ε L) e w) w) :
    ∫ w, positionProduct D (fun x => partialPull (fun _ => v) (a fun _ => x v))
      (fun e => edgeKernel D B E u (fun _ _ => slabPropagator ε L) e w) w =
        vertexSign h t r s v * ∫ x, Wick.trace (normalBackground h t ε L x * a x) := by
  have h2 : Dᶜ.card = 1 := card_bulk hv hv'
  have h3 : v' ≠ v := fun h => hv (h ▸ hv')
  let F (x : Fin 1 → Space (h+r) (t+s)) : Grassmann (HTProof.Dir (h+r) (t+s)) →ₗ[ℂ] ℂ :=
    coeff (Finset.univ.map (bulkEmb hv)) ∘ₗ LinearMap.mulRight ℂ (ext (bulkDir hv) (a x)) ∘ₗ
      (ExteriorAlgebra.map (edgeLin D h t r s)).toLinearMap
  let f (x : Fin 1 → Space (h+r) (t+s)) (z : Space (h+r) (t+s)) : ℂ :=
    F x (berezin (tangentList h t r s) (slabPropagator ε L z))
  let d (y : Space h t) (x : Space (h+r) (t+s)) : Space (h+r) (t+s) :=
    if v = 0 then x - joinPoint y 0 else joinPoint y 0 - x
  -- the integrand as a function of the position `y` on the defect and the position `x` in the bulk
  let G (p : Space h t × (Fin 1 → Space (h+r) (t+s))) : ℂ := normalization D h r *
    (orderSign h t r s v * endSign v' ^ (h+t) * f p.2 (d p.1 (p.2 0)))
  have h4 (w : JointSpace 2 Dᶜ.card h t r s) :
      positionProduct D (fun x => partialPull (fun _ => v) (a fun _ => x v))
        (fun e => edgeKernel D B E u (fun _ _ => slabPropagator ε L) e w) w =
          G (positions h2 v' h t r s w) := by
    have h5 : (fun _ : Fin 1 => merge D h t r s w v) = (positions h2 v' h t r s w).2 :=
      funext fun i => (merge_bulk hv hv' h2 w).trans (congrArg _ (Subsingleton.elim 0 i))
    have h6 : merge D h t r s w 0 - merge D h t r s w 1 =
        d (positions h2 v' h t r s w).1 ((positions h2 v' h t r s w).2 0) := by
      simp only [d, ← merge_defect hv' h2 w, ← merge_bulk hv hv' h2 w]
      split_ifs with h7
      · rw [h7, show v' = 1 by omega]
      · rw [show v = 1 by omega, show v' = 0 by omega]
    rw [positionProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      edgeKernel_eq h0 h1 hE, pullForm_bulk hv, coeff_edge hv hv', h5, h6]
    rfl
  -- the integral over `y`
  have h5 (x : Fin 1 → Space (h+r) (t+s)) : ∫ y, G (y, x) =
      vertexSign h t r s v * Wick.trace (normalBackground h t ε L x * a x) := by
    let K : ℂ := coeff Finset.univ (normalBackground h t ε L x * a x)
    have h6 (n : Space r s) {c : ℂ} (hn : dilate (endSign v) (slabPropagator ε L n) =
        c • slabPropagator ε L (normalCoord (x 0))) : ((π ^ (-(h : ℝ)) : ℝ) : ℂ) *
          ∫ y : Space h t, f x (joinPoint y n) = (-1) ^ (h + t + r * t) * (c * K) := by
      refine (integral_slabPropagator hε L (F x) n).trans (congrArg _ ?_)
      refine (coeff_normal hv hv' _ (a x)).trans ?_
      rw [hn, map_smul, map_smul, smul_mul_assoc, map_smul]
      rfl
    have h8 (i : ℕ) : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [G, integral_const_mul]
    rw [normalization_two h2, Wick.trace, LinearMap.smul_apply, smul_eq_mul]
    change _ = _ * (_ * K)
    generalize ((π ^ (-(((h+r) * 1 : ℕ) : ℝ)) : ℝ) : ℂ) = c
    rcases eq_or_ne v 0 with rfl | h9
    · have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
        (volume : Measure (Space h t))
      have h10 : ∫ y, f x (d y (x 0)) = ∫ y, f x (joinPoint y (normalCoord (x 0))) := by
        simp only [d, ite_true, sub_joinPoint]
        exact integral_sub_left_eq_self (fun y => f x (joinPoint y (normalCoord (x 0)))) volume
          (tangentCoord (x 0))
      have h11 := h6 (normalCoord (x 0)) (c := 1) (by
        rw [one_smul, show endSign 0 = 1 from ite_eq_left rfl, dilate, one_smul,
          ExteriorAlgebra.map_id, AlgHom.id_apply])
      rw [h10, show endSign v' = -1 from ite_eq_right h3, orderSign, vertexSign, ite_eq_left rfl,
        ite_eq_left rfl, pow_add _ _ (r*t)]
      rw [pow_add _ (h+t)] at h11
      linear_combination c * (-1) ^ ((h+t) * (h+r+(t+s))) * ((-1) ^ (h+t) * h11 +
        (-1) ^ (r*t) * K * h8 (h+t))
    · have h10 : ∫ y, f x (d y (x 0)) = ∫ y, f x (joinPoint y (-normalCoord (x 0))) := by
        simp only [d, ite_eq_right h9, sub_joinPoint]
        exact integral_sub_right_eq_self (fun y => f x (joinPoint y (-normalCoord (x 0))))
          (tangentCoord (x 0))
      have h11 := h6 (-normalCoord (x 0)) (c := (-1) ^ (r+s)) (by
        rw [endSign, ite_eq_right h9]
        exact dilate_slabPropagator hε L hc _)
      rw [h10, show endSign v' = 1 from ite_eq_left (by omega), orderSign, vertexSign,
        ite_eq_right h9, ite_eq_right h9, one_pow, one_mul, one_mul,
        show h+r+(t+s) + r*t = h+t+r*t + (r+s) by ring, pow_add _ _ (r+s)]
      linear_combination c * h11
  rw [integral_congr_ae (.of_forall h4), (positions_preserving h2).integral_comp' G]
  have : SFinite (volume : Measure (Space h t × (Fin 1 → Space (h+r) (t+s)))) :=
    Measure.prod.instSFinite
  have h6 : Integrable G := by
    rw [funext h4] at hi
    exact ((positions_preserving h2).integrable_comp_emb
      (positions h2 v' h t r s).measurableEmbedding).mp hi
  rw [Measure.volume_eq_prod, integral_prod_symm G h6, integral_congr_ae (.of_forall h5),
    integral_const_mul]

end Integral

end HTProof.Graph.Defect.Intrinsic.Source

/-! ### Products of functions -/

namespace HTProof

open Graph

variable {n k H T : ℕ}

/-- Derivatives in the positions of the other vertices do not act on a function of the first
position. -/
theorem positionWord_succ {f : Space H T → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {g : (Fin n → Space H T) → ℂ} (hg : BoundedDerivs g) (l : List (Fin n × Fin H)) :
    positionWord (l.map (Prod.map Fin.succ id)) (fun z => f (z 0) * g (z ∘ Fin.succ)) =
      fun z => f (z 0) * positionWord l g (z ∘ Fin.succ) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    have h1 : wirt i.1.succ i.2 (fun z => f (z 0) * g (z ∘ Fin.succ)) =
        fun z => f (z 0) * wirt i.1 i.2 g (z ∘ Fin.succ) := by
      funext z
      have h2 := wirt_factor (fun _ : Fin (n+1) => f) (fun _ => hf) i.1.succ i.2 0 z
      have h3 := wirt_positions Fin.succ i.1.succ i.2 hg z
      rw [ite_eq_right (Fin.succ_ne_zero i.1).symm] at h2
      rw [Finset.sum_filter] at h3
      simp only [Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
      rw [wirt_eq] at h2 h3 ⊢
      rw [Frame.deriv_mul _ _ ?_ ?_, h2, h3, zero_mul, zero_add]
      · exact ((hf.differentiable (by simp)) _).comp z (differentiableAt_apply 0 z)
      · exact ((hg.1.differentiable (by simp)) _).comp z (by fun_prop)
    refine (congrArg (positionWord _) h1).trans (ih ?_)
    rw [wirt_eq]
    exact hg.frameDeriv _ _

/-- The derivatives of a product of functions of the positions, times a constant form. -/
theorem partialJet_separated {f : Fin k → Space H T → ℂ} (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) (D : Grassmann (PosDir k H T))
    (x : Fin n → Space H T) : partialJet ρ l (separatedForm f D) x =
      positionWord l (fun z => ∏ i, f i (z i)) (x ∘ ρ) • partialPull ρ D := by
  obtain ⟨q, hq⟩ := positionWord_external (T := T) l
  have h1 := hq f hf 1
  simp only [mul_one] at h1
  have h2 (I) : Form.coeff I (separatedForm f D) =
      fun z => (∏ i, f i (z i)) * Grassmann.coeff I D := by
    funext z
    rw [Form.coeff, separatedForm, map_smul, smul_eq_mul]
  conv_rhs => rw [← Grassmann.monomial.sum_repr D]
  simp only [partialJet, h1, h2, hq f hf, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rfl

end HTProof
end
