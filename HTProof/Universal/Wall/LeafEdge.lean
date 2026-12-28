module

public import HTProof.Universal.Wall.JumpForms
public import HTProof.Universal.Wall.LeafForms
public import HTProof.Analysis.OneForms
public import HTProof.Universal.PropagatorHeat
public import HTProof.Universal.RootSlope

/-!
# The form of the new edge of a graph with a leaf

Layer U, for statement D13 of `SPEC.md`. The new edge goes from the new vertex on the wall, with the
position `y`, to the vertex `v`, with the position `(x, u)`, where `u` is the height. The
differentials of `y` occur in no other form of the graph. Hence only the part of the form of the new
edge which contains all of them matters.

* For the propagator at the time `τ` it is `-(-1)^(h+t) lineKernel u τ` times the heat kernel
  `heatDensity τ (y - x)` of the wall (`coeff_propagator`).
* For the heat kernel at the time `L` it is `jumpSlope L u du` times the heat kernel of the wall
  (`coeff_heat`).

The form of the edge is a function times the product of one-forms, one for each direction along the
wall (`wallVec`) and one for the direction normal to it (`heightVec`). Along the differentials of
`y` the components of the first ones are diagonal (`wallVec_new`), and those of the last one vanish.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.WallLeaf
open Grassmann GraphDir
open scoped Classical

variable {n m h t : ℕ} (D : Finset (Fin n)) (G : Graph n m) (v : Fin n) (E : Finset (Fin m))

/-! ### The one-forms of the new edge -/

/-- The one-forms of the new edge for the directions along the wall. -/
def wallVec (q : X (n+1) (m+1) h t 0 1) (u : Fin h ⊕ₗ Fin t) :
    Dir (leafMarks D) (m+1) h t 0 1 → ℂ :=
  Sum.elim (fun a => (frame (leafMarks D) (m+1) h t 0 1).symVec
      ((yD a ((G.withLeaf v).edgeMap 0 q)).comp ((G.withLeaf v).edgeMap 0)))
    (fun b => (frame (leafMarks D) (m+1) h t 0 1).symVec
      ((sD (Fin.castAdd 1 b) ((G.withLeaf v).edgeMap 0 q)).comp ((G.withLeaf v).edgeMap 0)))
    (ofLex u)

/-- The one-form of the new edge for the direction normal to the wall. -/
def heightVec (q : X (n+1) (m+1) h t 0 1) : Dir (leafMarks D) (m+1) h t 0 1 → ℂ :=
  (frame (leafMarks D) (m+1) h t 0 1).symVec
    ((sD (Fin.last t) ((G.withLeaf v).edgeMap 0 q)).comp ((G.withLeaf v).edgeMap 0))

theorem vecs_leaf (q : X (n+1) (m+1) h t 0 1) :
    vecsAlong (H := h+0) (T := t+1) (frame (leafMarks D) (m+1) h t 0 1)
        ((G.withLeaf v).edgeMap 0) q =
      (wallDirs h t).map (wallVec D G v q) ++ [heightVec D G v q] := by
  rw [vecsAlong, List.ofFn_succ', List.concat_eq_append, ← List.append_assoc]
  refine congrArg (· ++ _) ?_
  rw [wallDirs, List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

/-- The diagonal components of the one-forms along the wall. -/
def wallScale (τ : ℝ) (u : Fin h ⊕ₗ Fin t) : ℂ :=
  Sum.elim (fun _ => ((τ : ℝ) : ℂ)⁻¹) (fun _ => (((Real.sqrt τ)⁻¹ : ℝ) : ℂ)) (ofLex u)

theorem prod_wallScale (τ : ℝ) : ((wallDirs h t).map (wallScale τ)).prod =
    ((τ : ℂ)⁻¹) ^ h * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ t := by
  rw [wallDirs, List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
    List.prod_ofFn]
  simp [wallScale, Sum.inlₗ, Sum.inrₗ]

section Components

variable {D v}

/-- The one-forms along the wall are diagonal in the differentials of the new position. -/
theorem wallVec_new (q : X (n+1) (m+1) h t 0 1) (u w : Fin h ⊕ₗ Fin t) :
    wallVec D G v q u (newDir D m h t 0 1 w) = if u = w then wallScale (q.2 0) u else 0 := by
  -- the differentials of the old position and of the time have no such components
  have h1 (u : Fin h ⊕ₗ Fin t) (c d x : ℂ) : c * (d * 0) + x * ((posVec (0 : Fin (n+1))
      (toLex (tangent h t 0 1 (ofLex u))) : J (n+1) (m+1) h t 0 1 → ℂ) (newDir D m h t 0 1 w).val -
        0) = if u = w then x else 0 := by
    have h2 : (posVec (0 : Fin (n+1)) (toLex (tangent h t 0 1 (ofLex u))) :
        J (n+1) (m+1) h t 0 1 → ℂ) (newDir D m h t 0 1 w).val = if u = w then 1 else 0 := by
      refine (Pi.single_apply _ _ _).trans (if_congr (pos_inj.trans ?_) rfl rfl)
      exact ⟨fun he => (ofLex.injective ((tangent h t 0 1).injective he.2)).symm,
        fun he => ⟨rfl, by rw [he]; rfl⟩⟩
    rw [h2]
    split_ifs <;> ring
  revert u
  refine Lex.rec ?_
  rintro (a | b)
  · exact (congrFun ((G.withLeaf v).symVec_yD (H := h+0) (T := t+1) 0 a q)
      (newDir D m h t 0 1 w).val).trans (h1 (toLex (.inl a)) _ _ _)
  · exact (congrFun ((G.withLeaf v).symVec_sD (H := h+0) (T := t+1) 0 (Fin.castAdd 1 b) q)
      (newDir D m h t 0 1 w).val).trans (h1 (toLex (.inr b)) _ _ _)

theorem pullForm_height : Grassmann.ext (oldDir D m h t 0 1)
    (pullForm D m h t 0 1 (θ (heightDir h t v))) = ExteriorAlgebra.ι ℂ
      (proj (leafMarks D) (m+1) h t 0 1 (posVec v.succ (Sum.inrₗ (Fin.last t)))) := by
  rw [← pullForm_old, ext_θ leafDir.injective, pullForm, AlgHom.comp_apply, posEmbed_θ, θ,
    ExteriorAlgebra.map_apply_ι]
  rfl

/-- The one-form normal to the wall contains `dτ` and the differential of the height of `v`. -/
theorem heightVec_eq {q : X (n+1) (m+1) h t 0 1} (hq : On (leafMarks D) q) :
    ExteriorAlgebra.ι ℂ (heightVec D G v q) =
      ((-((q.1 v.succ).2 (Fin.last t) * rootSlope (q.2 0)) : ℝ) : ℂ) •
          θ (clockDir (leafMarks D) h t 0 1 0) +
        ((-(Real.sqrt (q.2 0))⁻¹ : ℝ) : ℂ) •
          Grassmann.ext (oldDir D m h t 0 1) (pullForm D m h t 0 1 (θ (heightDir h t v))) := by
  -- the height of the new vertex is zero
  have h3 : proj (leafMarks D) (m+1) h t 0 1 (posVec 0 (Sum.inrₗ (Fin.last t))) = 0 :=
    proj_normal (leafMarks D) (zero_mem D) (Sum.inr 0)
  have h4 : (q.1 0).2 (Fin.last t) = 0 := (hq _ (zero_mem D)).2 0
  have h5 : ExteriorAlgebra.ι ℂ (proj (leafMarks D) (m+1) h t 0 1 (timeVec 0)) =
      θ (clockDir (leafMarks D) h t 0 1 0) :=
    (projected_θ (leafMarks D) (clockDir (leafMarks D) h t 0 1 (0 : Fin (m+1)))).symm
  refine (congrArg (ExteriorAlgebra.ι ℂ ∘ proj (leafMarks D) (m+1) h t 0 1)
    ((G.withLeaf v).symVec_sD (H := h+0) (T := t+1) 0 (Fin.last t) q)).trans ?_
  simp only [Function.comp_apply, map_add, map_smul, map_sub, smul_smul]
  rw [show (G.withLeaf v).src 0 = 0 from rfl, show (G.withLeaf v).tgt 0 = v.succ from rfl, h3, h4,
    h5, pullForm_height, map_zero, zero_sub, zero_sub, smul_neg, ← neg_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, neg_mul]
  rfl

end Components

/-! ### The Berezin integral over the new position -/

/-- The position of the new vertex relative to the vertex `v`, along the wall. -/
def wallPart (v : Fin n) (q : X (n+1) (m+1) h t 0 1) : Space h t :=
  (tangentPoint q).1 0 - (tangentPoint q).1 v.succ

/-- The function in the form of the new edge: the heat kernel of the wall times a Gaussian in the
height of `v`. -/
def edgeScale (v : Fin n) (q : X (n+1) (m+1) h t 0 1) : ℂ :=
  HTProof.heatDensity (q.2 0) (wallPart v q) *
    (((√Real.pi)⁻¹ * Real.exp (-((q.1 v.succ).2 (Fin.last t) / √(q.2 0))^2) : ℝ) : ℂ)

variable {q : X (n+1) (m+1) h t 0 1} (hq : On (leafMarks D) q) (hp : 0 < q.2 0)

include hq in
theorem weightAt_leaf : weightAt (H := h+0) (T := t+1) 0 ((G.withLeaf v).edgeMap 0 q) *
    (((q.2 0 : ℂ)⁻¹) ^ h * (((Real.sqrt (q.2 0))⁻¹ : ℝ) : ℂ) ^ t) = edgeScale v q := by
  have h4 : (q.1 0).2 (Fin.last t) = 0 := (hq _ (zero_mem D)).2 0
  have h1 : (Real.pi ^ (-((t+1 : ℕ) : ℝ) / 2) : ℝ) =
      Real.pi ^ (-(t : ℝ) / 2) * (√Real.pi)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
    congr 1
    push_cast
    ring
  have h2 : ∑ b, sCoord b ((G.withLeaf v).edgeMap (H := h+0) (T := t+1) 0 q) ^ 2 =
      ∑ b, sCoord b (wallPart v q, q.2 0) ^ 2 +
        (((q.1 v.succ).2 (Fin.last t) / √(q.2 0))^2 : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) rfl ?_
    change (((((q.1 0).2 (Fin.last t) - (q.1 v.succ).2 (Fin.last t)) / √(q.2 0) : ℝ)) : ℂ) ^ 2 = _
    rw [h4, zero_sub, neg_div, ← Complex.ofReal_pow, neg_sq]
  have h3 : ∑ a, (((G.withLeaf v).edgeMap (H := h+0) (T := t+1) 0 q).1.1 a +
        (0 : Fin (h+0) → ℂ) a) * yCoord a ((G.withLeaf v).edgeMap (H := h+0) (T := t+1) 0 q) =
      ∑ a, (wallPart v q).1 a * yCoord a (wallPart v q, q.2 0) :=
    Finset.sum_congr rfl fun a _ => by rw [Pi.zero_apply, add_zero]; rfl
  rw [edgeScale, weightAt, heatDensity_eq, propagatorWeight, h1, h2, h3, neg_add,
    add_sub_right_comm, Complex.exp_add]
  push_cast
  ring

include hq hp in
/-- The form of the new edge, integrated over the differentials of the new position. -/
theorem berezin_edge : berezin (newList D m h t 0 1)
      (edge (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0 0 q) =
    edgeScale v q • ExteriorAlgebra.ι ℂ (heightVec D G v q) := by
  unfold edge
  rw [ite_eq_right (zero_notMem_leafEdges E), propagatorAlong_apply _ _ _ (p := q) hp, map_smul,
    ← weightAt_leaf D G v hq, ← prod_wallScale, mul_smul]
  refine congrArg _ ((congrArg (fun l => berezin (newList D m h t 0 1)
    (l.map (ExteriorAlgebra.ι ℂ)).prod) (vecs_leaf D G v q)).trans ?_)
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, List.map_map,
    newList]
  refine (berezin_triangular (wallDirs h t) (newDir D m h t 0 1) (wallVec D G v q)
    ((wallDirs_pairwise h t).imp fun h1 => ?_) _ fun u _ => ?_).trans ?_
  · rw [wallVec_new, ite_eq_right h1.ne']
  · -- the one-form normal to the wall does not contain the differentials of the new position
    rw [heightVec_eq G hq, map_add, map_smul, map_smul,
      contract_ext fun i => (newDir_lt D u i).ne', ← mul_one (θ _), contract_θ_mul, contract_one,
      ite_eq_right (newDir_ne D u 0)]
    simp
  · simp only [wallVec_new, ite_true]

theorem length_newList : (newList D m h t 0 1).length = h+t := by
  simp [newList, wallDirs]

include hq hp in
/-- The propagator of the new edge, integrated over the differentials of the new position. -/
theorem berezin_propagator : berezin (newList D m h t 0 1)
      (propagatorPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0 q) =
    ((-1 : ℂ) ^ (h+t) * (edgeScale v q *
      ((-((q.1 v.succ).2 (Fin.last t) * rootSlope (q.2 0)) : ℝ) : ℂ))) • 1 := by
  rw [propagatorPart, berezin_contract, berezin_edge D G v E hq hp, map_smul, heightVec_eq G hq,
    map_add, map_smul, map_smul, contract_ext (oldDir_ne D), ← mul_one (θ _), contract_θ_mul,
    contract_one, ite_eq_left rfl, length_newList]
  simp [smul_smul]

include hq hp in
/-- The heat kernel of the new edge, integrated over the differentials of the new position. -/
theorem berezin_heat : berezin (newList D m h t 0 1)
      (heatPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0 q) =
    (edgeScale v q * ((-(Real.sqrt (q.2 0))⁻¹ : ℝ) : ℂ)) •
      Grassmann.ext (oldDir D m h t 0 1) (pullForm D m h t 0 1 (θ (heightDir h t v))) := by
  have h1 : clockDir (leafMarks D) h t 0 1 (0 : Fin (m+1)) ∉ newList D m h t 0 1 := fun h1 => by
    obtain ⟨u, -, hu⟩ := List.mem_map.mp h1
    exact newDir_ne D u 0 hu
  rw [heatPart, map_sub, berezin_θ_mul _ _ h1, berezin_edge D G v E hq hp,
    berezin_propagator D G v E hq hp, length_newList, heightVec_eq G hq, mul_smul_comm, mul_one,
    smul_smul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, smul_add, smul_smul,
    smul_smul, add_sub_cancel_left]

/-- The coefficients of a form of the old graph. -/
theorem coeff_old (B : Grassmann (Dir D m h t 0 1)) :
    coeff ((output D h t 0 1 ∅).map (oldEmb D m h t 0 1))
      (Grassmann.ext (oldDir D m h t 0 1) B) = coeff (output D h t 0 1 ∅) B :=
  coeff_ext (f := oldEmb D m h t 0 1) (oldDir_strictMono D) _ B

include hq hp in
/-- **The propagator of the new edge in front of a form of the old graph.** -/
theorem coeff_propagator (B : Grassmann (Dir D m h t 0 1)) :
    coeff (output (leafMarks D) h t 0 1 ∅)
        (propagatorPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0 q *
          Grassmann.ext (oldDir D m h t 0 1) B) =
      (-1 : ℂ) ^ (h+t) * (HTProof.heatDensity (q.2 0) (wallPart v q) *
        ((-lineKernel ((q.1 v.succ).2 (Fin.last t)) (q.2 0) : ℝ) : ℂ)) *
          coeff (output D h t 0 1 ∅) B := by
  rw [coeff_leaf, berezin_propagator D G v E hq hp, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
    coeff_old, edgeScale, mul_assoc (HTProof.heatDensity _ _), ← Complex.ofReal_mul]
  refine congrArg (fun x : ℝ => _ * (_ * (x : ℂ)) * _) ?_
  rw [lineKernel_eq_sqrt _ hp, rootSlope, Real.sq_sqrt hp.le]
  field_simp

include hq hp in
/-- **The heat kernel of the new edge in front of a form of the old graph.** -/
theorem coeff_heat (B : Grassmann (Dir D m h t 0 1)) :
    coeff (output (leafMarks D) h t 0 1 ∅)
        (heatPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0 q *
          Grassmann.ext (oldDir D m h t 0 1) B) =
      HTProof.heatDensity (q.2 0) (wallPart v q) *
        (jumpSlope (q.2 0) ((q.1 v.succ).2 (Fin.last t)) : ℂ) *
          coeff (output D h t 0 1 ∅) (pullForm D m h t 0 1 (θ (heightDir h t v)) * B) := by
  rw [coeff_leaf, berezin_heat D G v E hq hp, smul_mul_assoc, ← map_mul, map_smul, smul_eq_mul,
    coeff_old, edgeScale, mul_assoc (HTProof.heatDensity _ _), ← Complex.ofReal_mul]
  refine congrArg (fun x : ℝ => _ * (x : ℂ) * _) ?_
  rw [jumpSlope, Real.sqrt_mul Real.pi_pos.le, div_pow, Real.sq_sqrt hp.le, neg_div, mul_inv]
  ring

end HTProof.Graph.Defect.Intrinsic.WallLeaf
end
