module

public import HTProof.Universal.DefectJoint
public import HTProof.Universal.GraphSplitTestMoment
public import HTProof.Universal.GraphCollisionDensity

/-!
# Holomorphic derivatives in the tangential and in the normal positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A configuration of the vertices
of a graph with a defect is given by the tangential positions `x`, in `ℂ^h × ℝ^t`, of all vertices
and by the normal positions `y`, in `ℂ^r × ℝ^s`, of the vertices in the bulk (`JointSpace`). A test
function `f (x,y)` depends on both.

* `holo`: the holomorphic derivative in a complex direction, with the bounds `holo_test`.
* `first_slice`, `second_slice`: bounds for all derivatives of `f` give bounds for the function of
  `x` at fixed `y` and for the function of `y` at fixed `x`.
* `tangential`, `normalDeriv`: the holomorphic derivatives of `f` in the position of one vertex,
  along the defect and normal to it. On the functions of `x` and of `y` alone they are the
  derivatives `wirt` (`tangent_slice`, `normal_slice`).
* `pinned_tame`: a function of `y` with bounded derivatives satisfies the growth condition `Tame`
  for the Gaussian of a connected graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Complex

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → ℝ} {F : X × Y → ℂ}

/-- The bounds for all derivatives are translated with the function. -/
theorem translate {f : X → ℂ} (hf : Enveloped g f) (a : X) :
    Enveloped (fun x => g (a+x)) (fun x => f (a+x)) := by
  refine ⟨hf.1.comp (contDiff_const.add contDiff_id),fun k => ?_⟩
  obtain ⟨C,h⟩ := hf.2 k
  refine ⟨C,fun x => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact h _

/-- If all derivatives of `F (x,y)` are bounded by multiples of `g x`, the same holds for the
function `x ↦ F (x,y)`, for every `y`. -/
theorem first_slice (hf : Enveloped (fun z => g z.1) F) (y : Y) :
    Enveloped g (fun x => F (x,y)) := by
  simpa [Function.comp_def] using
    (translate hf (0,y)).comp_linear (ContinuousLinearMap.inl ℝ X Y)

/-- If all derivatives of `F (x,y)` are bounded by multiples of `g x`, the function `y ↦ F (x,y)`
has bounded derivatives, for every `x`. -/
theorem second_slice (hf : Enveloped (fun z => g z.1) F) (x : X) :
    Enveloped 1 (fun y => F (x,y)) := by
  have h : Enveloped (fun _ : Y => g x) (fun y => F (x,y)) := by
    simpa [Function.comp_def] using
      (translate hf (x,0)).comp_linear (ContinuousLinearMap.inr ℝ X Y)
  refine ⟨h.1,fun k => ?_⟩
  obtain ⟨C,hc⟩ := h.2 k
  exact ⟨C * g x,fun y => by simpa using hc y⟩

/-- The holomorphic derivative `(∂_{v 1} f + i ∂_{v (-i)} f) / 2` of `f` at `x` in the complex
direction `c ↦ v c`. -/
def holo (v : ℂ → X) (f : X → ℂ) (x : X) :=
  (fderiv ℝ f x (v 1) + Complex.I * fderiv ℝ f x (v (-Complex.I))) / 2

/-- If all derivatives of `f` are bounded by multiples of `g`, so are those of its holomorphic
derivative. -/
theorem holo_test (v : ℂ → X) {f : X → ℂ} (hf : Enveloped g f) :
    Enveloped g (holo v f) := by
  have h := ((hf.fderiv_apply (v 1)).add
    ((hf.fderiv_apply (v (-Complex.I))).const_mul Complex.I)).const_mul (1/2)
  unfold holo
  simp only [div_eq_inv_mul,mul_one] at h ⊢
  exact h

variable {n p m h t r s : ℕ}
  {f : JointSpace n p h t r s → ℂ} {v : Fin n}
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

/-- The derivative of a function of the configuration in the holomorphic coordinate `a` of the
tangential position of the vertex `j`. -/
def tangential (j : Fin n) (a : Fin h) (f : JointSpace n p h t r s → ℂ) :=
  holo (fun c => (Pi.single j (Pi.single a c,0),0)) f

/-- The derivative of a function of the configuration in the holomorphic coordinate `a` of the
normal position of the vertex `j` in the bulk. -/
def normalDeriv (j : Fin p) (a : Fin r) (f : JointSpace n p h t r s → ℂ) :=
  holo (fun c => (0,Pi.single j (Pi.single a c,0))) f

include hf in
/-- At fixed normal positions `tangential` is the holomorphic derivative `wirt` of a function of the
tangential positions. -/
theorem tangent_slice (j : Fin n) (a : Fin h) (y : Positions p r s) :
    wirt j a (fun x => f (x,y)) = fun x => tangential j a f (x,y) := by
  funext x
  have hd := ((hf.differentiable (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x (𝕜 := ℝ)))).fderiv
  change fderiv ℝ (fun x => f (x,y)) x = _ at hd
  simp [wirt,tangential,holo,hd]

include hf in
/-- At fixed tangential positions `normalDeriv` is the holomorphic derivative `wirt` of a function
of the normal positions. -/
theorem normal_slice (j : Fin p) (a : Fin r) (x : Positions n h t) :
    wirt j a (fun y => f (x,y)) = fun y => normalDeriv j a f (x,y) := by
  funext y
  have hd := ((hf.differentiable (x,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
  change fderiv ℝ (fun y => f (x,y)) y = _ at hd
  simp [wirt,normalDeriv,holo,hd]

/-- A function of the normal positions with bounded derivatives satisfies the growth condition
`Tame`: times the Gaussian of the connected graph `B` at positive times `u` it decays, with its
first derivatives, like a Gaussian. -/
theorem pinned_tame {B : Graph (p+1) m} (hb : B.Connected)
    {u : Times m} (hu : ∀ i, 0 < u i) {b : Positions p r s → ℂ}
    (h : Enveloped 1 b) : B.Tame u b := by
  let A : Graph (p+1) 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  have ha : (B.append A).Connected := by
    intro v w
    refine Relation.ReflTransGen.mono ?_ v w (hb v w)
    rintro v w ⟨e,he⟩
    exact ⟨Fin.castAdd 0 e,by rw [append_src_left,append_tgt_left]; exact he⟩
  have he : (fun x : Positions p r s => Real.exp (-A.quad x (fun _ => 1))) = 1 := by
    funext x
    simp [quad]
  exact (B.gaussEnv_append A ha hu (τ := fun _ => 1) (fun _ => one_pos)).tame
    (fun _ => (Real.exp_pos _).le) (he.symm ▸ h)

end HTProof.Graph.Defect
end
