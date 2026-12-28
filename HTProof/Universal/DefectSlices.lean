module

public import HTProof.Universal.DefectJoint
public import HTProof.Universal.GraphSplitTestMoment
public import HTProof.Universal.GraphCollisionDensity

/-!
# Holomorphic differentiation on the two sets of positions

Section 7, U8(d). In the tangent directions the last position is a
translation. All normal positions are relative to the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Complex

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → ℝ} {F : X × Y → ℂ}

theorem translate {f : X → ℂ} (hf : Enveloped g f) (a : X) :
    Enveloped (fun x => g (a+x)) (fun x => f (a+x)) := by
  refine ⟨hf.1.comp (contDiff_const.add contDiff_id),fun k => ?_⟩
  obtain ⟨C,h⟩ := hf.2 k
  refine ⟨C,fun x => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact h _

theorem first_slice (hf : Enveloped (fun z => g z.1) F) (y : Y) :
    Enveloped g (fun x => F (x,y)) := by
  simpa [Function.comp_def] using
    (translate hf (0,y)).comp_linear (ContinuousLinearMap.inl ℝ X Y)

theorem second_slice (hf : Enveloped (fun z => g z.1) F) (x : X) :
    Enveloped 1 (fun y => F (x,y)) := by
  have h : Enveloped (fun _ : Y => g x) (fun y => F (x,y)) := by
    simpa [Function.comp_def] using
      (translate hf (x,0)).comp_linear (ContinuousLinearMap.inr ℝ X Y)
  refine ⟨h.1,fun k => ?_⟩
  obtain ⟨C,hc⟩ := h.2 k
  exact ⟨C * g x,fun y => by simpa using hc y⟩

def holo (v : ℂ → X) (f : X → ℂ) (x : X) :=
  (fderiv ℝ f x (v 1) + Complex.I * fderiv ℝ f x (v (-Complex.I))) / 2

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

def tangential (j : Fin n) (a : Fin h) (f : JointSpace n p h t r s → ℂ) :=
  holo (fun c => (Pi.single j (Pi.single a c,0),0)) f

def normalDeriv (j : Fin p) (a : Fin r) (f : JointSpace n p h t r s → ℂ) :=
  holo (fun c => (0,Pi.single j (Pi.single a c,0))) f

include hf in
theorem tangent_slice (j : Fin n) (a : Fin h) (y : Positions p r s) :
    wirt j a (fun x => f (x,y)) = fun x => tangential j a f (x,y) := by
  funext x
  have hd := ((hf.differentiable (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x (𝕜 := ℝ)))).fderiv
  change fderiv ℝ (fun x => f (x,y)) x = _ at hd
  simp [wirt,tangential,holo,hd]

include hf in
theorem normal_slice (j : Fin p) (a : Fin r) (x : Positions n h t) :
    wirt j a (fun y => f (x,y)) = fun y => normalDeriv j a f (x,y) := by
  funext y
  have hd := ((hf.differentiable (x,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
  change fderiv ℝ (fun y => f (x,y)) y = _ at hd
  simp [wirt,normalDeriv,holo,hd]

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
