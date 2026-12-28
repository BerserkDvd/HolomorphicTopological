module

public import HTProof.Universal.IntrinsicLog

/-!
# Differential of the holomorphic insertion

Section 7, U1. Extend the restricted derivative multiplier by zero
when any letter asks for normal momentum on an intrinsic edge.
This extension has differential in the span of the retained forms.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r))

def Good : Prop := ∀ i, (u i).1 ∈ E → (u i).2.val < h

def mult (t s : ℕ) (p : X n m h t r s) : ℂ :=
  if Good E u then G.lift.zFactor u p else 0

theorem poly_mult : Poly1 (posTimes m) (mult G E u t s) := by
  unfold mult
  by_cases hg : Good E u
  · simp only [hg,↓reduceIte]
    exact G.lift.poly1_zFactor u
  · simp only [hg,↓reduceIte]
    exact Poly1.const _

theorem mult_eq (he : E ⊆ G.edgeSet D) (z : Points D h t r s m) :
    mult G E u t s (ambient D z) = G.lift.zFactor u (ambient D z) := by
  unfold mult
  split
  · rfl
  rename_i hn
  unfold Good at hn
  push Not at hn
  obtain ⟨i,hi,ha⟩ := hn
  symm
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  let b : Fin r := ⟨(u i).2.val-h,by omega⟩
  rw [show (u i).2 = Fin.natAdd h b by ext; simp [b]; omega,
    shift_zero D G (he hi),neg_zero]

variable {p : X n m h t r s} (hp : ∀ e, 0 < p.2 e)
include hp in
theorem word_mem (hg : Good E u) :
    Form.d (graphFrame n m (h+r) (t+s)) (Form.ofFun (G.lift.zFactor u)) p ∈ spanAt G E p := by
  let F := graphFrame n m (h+r) (t+s)
  induction k with
  | zero =>
    have hz : (G.lift.zFactor (T := t+s) u) = fun _ => 1 := by funext x; simp [zFactor]
    rw [hz,Form.d_ofFun_eq_sym _ (hasFDerivAt_const (1 : ℂ) p),Frame.sym_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    let v := u ∘ Fin.succ
    let f : X n m h t r s → ℂ := fun q => yCoord (u 0).2 (G.edgeMap (u 0).1 q)
    have hf : DifferentiableAt ℝ f p :=
      ((hasFDerivAt_yCoord (u 0).2 (hp (u 0).1).ne').comp p
        (G.edgeMap (u 0).1).hasFDerivAt).differentiableAt
    have hh : G.lift.zFactor (T := t+s) u = fun q => -f q * G.lift.zFactor v q := by
      funext q
      rw [zFactor,Fin.prod_univ_succ,zFactor,lift_anchoredEdgeMap]
      rfl
    rw [hh,Form.d_ofFun_mul_fun _ hf.fun_neg ((G.lift.poly1_zFactor v).1 _ _ hp),
      Form.d_ofFun_neg]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (ih v (fun i => hg i.succ)))
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ (has_y G E _ _ (hg 0))))

include hp in
theorem mult_mem :
    Form.d (graphFrame n m (h+r) (t+s)) (Form.ofFun (mult G E u t s)) p ∈ spanAt G E p := by
  unfold mult
  by_cases hg : Good E u
  · simp only [hg,↓reduceIte]
    exact word_mem G E u hp hg
  · simp only [hg,↓reduceIte]
    rw [Form.d_ofFun_eq_sym _ (hasFDerivAt_const (0 : ℂ) p),Frame.sym_zero]
    exact Submodule.zero_mem _

end HTProof.Graph.Defect.Intrinsic
end
