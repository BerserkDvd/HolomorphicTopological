module

public import HTProof.Universal.IntrinsicInsert

/-!
# The ambient extension is closed along the defect

Section 7, U1. The full Gaussian controls unconstrained positions.
A constant per intrinsic edge restores the normalization of the
tangent heat kernel. Closedness is needed only on the confined locus.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r))

def adjust (t s : ℕ) (e : Fin m) : ℂ :=
  if e ∈ E then ((Real.pi ^ (-(t : ℝ)/2) : ℝ) : ℂ) /
    ((Real.pi ^ (-((t+s : ℕ) : ℝ)/2) : ℝ) : ℂ) else 1

def weight (p : X n m h t r s) :=
  (∏ e, adjust E t s e) * G.lift.anchoredWeight 0 0 p

def kernel (t s : ℕ) : Form (X n m h t r s) (J n m h t r s) :=
  Form.ofFun (fun p => mult G E u t s p * weight G E p) * (blocks G E h t r s).prod

variable {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
  (hp : ∀ e, 0 < p.2 e)

include he ho hp in
theorem log_weight :
    Form.LogDiffIn (graphFrame n m (h+r) (t+s)) (spanAt G E p) (weight G E) p := by
  have h0 : Form.LogDiffIn (graphFrame n m (h+r) (t+s)) (spanAt G E p)
      (fun _ => ∏ e, adjust E t s e) p := by
    refine ⟨differentiableAt_const _,0,Submodule.zero_mem _,?_⟩
    rw [Form.d_ofFun_eq_sym _ (hasFDerivAt_const _ p),Frame.sym_zero,smul_zero]
  unfold weight
  simp only [anchoredWeight,planeWave,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Complex.exp_zero,one_mul,lift_anchoredEdgeMap]
  exact h0.mul (Form.LogDiffIn.prod _ (log_edge D G E he ho hp))

include he ho hp in
theorem closed :
    Form.DiffAt (kernel G E u t s) p ∧
    Form.d (graphFrame n m (h+r) (t+s)) (kernel G E u t s) p = 0 := by
  let F := graphFrame n m (h+r) (t+s)
  have hf : ∀ v ∈ blocks G E h t r s, Form.DiffAt v p ∧
      (∃ w, v p = ExteriorAlgebra.ι ℂ w) ∧ Form.d F v p = 0 := by
    intro v hv
    obtain ⟨l,hl,hvl⟩ := List.mem_flatten.mp hv
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hl
    exact formsAlong_facts F (G.edgeMap e) (hp e) v (block_sub G E e hvl)
  have hw := log_weight D G E he ho hp
  have hm : DifferentiableAt ℝ (mult G E u t s) p := (poly_mult G E u).1 _ _ hp
  have hd := hm.fun_mul hw.1
  refine ⟨Form.diffAt_mul (Form.diffAt_ofFun hd) (Form.d_list_prod_eq_zero F _ hf).1,
    Form.closed_of_span F _ hf hd ?_⟩
  rw [Form.d_ofFun_mul_fun F hm hw.1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw.d_mem)
    (Submodule.smul_mem _ _ (mult_mem G E u hp))

def source (a : TestForm n (h+r) (t+s)) (p : X n m h t r s) :=
  posEmbed (a p.1) * kernel G E u t s p

include he ho hp in
theorem d_source {a : TestForm n (h+r) (t+s)} (ha : IsTestData a) :
    Form.d (graphFrame n m (h+r) (t+s)) (source G E u a) p =
      source G E u (Form.d (posFrame _ _ _) a) p := by
  have hA := d_pullPos (m := m) (show Form.DiffAt a p.1 from
    fun I => ((ha.1 I).differentiable (by simp)).differentiableAt)
  have hh := closed D G E u he ho hp
  rw [show source G E u a = pullPos a * kernel G E u t s from rfl]
  rw [Form.d_mul_of_closed _ hA.1 hh.1 hh.2,hA.2]
  rfl

end HTProof.Graph.Defect.Intrinsic
end
