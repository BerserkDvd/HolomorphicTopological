module

public import HTProof.Universal.IntrinsicLog
public import HTProof.Universal.IntrinsicWords

/-!
# The factors of the derivatives in the shifts

Layer U, for statement U1 of `SPEC.md` with a defect (section 7).

A derivative in the shift `z_e^a` of an edge multiplies the integrand by `-y_e^a`. Here
`y = x̄ / t`, where `x` is the difference of the positions of the ends of the edge and `t` its
Schwinger time. A word `u` of such derivatives gives the product `Graph.zFactor` of these functions.
The propagator of a defect edge does not depend on the normal directions. So the function `mult` is
this product if the word contains no normal derivative of a defect edge (`Good`), and zero
otherwise.

* `mult_eq`: on the configurations with the vertices in `D` on the defect, `mult` is the product of
  the factors.
* `mult_mem`: at positive times the differential of `mult` is a linear combination of the one-forms
  of the propagators (`spanAt`). So this factor does not change the closedness of the product of the
  propagators, which is proved in `IntrinsicClosed.lean`.
* `poly_mult`: `mult` and its first derivatives have polynomial growth in the positions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r))

/-- The word `u` contains no derivative in a normal shift of an edge in `E`, that is, of a defect
edge. -/
def Good : Prop := ∀ i, (u i).1 ∈ E → (u i).2.val < h

/-- The product of the factors `-y_e^a` of the word `u`, as a function of all positions and times.
It is zero if the word contains a normal derivative of a defect edge. -/
def mult (t s : ℕ) (p : X n m h t r s) : ℂ :=
  if Good E u then G.lift.zFactor u p else 0

/-- The function `mult` is differentiable at positive times, and it and its derivative have
polynomial growth in the positions, uniformly for the times in a compact set of positive times. -/
theorem poly_mult : Poly1 (posTimes m) (mult G E u t s) := by
  unfold mult
  by_cases hg : Good E u
  · simp only [hg,↓reduceIte]
    exact G.lift.poly1_zFactor u
  · simp only [hg,↓reduceIte]
    exact Poly1.const _

/-- On the configurations with the vertices in `D` on the defect, `mult` is the product of the
factors of the word. For a defect edge the factor of a normal derivative is zero there. -/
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
/-- If the word contains no normal derivative of a defect edge, the differential of the product of
its factors at positive times lies in the span of the one-forms of the propagators. -/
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
/-- At positive times the differential of `mult` lies in the span of the one-forms of the
propagators. -/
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
