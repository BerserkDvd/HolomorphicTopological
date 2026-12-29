module

public import HTProof.Universal.IntrinsicLeibniz

/-!
# A derivative in the position of a vertex, for the propagators with defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The propagator of a defect edge
is replaced by a form on all positions in the bulk, which has the Gaussian factor of the bulk times
a constant (`piece`). Let `pieceTest` be the value of a linear functional `L` on the product of a
test form `a` and these propagators, with the derivatives `q` in the shifts, as a function of the
positions. The constants do not depend on the positions and can be included in `L` (`pieceTest_eq`).

So relation U4(b) holds for these propagators (`pieceTest_word`): the holomorphic derivative of
`pieceTest` in the position of a vertex `v` is the term with this derivative of the test form plus
the signed sum of the terms with one more derivative in the shift of an edge at `v`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Fin m → ℝ)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))

/-- The value of the linear functional `L` on the test form `a` times the propagators of all edges,
with the derivatives `q` in the shifts, as a function of the positions `x` at the times `τ`. The
propagators of the defect edges are extended to the positions in the bulk. -/
def pieceTest (x : Fin n → Space (h+r) (t+s)) :=
  G.lift.zFactor q.get (x,τ) * L (posEmbed (a x) * (List.ofFn (piece G E h t r s)).prod (x,τ))

/-- The product of the extended propagators is the product of their Gaussian factors times the
product of their one-forms. -/
theorem piece_weight (p : X n m h t r s) :
    (List.ofFn (piece G E h t r s)).prod p =
      weight G E p • (blocks G E h t r s).prod p := by
  have he := congrFun (kernel_eq (h := h) (r := r) (t := t) (s := s) G E (k := 0) Fin.elim0) p
  simpa [kernel,mult,Good,zFactor,Form.ofFun,Algebra.smul_def] using he.symm


/-- The constants of the defect edges can be moved into the linear functional. -/
theorem pieceTest_eq :
    pieceTest G E τ L q a = edgeTest G E τ ((∏ e, adjust E t s e) • L) q a := by
  funext x
  rw [pieceTest,piece_weight,mul_smul_comm,map_smul,smul_eq_mul,weight,edgeTest,edgeWeight,
    LinearMap.smul_apply,smul_eq_mul]
  ring

variable {a} (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (x : Fin n → Space (h+r) (t+s))
  (ht : ∀ e, 0 < τ e)


include ha v j ht in
/-- The function `pieceTest` is differentiable in the positions, at positive times. -/
theorem pieceTest_deriv :
    DifferentiableAt ℝ (pieceTest G E τ L q a) x := by
  rw [pieceTest_eq]
  exact (edgeTest_deriv G E τ _ _ ha v j x ht).1

include ha ht in
/-- **U4(b) for the extended propagators.** The derivative in the holomorphic direction `j` of the
position of `v`, after a word `l` of derivatives of the test form, is the term with the longer word
plus the signed sum of the terms with one more derivative in the shift of an edge at `v`. -/
theorem pieceTest_word (l : List (Fin n × Fin (h+r))) :
    wirt v j (pieceTest G E τ L q (partialJet id l a)) x =
      pieceTest G E τ L q (partialJet id (l ++ [(v,j)]) a) x +
      ∑ e, (G.lift.incidence e v : ℂ) * pieceTest G E τ L (q ++ [(e,j)]) (partialJet id l a) x := by
  simp only [pieceTest_eq]
  have he := (edgeTest_deriv G E τ ((∏ e, adjust E t s e) • L) q (ha.partialJet id l) v j x ht).2
  have hh : partialJet id [(v,j)] (partialJet id l a) = partialJet id (l ++ [(v,j)]) a := by
    funext y
    apply monomial.ext_elem
    intro I
    change Form.coeff I _ y = Form.coeff I _ y
    rw [coeff_vertexJet (ha.partialJet _ _),partialJet_wirt ha]
    simp [Finset.sum_filter]
  rw [he,hh]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeTest,edgeTest,edgeWeight,edgeWeight,zFactor_list,zFactor_list,List.map_append,List.map_cons,
    List.map_singleton,List.prod_append,List.prod_cons,List.prod_singleton,mul_comm _ (-yCoord _ _)]

end HTProof.Graph.Defect.Intrinsic
end
