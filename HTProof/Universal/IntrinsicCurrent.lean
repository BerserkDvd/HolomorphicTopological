module

public import HTProof.Universal.IntrinsicLeibniz
public import HTProof.Universal.IntrinsicCutAction
public import HTProof.Universal.DefectCutKernel

/-!
# The ambient shift derivative including heat normalization

Section 7, U8(d). The ratio of heat normalizations is independent
of positions. Absorb it in the odd functional to apply U4(b).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Fin m → ℝ)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))

def pieceTest (x : Fin n → Space (h+r) (t+s)) :=
  G.lift.zFactor q.get (x,τ) * L (posEmbed (a x) * (List.ofFn (piece G E h t r s)).prod (x,τ))

theorem piece_weight (p : X n m h t r s) :
    (List.ofFn (piece G E h t r s)).prod p =
      weight G E p • (blocks G E h t r s).prod p := by
  have he := congrFun (kernel_eq (h := h) (r := r) (t := t) (s := s) G E (k := 0) Fin.elim0) p
  simpa [kernel,mult,Good,zFactor,Form.ofFun,Algebra.smul_def] using he.symm


theorem pieceTest_eq :
    pieceTest G E τ L q a = edgeTest G E τ ((∏ e, adjust E t s e) • L) q a := by
  funext x
  rw [pieceTest,piece_weight,mul_smul_comm,map_smul,smul_eq_mul,weight,edgeTest,edgeWeight,
    LinearMap.smul_apply,smul_eq_mul]
  ring

variable {a} (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (x : Fin n → Space (h+r) (t+s))
  (ht : ∀ e, 0 < τ e)


include ha v j ht in
theorem pieceTest_deriv :
    DifferentiableAt ℝ (pieceTest G E τ L q a) x := by
  rw [pieceTest_eq]
  exact (edgeTest_deriv G E τ _ _ ha v j x ht).1

include ha ht in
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
