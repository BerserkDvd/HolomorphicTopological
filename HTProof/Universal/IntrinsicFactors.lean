module

public import HTProof.Universal.IntrinsicNormal

/-!
# Ordered factorization with intrinsic edges

Section 7, U0 and U4. A bulk edge contributes the internal shuffle
of its normal holomorphic and tangent real directions. Its normal
block crosses all later tangent blocks, including intrinsic ones.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [LinearOrder I]
private theorem move (F : Frame E I) (ψ : E →L[ℝ] SpaceTime r s)
    (w : Fin r → ℂ) (φ : Fin m → E →L[ℝ] SpaceTime h t) (z : Fin m → Fin h → ℂ)
    (l : List (Fin m)) {p : E} (hp : 0 < (ψ p).2) (ht : ∀ e, 0 < (φ e p).2) :
    propagatorAlong F ψ w p * (l.map fun e => propagatorAlong F (φ e) (z e)).prod p =
      (-1 : ℂ)^((r+s)*(l.length*(h+t))) •
        ((l.map fun e => propagatorAlong F (φ e) (z e)).prod p * propagatorAlong F ψ w p) := by
  rw [prod_propagatorAlong_apply F φ z l (fun e _ => ht e),propagatorAlong_apply F ψ w hp,
    smul_mul_smul_comm,smul_mul_smul_comm,Grassmann.prod_mul_prod_comm,vecsAlong_length,
    mul_comm (weightAt w _),smul_comm]
  simp [List.length_flatMap,vecsAlong_length,mul_comm]

def phase (h t r s : ℕ) : List (Fin m) → ℂ
  | [] => 1
  | e :: l => if e ∈ G.edgeSet D then phase h t r s l
    else (-1 : ℂ)^(r*t) * (phase h t r s l * (-1)^((r+s)*(l.length*(h+t))))

theorem split (z : Fin m → Fin (h+r) → ℂ) (l : List (Fin m))
    {q : X n m h t r s} (hp : ∀ e, 0 < q.2 e) :
    (l.map fun e => edge D G (G.edgeSet D) h t r s e (z e)).prod q =
      phase D G h t r s l •
        ((l.map fun e => propagatorAlong (frame D m h t r s)
          ((along h t r s).comp (G.edgeMap e)) (z e ∘ Fin.castAdd r)).prod q *
        ((l.filter fun e => e ∉ G.edgeSet D).map fun e => propagatorAlong (frame D m h t r s)
          ((across h t r s).comp (G.edgeMap e)) (z e ∘ Fin.natAdd h)).prod q) := by
  induction l with
  | nil => simp [phase]
  | cons e l ih =>
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,ih,edge,phase,List.filter_cons]
    by_cases he : e ∈ G.edgeSet D
    · simp only [he,↓reduceIte,not_true_eq_false,decide_false,Bool.false_eq_true,
        List.map_cons,List.prod_cons,Pi.mul_apply,mul_smul_comm,mul_assoc]
    · have hm := move (frame D m h t r s) ((across h t r s).comp (G.edgeMap e))
        (z e ∘ Fin.natAdd h) (fun i => (along h t r s).comp (G.edgeMap i))
        (fun i => z i ∘ Fin.castAdd r) l (p := q) (hp e) (fun i => hp i)
      simp only [he,↓reduceIte,not_false_eq_true,decide_true,List.map_cons,List.prod_cons,Pi.mul_apply]
      rw [split_edge _ (G.edgeMap e) (z e) (p := q) (hp e),smul_mul_smul_comm,mul_assoc,
        ← mul_assoc (propagatorAlong _ ((across h t r s).comp (G.edgeMap e)) _ _),
        hm,smul_mul_assoc,mul_smul_comm,smul_smul]
      simp only [mul_assoc]

theorem filter_bulk :
    ((List.finRange m).filter fun e => e ∉ G.edgeSet D) =
      (List.finRange _).map (clocks D G) := by
  refine ((List.sortedLT_finRange m).pairwise.filter _).sortedLT.eq_of_mem_iff
    ((List.sortedLT_finRange _).pairwise.map (clocks D G)
      fun _ _ h => (G.outerEdge D).strictMono h).sortedLT fun e => ?_
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := (G.outerEdge D).surjective ⟨e,Finset.mem_compl.mpr he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact Finset.mem_compl.mp (G.outerEdge D i).prop

theorem factors (z : Fin m → Fin (h+r) → ℂ)
    {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e) :
    product D G (G.edgeSet D) h t r s z q = phase D G h t r s (List.finRange m) •
      (Grassmann.ext (leftDir D m h t r s)
        ((List.ofFn fun e => propagatorAlong (graphFrame n m h t)
          (G.edgeMap e) (z e ∘ Fin.castAdd r)).prod (tangentPoint q)) *
       Grassmann.ext (normalDir D (clocks D G) h t r s)
        ((List.ofFn fun i => propagatorAlong (graphFrame Dᶜ.card _ r s)
          ((G.contract D).anchoredEdgeMap i) (z (clocks D G i) ∘ Fin.natAdd h)).prod
            (restricted D G q))) := by
  rw [product,List.ofFn_eq_map,split D G z _ hp,filter_bulk]
  simp only [List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  · refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
    rw [tangent_edge D G _ _ (hp e),left_eq]
    rfl
  · exact congrArg List.prod (List.map_congr_left fun i _ => normal_edge D G i _ hq (hp _))

end HTProof.Graph.Defect.Intrinsic
end
