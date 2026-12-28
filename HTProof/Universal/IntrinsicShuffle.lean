module

public import HTProof.Universal.IntrinsicCuts
public import HTProof.Universal.DefectSeparate

/-!
# Interchange signs for mixed cuts

Section 7, U8(d). The exponent of each crossing is the product
of the two form degrees. The stable partition retains the original
order within each species and within each side of the cut.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {n m h t r s : ℕ}

section
variable {R : Type} [Ring R] [Algebra ℂ R] (S : Finset (Fin m)) (d : Fin m → ℕ)
  (w : Fin m → R) (hw : ∀ i j, w i * w j = (-1 : ℂ)^(d i*d j) • (w j * w i))

def crossings : List (Fin m) → ℕ
  | [] => 0
  | i :: l => (if i ∈ S then 0 else d i * ((l.filter fun j => j ∈ S).map d).sum) +
    crossings l

include hw in
private theorem move_past (i : Fin m) (l : List (Fin m)) :
    w i * (l.map w).prod = (-1 : ℂ)^(d i * (l.map d).sum) • ((l.map w).prod * w i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,hw,smul_mul_assoc,mul_assoc,ih,
      mul_smul_comm,smul_smul,List.map_cons,List.sum_cons,mul_add,pow_add,mul_assoc]

include hw in
theorem shuffle (l : List (Fin m)) :
    (l.map w).prod = (-1 : ℂ)^crossings S d l •
      (((l.filter fun i => i ∈ S).map w).prod * ((l.filter fun i => i ∉ S).map w).prod) := by
  induction l with
  | nil => simp [crossings]
  | cons i l ih =>
    by_cases hi : i ∈ S
    · simp only [List.map_cons,List.prod_cons,crossings,hi,↓reduceIte,zero_add,
        List.filter_cons_of_pos,decide_true,not_true_eq_false,decide_false,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg]
      rw [ih,mul_smul_comm,mul_assoc]
    · simp only [List.map_cons,List.prod_cons,crossings,hi,↓reduceIte,decide_false,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg,decide_true,
        List.filter_cons_of_pos]
      rw [ih,mul_smul_comm,← mul_assoc,move_past d w hw,smul_mul_assoc,smul_smul,
        ← pow_add,mul_assoc,add_comm]

end

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

def edgeDegree (h t r s : ℕ) (e : Fin m) := if e ∈ E then h+t else h+r+(t+s)

def edgeSign (h t r s : ℕ) : ℂ :=
  (-1 : ℂ)^crossings (G.edgeSet C) (edgeDegree E h t r s) (List.finRange m)

theorem edge_swap {q : X n m h t r s} (hp : ∀ i, 0 < q.2 i) (i j : Fin m) :
    edge D G E h t r s i 0 q * edge D G E h t r s j 0 q =
      (-1 : ℂ)^(edgeDegree E h t r s i * edgeDegree E h t r s j) •
        (edge D G E h t r s j 0 q * edge D G E h t r s i 0 q) := by
  have hprod (a) : ∃ c : ℂ, edge D G E h t r s a 0 q =
      c • ((vectors D G E q a).map (ExteriorAlgebra.ι ℂ)).prod := by
    simpa using scalar_multiple D G E hp 0 [a]
  have hlen (a) : (vectors D G E q a).length = edgeDegree E h t r s a := by
    unfold vectors edgeDegree
    split <;> rw [vecsAlong_length]
  obtain ⟨c,hi⟩ := hprod i
  obtain ⟨b,hj⟩ := hprod j
  rw [hi,hj,smul_mul_smul_comm,smul_mul_smul_comm,Grassmann.prod_mul_prod_comm,
    hlen,hlen,mul_comm c,smul_comm]

theorem inner_edge (e : Fin (G.edgeSet C).card)
    {q : X n m h t r s} (hp : 0 < q.2 (G.innerEdge C e)) :
    edge D G E h t r s (G.innerEdge C e) 0 q =
      ExteriorAlgebra.map (innerForms D G C h t r s)
        (edge (innerMarks D C) (G.induced C) (innerSpecies G E C) h t r s e 0
          (subpoint G C q)) := by
  have hm : e ∈ innerSpecies G E C ↔ (G.innerEdge C e).val ∈ E := by simp [innerSpecies]
  simp only [edge,hm]
  split
  · refine prop_map _ _ _ _ _ _ hp (congrArg (along h t r s) (subpoint_edge G C e q)) ?_
    simp only [vecsAlong,List.map_append,List.map_ofFn]
    congr 1
    · congr 1
      funext a
      change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
        ((yD (Fin.castAdd r a) (G.edgeMap (G.innerEdge C e) q)).comp (G.edgeMap (G.innerEdge C e)))) =
        innerForms D G C h t r s (proj (innerMarks D C) _ h t r s
          ((graphFrame C.card _ (h+r) (t+s)).symVec ((yD (Fin.castAdd r a)
            ((G.induced C).edgeMap e (subpoint G C q))).comp ((G.induced C).edgeMap e))))
      simp only [Graph.symVec_yD,subpoint,map_add,map_smul,map_sub,innerForms_time,
        innerForms_pos,inner_src,inner_tgt]
    · congr 1
      funext a
      change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
        ((sD (Fin.castAdd s a) (G.edgeMap (G.innerEdge C e) q)).comp (G.edgeMap (G.innerEdge C e)))) =
        innerForms D G C h t r s (proj (innerMarks D C) _ h t r s
          ((graphFrame C.card _ (h+r) (t+s)).symVec ((sD (Fin.castAdd s a)
            ((G.induced C).edgeMap e (subpoint G C q))).comp ((G.induced C).edgeMap e))))
      simp only [Graph.symVec_sD,subpoint,map_add,map_smul,map_sub,innerForms_time,
        innerForms_pos,inner_src,inner_tgt]
  · exact inner_prop D G C e 0 hp

end HTProof.Graph.Defect.Intrinsic
end
