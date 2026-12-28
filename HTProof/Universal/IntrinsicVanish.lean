module

public import HTProof.Universal.IntrinsicEdges
public import HTProof.Universal.DefectSupport

/-!
# Sparsity with intrinsic propagators

Section 7, U3. Every edge uses tangent one-forms. Only the bulk
edges use normal one-forms. A common Euler contraction still removes
one dimension on each nonempty induced subgraph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
variable (E : Finset (Fin m))

def vectors (q : X n m h t r s) (e : Fin m) :=
  if e ∈ E then vecsAlong (frame D m h t r s) ((along h t r s).comp (G.edgeMap e)) q
  else vecsAlong (frame D m h t r s) (G.edgeMap e) q

theorem vectors_sub (q : X n m h t r s) (e : Fin m) :
    vectors D G E q e ⊆ vecsAlong (frame D m h t r s) (G.edgeMap e) q := by
  unfold vectors
  split
  · intro v hv
    simp only [vecsAlong,List.mem_append,List.mem_ofFn] at hv ⊢
    rcases hv with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact .inl ⟨Fin.castAdd r a,rfl⟩
    · exact .inr ⟨Fin.castAdd s b,rfl⟩
  · exact fun _ h => h

theorem length (q : X n m h t r s) (l : List (Fin m)) :
    (l.flatMap (vectors D G E q)).length =
      (h+t)*l.length + (r+s)*(l.filter fun e => e ∉ E).length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    by_cases he : e ∈ E <;>
      simp only [vectors,he,↓reduceIte,vecsAlong_length,List.filter_cons,List.length_cons,
        not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true] <;> ring

variable {q : X n m h t r s} (hp : ∀ e, 0 < q.2 e) (z : Fin m → Fin (h+r) → ℂ)
include hp in
theorem scalar_multiple (l : List (Fin m)) :
    ∃ c : ℂ, (l.map fun e => edge D G E h t r s e (z e)).prod q =
      c • ((l.flatMap (vectors D G E q)).map (ExteriorAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons e l ih =>
    obtain ⟨c,hc⟩ := ih
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,hc,List.flatMap_cons,List.map_append,
      List.prod_append,edge,vectors]
    by_cases he : e ∈ E
    · rw [ite_eq_left he,ite_eq_left he,propagatorAlong_apply _ _ _ (p := q) (hp e),
        smul_mul_smul_comm]
      exact ⟨_,rfl⟩
    · rw [ite_eq_right he,ite_eq_right he,propagatorAlong_apply _ _ _ (p := q) (hp e),
        smul_mul_smul_comm]
      exact ⟨_,rfl⟩

include hp in
theorem dimension (hn : product D G E h t r s z q ≠ 0)
    {l : List (Fin m)} (hl : l.Sublist (List.finRange m))
    (W : Submodule ℂ (Dir D m h t r s → ℂ))
    (hw : ∀ e ∈ l, ∀ v ∈ vecsAlong (frame D m h t r s) (G.edgeMap e) q, v ∈ W) :
    (h+t)*l.length + (r+s)*(l.filter fun e => e ∉ E).length ≤ Module.finrank ℂ W := by
  obtain ⟨c,hc⟩ := scalar_multiple D G E hp z (List.finRange m)
  have hsub : (l.flatMap (vectors D G E q)).Sublist
      ((List.finRange m).flatMap (vectors D G E q)) := by
    rw [List.flatMap_def,List.flatMap_def]
    exact (hl.map _).flatten
  by_contra! hd
  apply hn
  rw [product,List.ofFn_eq_map,hc,Grassmann.prod_map_ι_eq_zero_of_sublist hsub W _ (by
    rw [length]; exact hd),smul_zero]
  intro v hv
  obtain ⟨e,he,he'⟩ := List.mem_flatMap.mp hv
  exact hw e he v (vectors_sub D G E q e he')

def tau (S : Finset (Fin n)) (h t r s : ℕ) : ℤ :=
  Defect.tau D G S h t r s + ((r : ℤ)+s) * (G.edgeSet S ∩ E).card

theorem bulk_count (l : List (Fin m)) (hl : l.Nodup) :
    (l.filter fun e => e ∉ E).length + (l.toFinset ∩ E).card = l.length := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  have he : (l.filter fun e => e ∉ E).toFinset = l.toFinset \ E := by ext; simp
  rw [he,Finset.card_sdiff_add_card_inter,List.toFinset_card_of_nodup hl]

include hp in
theorem sparse (hq : On D q) (hn : product D G E h t r s z q ≠ 0)
    (S : Finset (Fin n)) (hs : 0 < (G.edgeList S).length) : 0 ≤ tau D G E S h t r s := by
  obtain ⟨W,hw,hd⟩ := rank_bound D G S hq hs (fun e _ => hp e)
  have hb := dimension D G E hp z hn (l := G.edgeList S) List.filter_sublist W hw
  have he := bulk_count E (G.edgeList S) ((List.nodup_finRange m).filter _)
  obtain ⟨e,he'⟩ := List.exists_mem_of_length_pos hs
  have hv : 1 ≤ S.card := Finset.card_pos.mpr ⟨G.src e,((G.mem_edgeList S e).mp he').1⟩
  rw [tau,Defect.tau,Graph.tau,Graph.edgeSet]
  zify [hv] at hd hb he ⊢
  nlinarith

end HTProof.Graph.Defect.Intrinsic
end
