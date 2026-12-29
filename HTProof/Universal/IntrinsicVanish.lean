module

public import HTProof.Universal.IntrinsicEdges
public import HTProof.Universal.DefectSupport

/-!
# The product of the propagators vanishes if `τ(Γ[S]) < 0`

Layer U, for statement U3 of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

For a set `S` of vertices, with the vertices in `D` on the defect and the defect edges `E`, the
number `tau D G E S h t r s` is the exponent `τ(Γ[S])` of section 7 of `SPEC.md`. If no vertex in
`S` is on the defect, it is that of section 3.1.

The product of the propagators is a multiple of the product of the one-forms of the edges
(`scalar_multiple`). These are the one-forms in all directions for a bulk edge and those along the
defect for a defect edge, restricted to the configurations with the vertices in `D` on the defect
(`vectors`). If the product is not zero, the one-forms of any set of edges are linearly independent,
and their number is at most the dimension of every space which contains them (`dimension`). For the
edges between vertices in `S` such a space is spanned by the differentials of the relative positions
and of the Schwinger times. All one-forms vanish on the Euler vector field, which makes the space
smaller by one dimension. This gives `τ(Γ[S]) ≥ 0`, if `Γ[S]` has an edge (`sparse`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
variable (E : Finset (Fin m))

/-- The one-forms in the propagator of the edge `e` at the point `q`, restricted to the
configurations with the vertices in `D` on the defect: those along the defect for a defect edge, and
those in all directions for a bulk edge. -/
def vectors (q : X n m h t r s) (e : Fin m) :=
  if e ∈ E then vecsAlong (frame D m h t r s) ((along h t r s).comp (G.edgeMap e)) q
  else vecsAlong (frame D m h t r s) (G.edgeMap e) q

/-- The one-forms of an edge are among those of a bulk edge with the same ends. -/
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

/-- The number of the one-forms of a list of edges: `h+t` for every edge, and `r+s` more for every
bulk edge. -/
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
/-- At a point with positive times the product of the propagators of a list of edges is a multiple
of the product of their one-forms. -/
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
/-- If the product of the propagators is not zero at a point, the number of the one-forms of a set
of edges is at most the dimension of every space `W` which contains the one-forms in all directions
of the bulk for these edges. -/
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

/-- **The exponent `τ(Γ[S])`** of section 7 of `SPEC.md` for a set `S` of vertices, with the
vertices in `D` on the defect and the defect edges `E`. In `Defect.tau` all edges count as bulk
edges. A defect edge adds the codimension `r+s`. -/
def tau (S : Finset (Fin n)) (h t r s : ℕ) : ℤ :=
  Defect.tau D G S h t r s + ((r : ℤ)+s) * (G.edgeSet S ∩ E).card

/-- In a list of different edges, the number of those outside `E` plus the number of those in `E` is
the length of the list. -/
theorem bulk_count (l : List (Fin m)) (hl : l.Nodup) :
    (l.filter fun e => e ∉ E).length + (l.toFinset ∩ E).card = l.length := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  have he : (l.filter fun e => e ∉ E).toFinset = l.toFinset \ E := by ext; simp
  rw [he,Finset.card_sdiff_add_card_inter,List.toFinset_card_of_nodup hl]

include hp in
/-- **Statement U3.** If the product of the propagators is not zero at some point with positive
times and with the vertices in `D` on the defect, then `τ(Γ[S]) ≥ 0` for every set `S` of vertices
such that `Γ[S]` has an edge. -/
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
