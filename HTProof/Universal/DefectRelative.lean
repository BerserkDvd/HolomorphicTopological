module

public import HTProof.Universal.DefectVanish
public import HTProof.Universal.DefectTestSplit

/-!
# Differentials which annihilate the product of the propagators if `τ = 0`

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a set of vertices of
a graph `Γ` with `τ(Γ[S]) = 0`, and let `e` be an edge in `S`, that is, with both ends in `S`.
Multiply the product of the restricted propagators by the differential `dt_e` of the Schwinger time
of `e`. The one-form `dt_e` and the one-forms in the propagators of the edges in `S` lie in the
space spanned by the differentials of the times of the edges in `S` and of the relative positions of
the vertices in `S`. Their number is at least the dimension of this space (`projected_rank`). So a
further one-form from this space annihilates the product (`relative_wedge`):

* `internal_time`: the differential of the time of an edge in `S`;
* `relative_pos`: the difference of the differentials of the positions of two vertices in `S`. So in
  a test form one can replace the one by the other.

The set `S` need not contain all vertices, and it need not contain a vertex on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (S : Finset (Fin n))

/-- The contraction with the Euler vector field is zero at the origin. -/
theorem euler_origin : euler (0 : X n m h t r s) = 0 := by
  have he (j : J n m h t r s) : eulerCoeff (0 : X n m h t r s) j = 0 := by
    unfold eulerCoeff
    split
    · split <;> simp
    · simp
  simp [euler,he]

/-- The dimension of the space spanned by the differentials of the times of the edges in `S` and of
the relative positions of the vertices in `S`, restricted to the defect, is at most
`(|S| - 1) d + |E(S)| - loss`. Here `d = h+r+t+s`, and the set `E(S)` consists of the edges in `S`.
If `k ≥ 1` vertices of `S` lie on the defect, `loss` is the number `(k-1) (r+s)` of their
independent relative normal coordinates, whose differentials are zero; for `k = 0` it is zero. -/
theorem projected_rank {v : Fin n} (hv : v ∈ S) (hd : (S ∩ D).Nonempty → v ∈ S ∩ D) :
    Module.finrank ℂ (LinearMap.range ((proj D m h t r s).comp
      (G.subspace S v).subtype)) + loss D S r s ≤
        (S.card-1)*((h+r)+(t+s)) + (G.edgeList S).length := by
  let P := (proj D m h t r s).comp (G.subspace S v).subtype
  have hk : loss D S r s ≤ Module.finrank ℂ (LinearMap.ker P) := by
    by_cases hx : (S ∩ D).Nonempty
    · have hq : On D (0 : X n m h t r s) := by simp [On]
      have he := kernel_bound D G S (hd hx) hq
      have hz : relative G S v (0 : X n m h t r s) =
          G.subspace (H := h+r) (T := t+s) S v := by
        rw [relative,euler_origin,LinearMap.ker_zero,inf_top_eq]
      rw [hz] at he
      exact he
    · simp [loss,Finset.not_nonempty_iff_eq_empty.mp hx]
  exact (Nat.add_le_add_left hk _).trans
    (P.finrank_range_add_finrank_ker.trans_le (G.finrank_subspace_le S hv))

variable {D G S} {q : X n m h t r s} (hp : ∀ i, 0 < q.2 i)
  (ht : tau D G S h t r s = 0) {e : Fin m} (he : e ∈ G.edgeList S)
  (z : Fin m → Fin (h+r) → ℂ)
include hp ht he

/-- Let `τ(Γ[S]) = 0`, and let `e` be an edge in `S`. Then every one-form in the differentials of
the relative positions of the vertices in `S` and of the times of the edges in `S` annihilates the
product of `dt_e` and the propagators. -/
theorem relative_wedge (a : J n m h t r s → ℂ)
    (ha : ∀ v, a ∈ G.subspace S v) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s a) *
      (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G h t r s z q) = 0 := by
  obtain ⟨v,hv,hd⟩ : ∃ v ∈ S, (S ∩ D).Nonempty → v ∈ S ∩ D := by
    by_cases hx : (S ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := hx
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => hv⟩
    · exact ⟨G.src e,((G.mem_edgeList S e).mp he).1,fun h => (hx h).elim⟩
  let W := LinearMap.range ((proj D m h t r s).comp (G.subspace S v).subtype)
  have hr := projected_rank (h := h) (t := t) (r := r) (s := s) D G S hv hd
  have hs : 1 ≤ S.card := Finset.card_pos.mpr ⟨v,hv⟩
  have hdim : Module.finrank ℂ W < ((h+r)+(t+s))*(G.edgeList S).length + 2 := by
    unfold W
    rw [tau,Graph.tau] at ht
    zify [hs] at hr ⊢
    push_cast at ht
    nlinarith
  let V := fun i => vecsAlong (frame D m h t r s) (G.edgeMap i) q
  have hw := (G.euler_subspace_at S hv (List.length_pos_of_mem he) q (fun i _ => hp i)).1
  have hvw (i) (hi : i ∈ G.edgeList S) (b) (hb : b ∈ V i) : b ∈ W := by
    unfold V at hb
    rw [vecs] at hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact ⟨⟨u,(hw i hi u hu).1⟩,rfl⟩
  have hsub : ((G.edgeList S).flatMap V).Sublist ((List.finRange m).flatMap V) := by
    rw [List.flatMap_def,List.flatMap_def]
    exact (List.Sublist.map V (show (G.edgeList S).Sublist _ from List.filter_sublist)).flatten
  have hz := prod_map_ι_eq_zero_of_sublist
    (List.Sublist.cons_cons (proj D m h t r s a)
      (List.Sublist.cons_cons (proj D m h t r s (timeVec e)) hsub)) W
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨a,ha v⟩,rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨timeVec e,G.timeVec_mem S v he⟩,rfl⟩
      obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
      exact hvw i hi _ hb)
    (by simp [V,List.length_flatMap,vecsAlong_length,mul_comm]; omega)
  rw [product,List.ofFn_eq_map,prod_propagatorAlong_apply _ (fun i => G.edgeMap i) z _
    (fun i _ => hp i),mul_smul_comm,mul_smul_comm]
  simp only [List.map_cons,List.prod_cons] at hz
  rw [hz,smul_zero]

/-- If `τ(Γ[S]) = 0` and `e` is an edge in `S`, the differential of the time of every edge in `S`
annihilates the product of `dt_e` and the propagators. -/
theorem internal_time {j : Fin m} (hj : j ∈ G.edgeList S) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec j)) *
      (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G h t r s z q) = 0 :=
  relative_wedge hp ht he z _ fun v => G.timeVec_mem S v hj

/-- If `τ(Γ[S]) = 0` and `e` is an edge in `S`, the differentials of the positions of two vertices
in `S` have the same product with `dt_e` and the propagators. -/
theorem relative_pos {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    pullForm D m h t r s (θ (toLex (i,a))) *
        (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G h t r s z q) =
      pullForm D m h t r s (θ (toLex (j,a))) *
        (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G h t r s z q) := by
  have hz := relative_wedge hp ht he z _ fun v => G.posVec_sub_mem S v hi hj a
  rw [map_sub,map_sub,sub_mul,sub_eq_zero] at hz
  simp only [pullForm,AlgHom.comp_apply,posEmbed_θ]
  simp only [θ,ExteriorAlgebra.map_apply_ι]
  exact hz

end HTProof.Graph.Defect
end
