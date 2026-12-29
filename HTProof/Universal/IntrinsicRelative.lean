module

public import HTProof.Universal.DefectRelative
public import HTProof.Universal.IntrinsicVanish

/-!
# Products with the differentials of a tight subgraph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `τ(Γ[S]) = 0`, and let `e` be an edge between vertices in `S`. The form `dt_e` times the product
of the propagators contains the one-forms of all edges between vertices in `S`. By counting there
are at least as many of them, with `dt_e`, as independent differentials of the relative positions of
the vertices in `S` and of the Schwinger times of these edges. So the product with a further
differential of this kind is zero (`relative_wedge`).

* `internal_time`: the product with the differential of the time of an edge between vertices in `S`
  is zero.
* `relative_pos`: the products with the differentials of the same coordinate of two vertices in `S`
  are equal. So the differentials of a test form at these vertices can be identified.

The set `S` can be a proper subset of the vertices, and it can contain vertices on the defect or
not.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} {D S : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
  {q : X n m h t r s} (hp : ∀ i, 0 < q.2 i)
  (ht : tau D G E S h t r s = 0) {e : Fin m} (he : e ∈ G.edgeList S)
  (z : Fin m → Fin (h+r) → ℂ)
include hp ht he

/-- **The product with a relative differential is zero.** If `τ(Γ[S]) = 0`, then `dt_e` times the
product of the propagators is annihilated by every linear combination `a` of the differentials of
the relative positions in `S` and of the times of the edges between vertices in `S`. -/
theorem relative_wedge (a : J n m h t r s → ℂ)
    (ha : ∀ v, a ∈ G.subspace S v) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s a) *
      (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G E h t r s z q) = 0 := by
  obtain ⟨v,hv,hd⟩ : ∃ v ∈ S, (S ∩ D).Nonempty → v ∈ S ∩ D := by
    by_cases hx : (S ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := hx
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => hv⟩
    · exact ⟨G.src e,((G.mem_edgeList S e).mp he).1,fun h => (hx h).elim⟩
  let W := LinearMap.range ((proj D m h t r s).comp (G.subspace S v).subtype)
  have hr := projected_rank (h := h) (t := t) (r := r) (s := s) D G S hv hd
  have hs : 1 ≤ S.card := Finset.card_pos.mpr ⟨v,hv⟩
  have hdim : Module.finrank ℂ W < (h+t)*(G.edgeList S).length +
      (r+s)*((G.edgeList S).filter fun i => i ∉ E).length + 2 := by
    unfold W
    have hb := bulk_count E (G.edgeList S) ((List.nodup_finRange m).filter _)
    rw [tau,Defect.tau,Graph.tau,Graph.edgeSet] at ht
    zify [hs] at hr hb ⊢
    push_cast at ht
    nlinarith
  let V := vectors D G E q
  have hw := (G.euler_subspace_at S hv (List.length_pos_of_mem he) q (fun i _ => hp i)).1
  have hvw (i) (hi : i ∈ G.edgeList S) (b) (hb : b ∈ V i) : b ∈ W := by
    have hb := vectors_sub D G E q i hb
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
    (by simp only [V,List.length_cons,length]; omega)
  obtain ⟨c,hc⟩ := scalar_multiple D G E hp z (List.finRange m)
  rw [product,List.ofFn_eq_map,hc,mul_smul_comm,mul_smul_comm]
  simp only [List.map_cons,List.prod_cons] at hz
  rw [hz,smul_zero]

/-- If `τ(Γ[S]) = 0`, then `dt_j` times `dt_e` times the product of the propagators is zero for two
edges `j` and `e` between vertices in `S`. -/
theorem internal_time {j : Fin m} (hj : j ∈ G.edgeList S) :
    ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec j)) *
      (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G E h t r s z q) = 0 :=
  relative_wedge hp ht he z _ fun v => G.timeVec_mem S v hj

/-- If `τ(Γ[S]) = 0`, the differentials of the same coordinate of two vertices `i` and `j` in `S`
have the same product with `dt_e` times the product of the propagators. -/
theorem relative_pos {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (a : Fin (h+r) ⊕ₗ Fin (t+s)) :
    pullForm D m h t r s (θ (toLex (i,a))) *
        (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G E h t r s z q) =
      pullForm D m h t r s (θ (toLex (j,a))) *
        (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * product D G E h t r s z q) := by
  have hz := relative_wedge hp ht he z _ fun v => G.posVec_sub_mem S v hi hj a
  rw [map_sub,map_sub,sub_mul,sub_eq_zero] at hz
  simp only [pullForm,AlgHom.comp_apply,posEmbed_θ]
  simp only [θ,ExteriorAlgebra.map_apply_ι]
  exact hz

end HTProof.Graph.Defect.Intrinsic
end
