module

public import HTProof.Universal.DefectSupport

/-!
# A partition of the vertices for the ranks of two graphs

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bounds for small Schwinger
times contain the ranks `rk` of the first `N` edges, in an order `σ`, in two graphs: in the graph
`G` for the directions along the defect, and in the graph `pinned D G ho` with the vertices on the
defect identified for the normal directions. The theorem `partition` gives a map `a` of the vertices
with `a (a v) = a v`. This is a partition of the vertices with a representative `a v` in every
class, such that

* the ends of each of the first `N` edges lie in the same class;
* the representative of a vertex on the defect lies on the defect;
* the number of the vertices which are not representatives is at most the rank in `G`;
* the number of such vertices in the bulk is at most the rank in `pinned D G ho`.

Two vertices are in the same class if in both graphs their difference is a linear combination of the
first `N` edges (`incidenceSpace`). In each class a vertex on the defect is chosen, if there is one
(`representatives`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical

variable {n m p : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- The subspace of `ℂ^(p+1)` spanned by the differences of the basis vectors of the two ends, for
those of the first `N` edges which belong to the spanning forest `A.tree`. By `inc_mem` it contains
the differences for all the first `N` edges. -/
def incidenceSpace (A : Graph (p+1) m) (N : ℕ) :=
  Submodule.span ℂ (Set.range fun i : Forest A N =>
    (Pi.single (A.src i) 1 - Pi.single (A.tgt i) 1 : Fin (p+1) → ℂ))

/-- The difference of the basis vectors of the two ends of each of the first `N` edges lies in
`incidenceSpace A N`. -/
theorem inc_mem (A : Graph (p+1) m) (N : ℕ) (e : Fin m) (he : e.val < N) :
    (Pi.single (A.src e) 1 - Pi.single (A.tgt e) 1 : Fin (p+1) → ℂ) ∈ incidenceSpace A N :=
  tree_span A (fun i => Pi.single i 1) (incidenceSpace A N) N (fun j hj hn =>
    by unfold incidenceSpace; exact Submodule.subset_span ⟨⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩,rfl⟩) e he

/-- The vertices outside `D` which are not their own representatives. -/
def freeSet (a : Fin n → Fin n) (D : Finset (Fin n)) :=
  Finset.univ.filter (fun v => a v ≠ v ∧ v ∉ D)

/-- Let `i` map the vertices to those of the graph `A`, such that a vertex outside `D` is not
identified with another one. If every vertex differs from its representative by an element of
`incidenceSpace A N`, the number of the vertices in `freeSet a D` is at most the rank of the first
`N` edges. -/
theorem free_rank (A : Graph (p+1) m) (N : ℕ)
    (i : Fin n → Fin (p+1)) (hi : ∀ v ∉ D, ∀ w, i w = i v → w = v)
    (a : Fin n → Fin n) (ha : ∀ v, a (a v) = a v)
    (hw : ∀ v, (Pi.single (i v) 1 - Pi.single (i (a v)) 1 : Fin (p+1) → ℂ) ∈
      incidenceSpace A N) : (freeSet a D).card ≤ rk A N := by
  let f : ↥(freeSet a D) → incidenceSpace A N := fun v => ⟨_,hw v⟩
  have hlin : LinearIndependent ℂ f := by
    refine Fintype.linearIndependent_iff.mpr fun g hg v => ?_
    have hv := (Finset.mem_filter.mp v.prop).2
    let ev := (LinearMap.proj (i v.val) : (Fin (p+1) → ℂ) →ₗ[ℂ] ℂ).comp
      (incidenceSpace A N).subtype
    have h (w : ↥(freeSet a D)) : ev (f w) = if w = v then 1 else 0 := by
      have hn : i v.val ≠ i (a w) := by
        intro he
        have hh := hi v hv.2 (a w) he.symm
        exact hv.1 (by rw [← hh,ha])
      have he : i v.val = i w.val ↔ w = v :=
        ⟨fun h => Subtype.ext (hi v hv.2 w h.symm),fun h => h ▸ rfl⟩
      change (Pi.single (i w.val) 1 - Pi.single (i (a w)) 1 : Fin (p+1) → ℂ) (i v.val) = _
      simp only [Pi.sub_apply,Pi.single_apply,he,hn,↓reduceIte,sub_zero]
    have h' := congrArg ev hg
    simpa [map_sum,h] using h'
  have hh := hlin.fintype_card_le_finrank.trans
    (finrank_range_le_card (R := ℂ) (fun i : Forest A N =>
      (Pi.single (A.src i) 1 - Pi.single (A.tgt i) 1 : Fin (p+1) → ℂ)))
  simpa only [Forest,rk,Fintype.card_coe] using hh

/-- For every equivalence relation on the vertices there is a choice of representatives such that
the representative of a vertex in `D` lies in `D`. -/
theorem representatives (D : Finset (Fin n)) (R : Fin n → Fin n → Prop)
    (hr : Equivalence R) :
    ∃ a : Fin n → Fin n, (∀ v, R v (a v)) ∧ (∀ v, a (a v) = a v) ∧
      (∀ v ∈ D, a v ∈ D) ∧ (∀ v w, R v w → a v = a w) := by
  have hex (C : Finset (Fin n)) (hC : C.Nonempty) : ∃ v ∈ C, (C ∩ D).Nonempty → v ∈ D := by
    by_cases h : (C ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => (Finset.mem_inter.mp hv).2⟩
    · exact ⟨hC.choose,hC.choose_spec,fun hh => (h hh).elim⟩
  let C := fun v => Finset.univ.filter (R v)
  have hC (v) : (C v).Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.refl v⟩⟩
  let a := fun v => (hex (C v) (hC v)).choose
  have hR (v) : R v (a v) := (Finset.mem_filter.mp (hex (C v) (hC v)).choose_spec.1).2
  have he (v w) (h : R v w) : a v = a w := by
    have heq : C v = C w := by
      ext i
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hr.trans (hr.symm h),hr.trans h⟩
    unfold a
    simp only [heq]
  refine ⟨a,hR,fun v => (he _ _ (hR v)).symm,fun v hv => ?_,he⟩
  exact (hex (C v) (hC v)).choose_spec.2
    ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.refl v⟩,hv⟩⟩

/-- **The partition for the first `N` edges in the order `σ`**, given by the representatives `a v`.
The ends of these edges lie in the same class, and the representative of a vertex on the defect lies
on the defect. The number of the vertices which are not representatives is at most the rank of these
edges in `G`, and the number of such vertices in the bulk is at most their rank in
`pinned D G ho`. -/
theorem partition (ho : Off D G) (σ : Equiv.Perm (Fin m)) (N : ℕ) :
    ∃ a : Fin n → Fin n, (∀ v, a (a v) = a v) ∧ (∀ v ∈ D, a v ∈ D) ∧
      (∀ e : Fin m, e.val < N → a (G.src (σ e)) = a (G.tgt (σ e))) ∧
      (freeSet a ∅).card ≤ rk (G.lift.permEdges σ) N ∧
      (freeSet a D).card ≤ rk ((pinned D G ho).permEdges σ) N := by
  let A := G.lift.permEdges σ
  let B := (pinned D G ho).permEdges σ
  let x := fun v : Fin n => (Pi.single v.castSucc 1 : Fin (n+1) → ℂ)
  let y := fun v : Fin n => (Pi.single (collapse D v) 1 : Fin (Dᶜ.card+1) → ℂ)
  let R := fun v w => x v - x w ∈ incidenceSpace A N ∧ y v - y w ∈ incidenceSpace B N
  have hr : Equivalence R := by
    refine ⟨fun v => by simp [R],fun {v w} h => ?_,fun {v w u} h g => ?_⟩
    · simpa only [neg_sub] using And.intro ((incidenceSpace A N).neg_mem h.1)
        ((incidenceSpace B N).neg_mem h.2)
    · simpa only [sub_add_sub_cancel] using And.intro ((incidenceSpace A N).add_mem h.1 g.1)
        ((incidenceSpace B N).add_mem h.2 g.2)
  obtain ⟨a,ha,hfix,hd,he⟩ := representatives D R hr
  refine ⟨a,hfix,hd,fun e hn => he _ _ ⟨inc_mem A N e hn,inc_mem B N e hn⟩,
    free_rank A N Fin.castSucc (fun _ _ _ h => Fin.castSucc_injective _ h) a hfix
      (fun v => (ha v).1),
    free_rank B N (collapse D) ?_ a hfix (fun v => (ha v).2)⟩
  exact fun v hv w h => ((collapse_eq D).mp h).resolve_right (fun ht => hv ht.2)

end HTProof.Graph.Defect
end
