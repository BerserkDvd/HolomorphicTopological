module

public import HTProof.Universal.DefectPartition
public import HTProof.Universal.IntrinsicRank

/-!
# Classes of vertices for the first edges in an order

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Consider the first `N` edges in an order `σ` of all edges, and let `K` of them be bulk edges, the
first ones in an order `ρ` of the bulk edges (`Prefix`). The theorem `partition` divides the
vertices into classes, such that the two ends of each of these `N` edges are in the same class. It
also chooses a representative of each class, which is on the defect if the class has a vertex on the
defect.

The number of the vertices which are not representatives is at most the rank of the `N` edges in the
tangential directions. The number of those which moreover are in the bulk is at most the rank of the
`K` bulk edges in the normal directions, where the vertices on the defect are contracted to one
vertex. In `IntrinsicCritical.lean` these bounds are used to compare the inequality `Rank` with the
exponents `τ` of the classes.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m : ℕ} {D : Finset (Fin n)} {G : Graph n m}

/-- **Classes of vertices for the first `N` edges.** The map `a` sends every vertex to a
representative of its class, and a vertex on the defect to one on the defect. The two ends of each
of the first `N` edges have the same representative. The number of the vertices which are not
representatives is at most the rank of these edges in the tangential directions, and the number of
those among them which are not on the defect is at most the rank of the bulk edges among them in the
normal directions. -/
theorem partition (σ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin (G.edgeSet D)ᶜ.card))
    {N K : ℕ} (hf : Prefix (clocks D G) σ ρ N K) :
    ∃ a : Fin n → Fin n, (∀ v, a (a v) = a v) ∧ (∀ v ∈ D, a v ∈ D) ∧
      (∀ e : Fin m, e.val < N → a (G.src (σ e)) = a (G.tgt (σ e))) ∧
      (freeSet a ∅).card ≤ rk (G.lift.permEdges σ) N ∧
      (freeSet a D).card ≤ rk ((G.contract D).permEdges ρ) K := by
  let A := G.lift.permEdges σ
  let B := (G.contract D).permEdges ρ
  let x := fun v : Fin n => (Pi.single v.castSucc 1 : Fin (n+1) → ℂ)
  let y := fun v : Fin n => (Pi.single (collapse D v) 1 : Fin (Dᶜ.card+1) → ℂ)
  let R := fun v w => x v - x w ∈ incidenceSpace A N ∧ y v - y w ∈ incidenceSpace B K
  have hr : Equivalence R := by
    refine ⟨fun v => by simp [R],fun {v w} h => ?_,fun {v w u} h g => ?_⟩
    · simpa only [neg_sub] using And.intro ((incidenceSpace A N).neg_mem h.1)
        ((incidenceSpace B K).neg_mem h.2)
    · simpa only [sub_add_sub_cancel] using And.intro ((incidenceSpace A N).add_mem h.1 g.1)
        ((incidenceSpace B K).add_mem h.2 g.2)
  obtain ⟨a,ha,hfix,hd,he⟩ := representatives D R hr
  refine ⟨a,hfix,hd,fun e hn => he _ _ ⟨inc_mem A N e hn,?_⟩,
    free_rank A N Fin.castSucc (fun _ _ _ h => Fin.castSucc_injective _ h) a hfix
      (fun v => (ha v).1),
    free_rank B K (collapse D) ?_ a hfix (fun v => (ha v).2)⟩
  · by_cases h : σ e ∈ G.edgeSet D
    · obtain ⟨hs,ht⟩ := (G.mem_edgeSet _ _).mp h
      simp [y,(collapse_last D _).mpr hs,(collapse_last D _).mpr ht]
    obtain ⟨i,hi⟩ := (ρ.trans (G.outerEdge D).toEquiv).surjective ⟨σ e,Finset.mem_compl.mpr h⟩
    have hj : clocks D G (ρ i) = σ e := congrArg Subtype.val hi
    rw [← hj]
    exact inc_mem B K i ((hf i).mp (by rw [hj,σ.symm_apply_apply]; exact hn))
  exact fun v hv w h => ((collapse_eq D).mp h).resolve_right (fun ht => hv ht.2)

end HTProof.Graph.Defect.Intrinsic
end
