module

public import HTProof.Universal.DefectPartition
public import HTProof.Universal.IntrinsicRank

/-!
# Incidence classes with intrinsic clocks

Section 7, U8(d). An early confined edge gives zero normal incidence.
Every other early edge has an early clock in the contracted graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m : ℕ} {D : Finset (Fin n)} {G : Graph n m}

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
