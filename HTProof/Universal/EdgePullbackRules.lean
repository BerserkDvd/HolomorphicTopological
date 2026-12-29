module

public import HTProof.Universal.ParametrixEdgeHeat

/-!
# Pull-back of forms to an edge

Layer U, for statement U8 of `SPEC.md`, sections 3 and 7. The pull-back of forms along the
difference of the positions of the two ends of an edge maps the differential `dx_i` to the
difference of the differentials for the first and for the second vertex of the edge
(`Graph.parametrixPull_endpoints`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann Filter Topology
open scoped Classical

variable {H T : ℕ}

namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- The pull-back of a differential, as a sum over all vertices. -/
theorem parametrixPull_spaceGen (e : Fin m) (i : Fin H ⊕ₗ Fin T) :
    G.parametrixPull e (θ (Sum.inlₗ i)) =
      ∑ v : Fin n, (G.lift.incidence e v : ℂ) • θ (toLex (v,i) : PosDir n H T) := by
  obtain ⟨i,rfl⟩ := toLex.surjective i
  cases i with
  | inl a => simpa only [radialGen,Dir.bar,Sum.inlₗ] using
      G.parametrixPull_radialGen e (Sum.inl a : Fin H ⊕ Fin T)
  | inr a => simpa only [radialGen,Dir.real,Sum.inlₗ] using
      G.parametrixPull_radialGen e (Sum.inr a : Fin H ⊕ Fin T)

end Graph

end HTProof

namespace HTProof

open Filter Topology Grassmann MeasureTheory
open scoped Classical

variable {H T : ℕ}

namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- **The pull-back of `dx_i` along an edge** is the differential for its first vertex minus the one
for its second vertex. -/
theorem parametrixPull_endpoints (e : Fin m) (i : Fin H ⊕ₗ Fin T) :
    G.parametrixPull e (θ (Sum.inlₗ i)) =
      θ (toLex (G.src e,i) : PosDir n H T) - θ (toLex (G.tgt e,i)) := by
  rw [G.parametrixPull_spaceGen]
  simp only [incidence,lift,Fin.castSucc_inj]
  simp_rw [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib,
    apply_ite (fun z : ℝ => (z : ℂ)),Complex.ofReal_one,Complex.ofReal_zero,
    ite_smul,one_smul,zero_smul]
  simp [eq_comm]

end Graph

end HTProof

end
