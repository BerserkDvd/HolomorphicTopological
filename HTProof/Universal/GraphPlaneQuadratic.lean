module

public import HTProof.Universal.GraphPlanePair

/-!
# The quadratic relation as a sum of integrals of products

Layer U, statement U7. Each integrand is the explicit signed product
of two plane-wave coefficients, the inner one evaluated at the
momentum shifted by the quotient currents. Identification of these
integrals with the action of the polynomial weight on the quotient
weight is a separate step.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory BoxTrace

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem integrableOn_lamanPair (hg : G.Connected) (hd : 0 < H + T)
    {C : Finset (Fin (n + 1))} (hC : C ∈ G.properLamanSets H T)
    (hq : (G.contract C).Laman H T) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    {i e : Fin (m + 1)} (hi : i ∉ G.edgeSet C) (he : e ∈ G.edgeSet C) :
    IntegrableOn (G.lamanPair C T lam z q i e) (cube _ 1) := by
  have hb := G.contract_mem_blocks hg hd hC hq.2
  exact G.integrableOn_corner_limit hg hd ((G.mem_properBlocks _).mp hb).2
    lam z q hi ⟨e,he⟩
    (G.cornerLimits_lamanPair C hg hd hC lam z q i (Finset.mem_compl.mpr hi) e he)

/-- The sum of the signed products integrated over all marked cubes is
zero. There are no assumptions about limits, integrability or traces. -/
theorem quadratic_integral (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (ht : G.tau H T Finset.univ = 1) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    ∑ C ∈ G.maximalLamanSets H T, ∑ i ∈ (G.edgeSet C)ᶜ, ∑ e ∈ G.edgeSet C,
      ∫ u in cube _ 1, G.lamanPair C T lam z q i e u = 0 :=
  G.quadratic_of_pointwise hg hs hd ht lam z q (fun C => G.lamanPair C T lam z q)
    (fun C hC _ => G.cornerLimits_lamanPair C hg hd hC lam z q)

end HTProof.Graph
