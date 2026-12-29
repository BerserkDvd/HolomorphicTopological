module

public import HTProof.Universal.ParametrixSlabJets

/-!
# The propagator as an integral over the time of the edge

Layer U, for statement D8 of `SPEC.md`, section 7, for the amplitudes of graphs with the propagators
`P_ε^L` of section 3.2. For one edge the pullback of the form `p_t`, with holomorphic derivatives
along a word, is integrated over the time between two positive scales. The result is the pullback of
the derivatives of `P_ε^L` (`Graph.jetPull_slab_integral`). A word in the shifts of a graph is
divided into the words of its edges (`Graph.edgeWord`, `Graph.zFactor_edgeWord`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open Grassmann GraphDir
open scoped Classical

variable {n m H T k : ℕ} (G : Graph n m)

/-- The directions of the letters in the word `q` which belong to the edge `e`, in their order. -/
def edgeWord (q : Fin k → Fin m × Fin H) (e : Fin m) : List (Fin H) :=
  ((List.finRange k).filter fun i => (q i).1 == e).map fun i => (q i).2

/-- The function `heatWordFactor` for the word of the edge `e` is the product of the functions
`-ȳ_a/t` over the letters of `q` which belong to `e`. -/
theorem heatWordFactor_edgeWord (q : Fin k → Fin m × Fin H) (e : Fin m)
    (t : ℝ) (y : Space H T) :
    heatWordFactor (edgeWord q e) t y =
      ∏ i ∈ Finset.univ.filter (fun i => (q i).1 = e), -yCoord (q i).2 (y,t) := by
  unfold heatWordFactor edgeWord
  rw [List.map_map,← List.prod_toFinset _ ((List.nodup_finRange k).filter _)]
  congr 1
  ext i
  simp

/-- The factor `zFactor` of a word in the shifts is the product over the edges of the factors
`heatWordFactor` of their words. -/
theorem zFactor_edgeWord (q : Fin k → Fin m × Fin H) (x : Fin n → Space H T)
    (t : Fin m → ℝ) :
    G.lift.zFactor q (x,t) =
      ∏ e, heatWordFactor (edgeWord q e) (t e) (x (G.src e) - x (G.tgt e)) := by
  simp only [heatWordFactor_edgeWord,zFactor,lift_anchoredEdgeMap]
  change (∏ i, -yCoord (q i).2 (x (G.src (q i).1) - x (G.tgt (q i).1),t (q i).1)) = _
  rw [← Finset.prod_fiberwise Finset.univ (fun i : Fin k => (q i).1)
    (fun i => -yCoord (q i).2 (x (G.src (q i).1) - x (G.tgt (q i).1),t (q i).1))]
  refine Finset.prod_congr rfl fun e _ => ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

end HTProof.Graph

set_option maxHeartbeats 1000000

namespace HTProof.Graph

open Grassmann GraphDir MeasureTheory Filter Topology Set
open scoped Classical

variable {n m H T : ℕ} (G : Graph n m)

/-- The pullback along an edge of the derivatives of `p_t` is integrable over the times between
`ε > 0` and `L`. -/
theorem jetPull_heat_time_integrable (e : Fin m) (w : List (Fin H)) (ε L : ℝ)
    (hε : 0 < ε) (I : Finset (PosDir n H T)) (x : Space H T) :
    IntegrableOn (fun t => Grassmann.coeff I (G.jetPull e w (fun y => propagatorP (y,t)) x))
      (Icc ε L) := by
  have he : ∀ t, Grassmann.coeff I (G.jetPull e w (fun y => propagatorP (y,t)) x) =
      ∑ J : Finset (Dir H T), Grassmann.coeff I (G.parametrixPull e (monomial J)) *
        holWord w (fun y => Form.coeff J propagatorP (y,t)) x := by
    intro t
    exact congrFun (G.jetPull_coeff e w (fun y => propagatorP (y,t)) I) x
  simp_rw [he]
  exact integrable_finsetSum _ fun J _ => (holWord_heat_integrable w ε L hε J x).const_mul _

/-- **The integral over the time of the edge** of the derivatives of `p_t` along a word is the
pullback of the derivatives of `P_ε^L`. -/
theorem jetPull_slab_integral (e : Fin m) (w : List (Fin H)) (ε L : ℝ)
    (hε : 0 < ε) (x : Space H T) :
    Grassmann.integral (volume.restrict (Icc ε L))
      (fun t => G.jetPull e w (fun y => propagatorP (y,t)) x) =
        G.jetPull e w (slabPropagator ε L) x := by
  refine Grassmann.monomial.ext_elem fun I => ?_
  change Grassmann.coeff I (Grassmann.integral (volume.restrict (Icc ε L))
      (fun t => G.jetPull e w (fun y => propagatorP (y,t)) x)) =
    Form.coeff I (G.jetPull e w (slabPropagator ε L)) x
  rw [coeff_integral,G.jetPull_slab_coeff e w ε L hε I x]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    congrArg (Grassmann.coeff I) (G.jetPull_heat e w t (hε.trans_le ht.1) x)

end HTProof.Graph

end
