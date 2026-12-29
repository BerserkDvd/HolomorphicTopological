module

public import HTProof.Universal.IntrinsicContract
public import HTProof.Universal.IntrinsicOrientation
public import HTProof.Universal.IntrinsicShufflePhase

/-!
# A sign for each graph which simplifies the signs of the subgraphs

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The sign `insertionOrientation` of the contribution of a set `C` of vertices contains the
interchange of all propagators in `C` with all propagators and time differentials outside `C`. If
all propagators have the same degree, this interchange gives no sign, but the propagators of bulk
edges and of defect edges have different degrees.

Let `wickPhase` be the sign `(-1)^phaseCount` for the list `degrees` of the degrees of the
propagators of a graph. If the integral of every graph is multiplied by this sign, the sign of the
contribution of `C` becomes a product of two signs (`wick_orientation`). One is that for separating
the positions of the vertices in `C` from the others (`positionInv`). The other one, `wickShuffle`,
is that for separating the edges in `C` from the others, where each edge counts with the degree of
its propagator at a fixed Schwinger time.

If all edges have the same degree, `wickPhase` is one (`uniform_phase`). The edges of the induced
and of the contracted graph have the same degrees as in the graph itself (`inner_degrees`,
`outer_degrees`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (C : Finset (Fin n))

/-- The list of the degrees of the propagators of all edges, in the order of the edges. -/
def degrees (h t r s : ℕ) := (List.finRange m).map (edgeDegree E h t r s)

/-- The sign `(-1)^phaseCount` for the list of the degrees of the propagators of a graph. -/
def wickPhase (h t r s : ℕ) : ℂ :=
  (-1)^phaseCount (degrees E h t r s)

/-- The square of the sign `wickPhase` is one. -/
theorem wickPhase_sq : wickPhase E h t r s * wickPhase E h t r s = 1 := by
  rw [wickPhase,← mul_pow,neg_mul_neg,one_mul,one_pow]

/-- If the propagators of all edges have the same degree, the sign `wickPhase` is one. -/
theorem uniform_phase {d : ℕ} (he : ∀ i, edgeDegree E h t r s i = d) :
    wickPhase E h t r s = 1 := by
  unfold wickPhase degrees
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,phaseCount,pow_add,ih,mul_one,he]
    have hs : (l.map (edgeDegree E h t r s)).sum = d*l.length := by
      clear ih
      induction l with
      | nil => simp
      | cons i l hi => rw [List.map_cons,List.sum_cons,he,hi,List.length_cons,mul_add,mul_one,add_comm]
    rw [hs,List.length_map,show d*(d*l.length+l.length) = (d+1)*d*l.length by ring]
    exact ((show Even ((d+1)*d) by simpa using Nat.even_mul_pred_self (d+1)).mul_right _).neg_one_pow

/-- The sum of the degrees of the propagators: `h+t` for every edge, and `r+s` more for every bulk
edge. -/
theorem sum_degrees :
    (degrees E h t r s).sum = (h+t)*m + (r+s)*Eᶜ.card := by
  have he (i) : edgeDegree E h t r s i = h+t + if i ∈ Eᶜ then r+s else 0 := by
    by_cases hi : i ∈ E <;> simp [edgeDegree,hi]; omega
  unfold degrees
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring

/-- The degrees of the edges in `C` are those of the edges of the induced graph, in their order. -/
theorem inner_degrees :
    (((List.finRange m).filter fun i => i ∈ G.edgeSet C).map (edgeDegree E h t r s)) =
      degrees (innerSpecies G E C) h t r s := by
  rw [sorted_filter,List.map_map,degrees]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_def,edgeDegree,innerSpecies,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- The degrees of the edges outside `C` are those of the edges of the contracted graph, in their
order. -/
theorem outer_degrees :
    ((spectatorsList G C).map (edgeDegree E h t r s)) = degrees (outerSpecies G E C) h t r s := by
  rw [spectatorsList,filter_bulk,List.map_map,degrees]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_def,edgeDegree,outerSpecies,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- The sign for moving the edges in `C` in front of the others, where each edge counts with the
degree of its propagator at a fixed time, that is, the degree of `𝒫_e` minus one. -/
def wickShuffle (h t r s : ℕ) : ℂ :=
  (-1)^crossings (G.edgeSet C) (reduced (edgeDegree E h t r s)) (List.finRange m)

/-- **The sign of the contribution of `C` after the multiplication by `wickPhase`.** The sign of the
graph times `insertionOrientation` is the product of the signs `wickPhase` of the induced and of the
contracted graph, of the sign for separating the positions, and of `wickShuffle`. -/
theorem wick_orientation :
    wickPhase E h t r s * insertionOrientation D G E C h t r s =
      wickPhase (innerSpecies G E C) h t r s * wickPhase (outerSpecies G E C) h t r s *
        (-1 : ℂ)^positionInv D Cᶜ h t r s * wickShuffle G E C h t r s := by
  have hc : invCount (fun e => e ∈ G.edgeSet C) (List.finRange m) =
      Graph.crossings (G.edgeSet C) (G.edgeSet C)ᶜ := by
    have hu : (List.finRange m).toFinset = Finset.univ := by ext; simp
    have hf : Finset.univ.filter (fun i => i ∉ G.edgeSet C) = (G.edgeSet C)ᶜ := by ext; simp
    rw [invCount_ordered _ _ (List.sortedLT_finRange _).pairwise,hu,hf,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  have hl : (spectatorsList G C).length = (G.edgeSet C)ᶜ.card := by
    rw [spectatorsList,filter_bulk,List.length_map,List.length_finRange]
  have he := phase_shuffle (G.edgeSet C) (edgeDegree E h t r s) (List.finRange m)
  dsimp only at he
  rw [hc,inner_degrees,← spectatorsList,hl,sum_degrees,← wedgeDegree,outer_degrees] at he
  simp only [pow_add] at he
  simp only [wickPhase,insertionOrientation,wickShuffle,pow_add,innerDegree]
  calc
    _ = ((-1 : ℂ)^phaseCount (degrees E h t r s) *
        (-1)^crossings (G.edgeSet C) (edgeDegree E h t r s) (List.finRange m) *
        (-1)^Graph.crossings (G.edgeSet C) (G.edgeSet C)ᶜ *
        (-1)^(((h+t)*(G.edgeSet C).card+(r+s)*(innerSpecies G E C)ᶜ.card) *
          (wedgeDegree G E C h t r s+(G.edgeSet C)ᶜ.card))) *
          (-1)^positionInv D Cᶜ h t r s := by ring
    _ = _ := by rw [← degrees] at he; rw [he]; ring

end HTProof.Graph.Defect.Intrinsic
end
