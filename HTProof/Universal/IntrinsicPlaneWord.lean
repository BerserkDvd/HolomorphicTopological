module

public import HTProof.Universal.GraphPositionCurrent
public import HTProof.Universal.IntrinsicPlaneAction
public import HTProof.Universal.IntrinsicPureLimit

/-!
# Tangential derivatives in the shifts

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

A word of derivatives in the shifts either consists of tangential derivatives or contains a normal
derivative (`plane_or_normal`). If the vertices in `D` are on the defect, the factors of a word of
tangential derivatives depend only on the tangential positions and the Schwinger times
(`plane_zFactor`). A normal derivative of a defect edge gives zero. So for a graph with all vertices
and edges on the defect only the words of the first kind matter.

`tight_scalar`: for a connected graph with `τ(Γ) = 0` and a vertex `v` on the defect, the limit
`localValue` of the boundary terms depends only on the scalar part `Probe.scalar` of the test form.
This is the coefficient of the volume form of the defect, after the differentials of the positions
of all vertices are identified. The dimension and the codimension of the defect are positive.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n m h t r s k : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {E : Finset (Fin m)} {v : Fin n}

/-- On the configurations with the vertices in `D` on the defect, the product of the factors of a
word of tangential derivatives is that of the same word for the tangential positions in
`ℂ^h × ℝ^t`. -/
theorem plane_zFactor (D : Finset (Fin n)) (G : Graph n m)
    (w : List (Fin m × Fin h)) (z : Points D h t r s m) :
    G.lift.zFactor (w.map (extendIndex r)).get (ambient D z) =
      G.lift.zFactor w.get (z.1.1,z.2) := by
  rw [zFactor_list,zFactor_list,List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simpa only [Function.comp_apply,extendIndex,lift_anchoredEdgeMap] using congrArg Neg.neg (shift_left D G i.1 i.2 z)

/-- A word of derivatives in the shifts comes from a word of tangential derivatives, or it contains
a normal derivative. -/
theorem plane_or_normal (q : List (Fin m × Fin (h+r))) :
    (∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q) ∨
      ∃ e j, (e,Fin.natAdd h (j : Fin r)) ∈ q := by
  induction q with
  | nil => exact .inl ⟨[],rfl⟩
  | cons i q ih =>
    rcases ih with ⟨w,rfl⟩|⟨e,j,he⟩
    · rcases Fin.addCases (motive := fun a =>
        (∃ b, Fin.castAdd r b = a) ∨ (∃ b, Fin.natAdd h b = a))
        (fun b => .inl ⟨b,rfl⟩) (fun b => .inr ⟨b,rfl⟩) i.2 with ⟨b,hb⟩|⟨b,hb⟩
      · exact .inl ⟨(i.1,b)::w,by simp [extendIndex,hb]⟩
      · exact .inr ⟨i.1,b,by simp [hb]⟩
    · exact .inr ⟨e,j,List.mem_cons_of_mem _ he⟩

/-- For a connected graph with `τ(Γ) = 0` and a vertex `v` on the defect, the limit of the boundary
terms does not change if the test form is replaced by its scalar part times the volume along the
defect at `v`. -/
theorem tight_scalar (u : Fin k → Fin m × Fin (h+r))
    (hg : G.Connected) (hv : v ∈ D) (had : E ⊆ G.edgeSet D)
    (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau D G E Finset.univ h t r s = 0)
    (a : Probe n h t r s) :
    localValue D G E u a = localValue D G E u (a.scalarize v) := by
  cases m with
  | zero => rfl
  | succ m =>
    refine tendsto_nhds_unique (probe_limit u a hg had hp₀ hc)
      ((probe_limit u (a.scalarize v) hg had hp₀ hc).congr'
        (eventually_nhdsWithin_of_forall fun L hL => ?_))
    have hl : 0 < L := hL
    rw [probeFlux,probeFlux,rimFlux,rimFlux]
    refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube ?_
    intro y hy
    have hp := insertNth_pos e hl (t' := L • y)
      (fun i => mul_pos hl (hy i (Set.mem_univ i)).1)
    dsimp only
    rw [flow_scalar u had hv ht a e hp]

end HTProof.Graph.Defect.Intrinsic
end
