module

public import HTProof.Universal.DefectRootBulk
public import HTProof.Universal.IntrinsicLine
public import HTProof.Universal.IntrinsicTop

/-!
# The form of a graph with `τ(Γ) = 0` and the relative volume

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

If `τ(Γ) = 0`, the forms on the faces of a graph are multiples of one form (`pulse_line`). This file
takes for it the form `relativeVolume`, the volume of the relative positions and of the Schwinger
times. It depends on the numbers of vertices and edges and on the set `D` of the vertices on the
defect, but not on the ends of the edges. The factor is the value on a constant test form `b`, as in
`Normalized`.

* `normalized_marked`: if the vertex `v` is on the defect, `b` can be the volume along the defect of
  the position of `v`.
* `normalized_bulk`: if no vertex is on the defect, `b` can be the volume of the position of any
  vertex `v`. Then there are no defect edges (`no_edges`).

Both statements include the case in which the forms on the faces are zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}

/-- A criterion: the forms on the faces are `relativeVolume` times their values on `b`, if the value
on every test form `a` is the value on `b` times the coefficient which `relativeVolume` assigns to
`a`. -/
theorem normalized_relative (ht : tau D G E Finset.univ h t r s = 0)
    (b : Grassmann (PosDir n (h+r) (t+s)))
    (hb : ∀ e (p : X n m h t r s), (∀ i, 0 < p.2 i) →
      ∀ a, traceForm D G E e p a =
        pairing D m a (relativeVolume D m h t r s) * traceForm D G E e p b) :
    Normalized D G E b (relativeVolume D m h t r s) := by
  intro k u e p hp
  have hm (i : Fin m) : i ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨a,ha⟩ := pos_detect D hn (fun i => by
    rw [mul_sub,pulse,mul_smul_comm,internal_time hp ht (hm e) 0 (hm i),smul_zero,
      mul_smul_comm,relative_clock D,smul_zero,sub_self])
  change pairing D m a (_ - _) ≠ 0 at ha
  apply ha
  rw [map_sub,pairing_pulse,map_smul,smul_eq_mul,hb e p hp a]
  ring

/-- **Graphs with a vertex `v` on the defect.** If `τ(Γ) = 0`, the forms on the faces are
`relativeVolume` times their values on the volume along the defect of the position of `v`. -/
theorem normalized_marked {v : Fin n} (hv : v ∈ D) (ht : tau D G E Finset.univ h t r s = 0) :
    Normalized D G E (rootVolume v h t r s) (relativeVolume D m h t r s) := by
  refine normalized_relative ht _ fun e p hp a => ?_
  rw [relative_pair,root_marked_pull ⟨v,hv⟩,top_reindex tangentRoot_mono (tangentRoot_onto ⟨v,hv⟩)]
  exact trace_scalar hv ht e hp a


/-- A graph without vertices on the defect has no defect edges. -/
theorem no_edges (hd : D = ∅) (had : E ⊆ G.edgeSet D) : E = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have h := ((G.mem_edgeSet D i).mp (had hi)).1
  simp [hd] at h

/-- **Graphs in the bulk.** If `τ(Γ) = 0` and no vertex is on the defect, the forms on the faces are
`relativeVolume` times their values on the volume of the position of the vertex `v`. -/
theorem normalized_bulk (hd : D = ∅) (had : E ⊆ G.edgeSet D)
    (ht : tau D G E Finset.univ h t r s = 0) (v : Fin n) :
    Normalized D G E (fullVolume v (h+r) (t+s)) (relativeVolume D m h t r s) := by
  have he := no_edges hd had
  subst E
  simp [tau] at ht
  intro k u e p hp
  simpa only [pulse,Defect.pulse,traceForm,Defect.traceForm,no_intrinsic] using
    Defect.normalized_bulk hd ht v u e p hp

end HTProof.Graph.Defect.Intrinsic
end
