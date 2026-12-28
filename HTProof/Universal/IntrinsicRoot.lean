module

public import HTProof.Universal.IntrinsicMarkedPoly
public import HTProof.Universal.IntrinsicInsertion

/-!
# Normalization of the relative volume with intrinsic fields

Section 7, U8(d). The top dual of the common tangential pullback
represents every marked current of a tight graph, even when all the
currents are zero. The relative volume depends only on the indices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}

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

theorem normalized_marked {v : Fin n} (hv : v ∈ D) (ht : tau D G E Finset.univ h t r s = 0) :
    Normalized D G E (rootVolume v h t r s) (relativeVolume D m h t r s) := by
  refine normalized_relative ht _ fun e p hp a => ?_
  rw [relative_pair,root_marked_pull ⟨v,hv⟩,top_reindex tangentRoot_mono (tangentRoot_onto ⟨v,hv⟩)]
  exact trace_scalar hv ht e hp a


theorem no_edges (hd : D = ∅) (had : E ⊆ G.edgeSet D) : E = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have h := ((G.mem_edgeSet D i).mp (had hi)).1
  simp [hd] at h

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
