module

public import HTProof.Universal.DefectSlots
public import HTProof.Universal.IntrinsicLaman

/-!
# Counting the one-forms of a tight graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The propagator of an edge has a one-form for each of its directions: the tangential directions for
every edge, and also the normal directions for a bulk edge. In the expansion of the product of the
propagators each of these one-forms contributes a differential of the positions or the differential
`dt` of the Schwinger time. The sets `D` and `F` contain the pairs of an edge and a direction which
contribute a `dt`, in the tangential and in the normal directions.

* `Balanced`: the number of all one-forms is the number of the directions of the relative positions
  plus the number of the edges minus one. This holds for a tight graph (`balanced`).
* `saturated`: let `Balanced` hold, and let at most `m` of the `m + 1` time differentials occur, as
  on a face. In a term which is not zero exactly `m` one-forms contribute a `dt`. In each tangential
  direction the number of the other one-forms is the number `n` of the vertices but the last, and in
  each normal direction it is the number `p` of the bulk vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n p m b h t r s : ℕ}

/-- The equation between the numbers of one-forms, positions and times which corresponds to
`τ(Γ) = 0`. The graph has `n + 1` vertices, `p` of them in the bulk, and `m + 1` edges, `b` of them
bulk edges. -/
def Balanced (n p m b h t r s : ℕ) :=
  (m+1)*(h+t) + b*(r+s) = (h+t)*n + (r+s)*p + m

/-- The numbers of vertices and edges of a tight graph satisfy the equation `Balanced`. -/
theorem balanced {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}
    (hd : D.Nonempty) (hl : Laman D G (G.edgeSet D) h t r s) :
    Balanced n Dᶜ.card m (G.edgeSet D)ᶜ.card h t r s := by
  have he := hl.1
  rw [tau_full D G hd] at he
  unfold Balanced
  zify
  push_cast at he
  linarith

/-- **The terms which are not zero.** Under the condition `Balanced`, if at most `m` time
differentials occur and the constants of `D` and `F` are not zero, then exactly `m` one-forms
contribute a `dt`. The others contribute, in each direction, one differential for every relative
position. -/
theorem saturated {G : Graph (n+1) (m+1)} {B : Graph (p+1) b}
    {I : Finset (PosDir (n+1) h t)} {J : Finset (PosDir p r s)}
    {K : Finset (Fin (m+1))} {U : Finset (Fin b)} {D : Finset (Slot (m+1) h t)} {F : Finset (Slot b r s)}
    (hl : Balanced n p m b h t r s) (hk : K.card + U.card ≤ m)
    (hd : G.lift.slotConst (testFunctional K I) D ≠ 0)
    (hf : B.slotConst (testFunctional U J) F ≠ 0) :
    D.card + F.card = m ∧ (∀ c, (Dᶜ.filter fun i => i.2 = c).card = n) ∧
      (∀ c, (Fᶜ.filter fun i => i.2 = c).card = p) := by
  have hu (c) : (Dᶜ.filter fun i => i.2 = c).card ≤ n := by
    have he : (Dᶜ.filter fun i => i.2 = c) =
        (Finset.univ.filter fun i : Slot (m+1) h t => i.2 = c) \ D := by ext; simp [and_comm]
    rw [he]
    exact G.lift_slot_bound _ D hd c
  obtain ⟨ha,ha'⟩ := slot_total D hu
  obtain ⟨hb,hb'⟩ := slot_total F (normal_slots B J U F hf)
  rw [← clock_card _ _ _ _ hd,← clock_card _ _ _ _ hf] at hk
  unfold Balanced at hl
  exact ⟨by omega,ha' (by omega),hb' (by omega)⟩

end HTProof.Graph.Defect.Intrinsic
end
