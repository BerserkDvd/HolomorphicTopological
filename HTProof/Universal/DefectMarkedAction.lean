module

public import HTProof.Universal.DefectExteriorAction

/-!
# The collision of a set of vertices which contains a vertex on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ` which contains a vertex on the defect, such that `Γ[C]` is connected and `τ(Γ[C]) = 0`.
Fix positive Schwinger times of the edges outside `C`, that is, of those which do not have both ends
in `C`. By `insertion_marked` the contribution `insertion C` is the action of a polynomial on the
test form and the propagators of the edges outside `C` (`exteriorAction`), up to the factor
`relativeFactor`. The polynomial is `mixedPoly` of the graph induced on `C`, in the momenta of the
vertices in `C`. By `local_polynomial` it also gives the limit in which all vertices of the induced
graph collide.

The formula contains a form `y` such that all forms `pulse` of the induced graph are multiples of
`y` (`Normalized`). There is such a form, and it is the same for all times (`marked_symbol`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Grassmann
open scoped Classical
variable {n h t r s : ℕ}

/-- Let the test form `B` be a function `g` times the volume form of the defect at the vertex `v`.
The action of a polynomial in the momenta on `B` is its action on `g`, where the vertices in `C`
move together along the defect. -/
theorem scalar_orbit {D C : Finset (Fin n)} {v : Fin C.card}
    (hv : v ∈ innerMarks D C) (B : Probe C.card h t r s)
    (g : Positions C.card (h+r) (t+s) → ℂ)
    (hB : ∀ x, B.a x = g x • rootVolume v h t r s) :
    action B = orbitAction D C (markedOrbit h t r s hv) volume g := by
  have he : B.scalar = g := by
    funext x
    rw [Probe.scalar,hB,map_smul,scalarTrace_root,smul_eq_mul,mul_one]
  rw [action,he]
  rfl

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))
  (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
  (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)

/-- **The contribution of a set `C` which contains a vertex on the defect.** At positive times `τ`
of the edges outside `C` it is the action of the polynomial `mixedPoly` of the induced graph on the
integrand of the edges outside `C`, up to the factor `relativeFactor`. -/
theorem insertion_marked
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (hy : Normalized (innerMarks d.D C) (d.G.induced C) (rootVolume v h t r s) y)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) (ht : tau d.D d.G C h t r s = 0) :
    d.insertion C τ = d.relativeFactor C *
      exteriorAction d.D d.G C d.q d.a y τ (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get
          t hg ⟨v,hv⟩ hc) := by
  obtain ⟨B,g,hr,hB,_,hp⟩ := exterior_probe d.D d.G C d.q d.a y τ
    (markedOrbit h t r s hv) volume d.connected d.test hτ (rootVolume v h t r s)
  have hn : C.Nonempty := Finset.card_pos.mp (Nat.zero_le v.val |>.trans_lt v.isLt)
  rw [d.insertion_of_probe C hc ht hn hg τ hτ hy hr,local_polynomial _ _ _ hg ⟨v,hv⟩ hc,
    scalar_orbit hv B g hB,hp _ (poly_allowed _ _ _ hg ⟨v,hv⟩ hc)]

include ht in
/-- There is a form `y` as in `Normalized` for the induced graph, and with it the formula of
`insertion_marked` holds for all positive times of the edges outside `C`. -/
theorem marked_symbol :
    ∃ y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s),
      Normalized (innerMarks d.D C) (d.G.induced C) (rootVolume v h t r s) y ∧
      ∀ τ : ↥(d.G.edgeSet C)ᶜ → ℝ, (∀ i, 0 < τ i) →
        d.insertion C τ = d.relativeFactor C *
          exteriorAction d.D d.G C d.q d.a y τ (markedOrbit h t r s hv) volume
            (mixedPoly (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get
              t hg ⟨v,hv⟩ hc) := by
  have ht' : tau (innerMarks d.D C) (d.G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨y,hy⟩ := normalized_root hv ht'
  exact ⟨y,hy,fun τ hτ => d.insertion_marked C hc hg hv y hy τ hτ ht⟩

end Diagram
end HTProof.Graph.Defect
end
