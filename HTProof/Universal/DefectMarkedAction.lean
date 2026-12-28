module

public import HTProof.Universal.DefectExteriorAction

/-!
# Inserting a marked collision into the exterior graph

Section 7, U8(d). The same mixed momentum polynomial as on the
total diagonal acts on the uncut exterior integrand. The answer has
no auxiliary cutoff or choice of compact representative.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Grassmann
open scoped Classical
variable {n h t r s : ℕ}

theorem scalar_root (v : Fin n) :
    scalarTrace n h t r s (rootVolume v h t r s) = 1 := by
  rw [scalarTrace,LinearMap.comp_apply,AlgHom.toLinearMap_apply,rootVolume,tangentPull_push]
  simp [coeff]

theorem scalar_orbit {D C : Finset (Fin n)} {v : Fin C.card}
    (hv : v ∈ innerMarks D C) (B : Probe C.card h t r s)
    (g : Positions C.card (h+r) (t+s) → ℂ)
    (hB : ∀ x, B.a x = g x • rootVolume v h t r s) :
    action B = orbitAction D C (markedOrbit h t r s hv) volume g := by
  have he : B.scalar = g := by
    funext x
    rw [Probe.scalar,hB,map_smul,scalar_root,smul_eq_mul,mul_one]
  rw [action,he]
  rfl

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))
  (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
  (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)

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
