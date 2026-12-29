module

public import HTProof.Universal.DefectCutAction
public import HTProof.Universal.DefectRimRoot
public import HTProof.Universal.DefectRimWedge

/-!
# The contracted test with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of a
graph `Γ`, and let the differential of the Schwinger time of an edge `j` outside `C` be inserted
into the integrand. (An edge is outside `C` if it does not have both ends in `C`.) The statements
are those of `DefectCutAction.lean` for this integrand. The *contracted test* `cutScalar` is made of
the test form and the propagators of the edges outside `C`, with the differentials of the positions
of the vertices in `C` identified. It is a function of the positions of all vertices, and the
polynomials in the momenta of the vertices in `C` act on it (`cutAction`).

Let `Γ[C]` be connected with `τ(Γ[C]) = 0`. The contribution `insertion` of `C`, that is, the limit
for small times of the edges in `C`, is the action of the polynomial of the induced graph on the
contracted test, up to an explicit constant. This is `oriented_marked` if `C` contains a vertex on
the defect, and `oriented_bulk` if it does not. The constant contains the sign
`insertionOrientation`, and it is the same as without the marked edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Grassmann
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (j : Fin (G.edgeSet C)ᶜ.card)

open MeasureTheory
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)

/-- The contracted test with the marked edge `j`, at the times `τ` of the edges outside `C`, as a
function of the positions of all vertices: the functional `rimTop` of the contracted graph on the
product of the test form and the propagators of the edges outside `C`, where the differentials of
the positions of the vertices in `C` are identified, times the factors of the derivatives. -/
def cutScalar (x : Positions n (h+r) (t+s)) :=
  let q := (x,frozen (G.edgeSet C) τ)
  outsideShift G C u q *
    rimTop (outerMarks D C) j h t r s (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialPull (collapse C) (a x)) * cutPull D G C h t r s (outside D G C q))

/-- The action of a polynomial in the momenta of the vertices in `C` on the contracted test. -/
def cutAction (μ : Measure W) : Module.Dual ℂ (Momenta C.card h r) :=
  normalization (outerMarks D C) h r • placedAction D C (cutScalar D G C j u a τ) O μ

/-- The value of `exteriorScalar` at the form `relativeVolume` of the induced graph is the
contracted test `cutScalar`, up to the sign `cutSign`. -/
theorem exterior_cut (hτ : ∀ i, 0 < τ i) :
    exteriorScalar (G.outerEdge C j).val D G C u a
        (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ =
      cutSign D G C h t r s • cutScalar D G C j u a τ := by
  funext x
  rw [exteriorScalar,cut_external D G C j u _ (fun _ => frozen_pos hτ _),mul_assoc]
  rfl

variable (d : Diagram h t r s) (B : Finset (Fin d.n))
  (j : Fin (d.G.edgeSet B)ᶜ.card)

/-- The action `exteriorAction` for the form `relativeVolume` of the induced graph, multiplied by
`relativeFactor`, is the action `cutAction` on the contracted test, up to the sign
`insertionOrientation` and a power of `π`. -/
theorem cut_action (hd : 0 < h+r+(t+s)) (ht : tau d.D d.G B h t r s = 0)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i)
    (A : Orbit (innerMarks d.D B) h t r s W) (μ : Measure W) (P : Momenta B.card h r) :
    d.relativeFactor B *
      exteriorAction (d.G.outerEdge B j).val d.D d.G B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ P =
      insertionOrientation d.D d.G B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        cutAction d.D d.G B j d.q d.a ν A μ P := by
  rw [exteriorAction,exterior_cut _ _ _ _ _ _ _ hν,placedAction_smul,LinearMap.smul_apply,
    smul_eq_mul,← mul_assoc,Diagram.cut_factor d B hd ht,cutAction,LinearMap.smul_apply,
    smul_eq_mul,mul_assoc]

/-- The contribution of a set `B` which contains a vertex on the defect, with `τ(Γ[B]) = 0` and
connected induced graph, is the action of the polynomial `mixedPoly` of the induced graph on the
contracted test, up to the sign `insertionOrientation` and a power of `π`. -/
theorem oriented_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    insertion d (d.G.outerEdge B j).val B ν =
      insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      cutAction d.D d.G B j d.q d.a ν (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
          t hg ⟨v,hv⟩ hc) := by
  rw [canonical_marked d (d.G.outerEdge B j).val B hc ht hg hv ν hν,
    cut_action d B j (by omega) ht ν hν,
    rootH,ite_eq_left (innerMarks_nonempty.mp ⟨v,hv⟩),add_zero]

/-- The contribution of a set `B` of vertices in the bulk, with `τ(Γ[B]) = 0` and connected induced
graph, is the action of the polynomial `bulkPoly` of the induced graph on the contracted test, up to
a sign. -/
theorem oriented_bulk (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    insertion d (d.G.outerEdge B j).val B ν = insertionOrientation d.D d.G B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      cutAction d.D d.G B j d.q d.a ν A volume
        (bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q)) := by
  have hn : ¬(B ∩ d.D).Nonempty :=
    mt innerMarks_nonempty.mpr (Finset.not_nonempty_iff_eq_empty.mpr hd)
  rw [canonical_bulk d (d.G.outerEdge B j).val B hc ht hg hd A ho ν hν,mul_left_comm,
    cut_action d B j (by omega) ht ν hν,
    Diagram.bulk_mass_at,rootH,ite_eq_right hn]
  field_simp [vertexFactor_ne]


end HTProof.Graph.Defect.Rim
end
