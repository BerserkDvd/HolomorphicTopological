module

public import HTProof.Universal.DefectOrientation

/-!
# The contribution of a subgraph with the differentials of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
the graph `Γ`, such that `Γ[C]` is connected and `τ(Γ[C]) = 0`. At fixed times of the other edges,
its contribution to the anomaly (`Diagram.insertion`) is the action of a polynomial in the momenta
of the vertices in `C` on the test form times the propagators of the edges outside `Γ[C]`. In this
file the differentials of the positions of the vertices in `C` are identified before the polynomial
acts by derivatives in these positions (`cutScalar`, `cutAction`).

This gives the sign `insertionOrientation` of the term and a power of `π` (`Diagram.cut_factor`).
The result is `Diagram.oriented_marked` if `C` contains a vertex on the defect (a *marked* vertex),
and `Diagram.oriented_bulk` if not.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)

/-- **The contracted test** at the times `τ` of the edges outside `Γ[C]`, as a function of the
positions of all vertices: the top coefficient, for the contracted graph, of the test form times the
propagators of these edges, with the factors of the derivatives in their shifts. The differentials
of the positions of the vertices in `C` are identified, and the edges in `Γ[C]` do not occur. -/
def cutScalar (x : Positions n (h+r) (t+s)) :=
  let q := (x,frozen (G.edgeSet C) τ)
  outsideShift G C u q *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialPull (collapse C) (a x)) * cutPull D G C h t r s (outside D G C q))

/-- The action of a polynomial in the momenta of the vertices in `C` on the contracted test,
multiplied by the power of `π` in the measure of the contracted graph. -/
def cutAction (μ : Measure W) : Module.Dual ℂ (Momenta C.card h r) :=
  normalization (outerMarks D C) h r • placedAction D C (cutScalar D G C u a τ) O μ

/-- At the relative volume the functional `externalTest`, as a function of the positions
(`exteriorScalar`), is the contracted test multiplied by the sign `cutSign`. -/
theorem exterior_cut (hτ : ∀ i, 0 < τ i) :
    exteriorScalar D G C u a (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ =
      cutSign D G C h t r s • cutScalar D G C u a τ := by
  funext x
  rw [exteriorScalar,cut_external D G C u _ (fun _ => frozen_pos hτ _),mul_assoc]
  rfl

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- For a set `B` with `τ(Γ[B]) = 0` the constant `relativeFactor` times the sign `cutSign` is the
sign `insertionOrientation` times a power of `π`. -/
theorem cut_factor (hd : 0 < h+r+(t+s)) (ht : tau d.D d.G B h t r s = 0) :
    d.relativeFactor B * cutSign d.D d.G B h t r s =
      insertionOrientation d.D d.G B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        normalization (outerMarks d.D B) h r := by
  rw [relativeFactor,normalization_cut,← orientation_eq d.D d.G B hd ht,pow_add,
    positionDegree,totalWidth,totalWidth]
  ring

/-- The action of a polynomial `P` on `externalTest` at the relative volume is its action on the
contracted test, up to the constants of `cut_factor`. -/
theorem cut_action (hd : 0 < h+r+(t+s)) (ht : tau d.D d.G B h t r s = 0)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i)
    (A : Orbit (innerMarks d.D B) h t r s W) (μ : Measure W) (P : Momenta B.card h r) :
    d.relativeFactor B *
      exteriorAction d.D d.G B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ P =
      insertionOrientation d.D d.G B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        cutAction d.D d.G B d.q d.a ν A μ P := by
  rw [exteriorAction,exterior_cut _ _ _ _ _ _ hν,placedAction_smul,LinearMap.smul_apply,
    smul_eq_mul,← mul_assoc,cut_factor d B hd ht,cutAction,LinearMap.smul_apply,smul_eq_mul,
    mul_assoc]

/-- **The contribution of a set `B` of vertices with a vertex on the defect**, at fixed positive
times of the other edges, is the action of the polynomial `mixedPoly` of `Γ[B]` on the contracted
test, with the sign `insertionOrientation` and the factor `π^h`. -/
theorem oriented_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      cutAction d.D d.G B d.q d.a ν (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
          t hg ⟨v,hv⟩ hc) := by
  rw [canonical_marked d B hc ht hg hv ν hν,cut_action d B (by omega) ht ν hν,
    rootH,ite_eq_left (innerMarks_nonempty.mp ⟨v,hv⟩),add_zero]

/-- The value of `bulkMass` for the volume form of the position of one vertex. -/
theorem bulk_mass_at {p H T : ℕ} (v : Fin p) :
    bulkMass (fullVolume v H T) = (-1 : ℂ)^((H+T)*(p-1)) * vertexFactor H := by
  cases p with
  | zero => exact Fin.elim0 v
  | succ p =>
    rw [full_mass,Nat.add_sub_cancel,pow_mul,pow_mul,pow_mul]
    rcases Nat.even_or_odd (H+T) with he|ho
    · rw [he.neg_one_pow,one_pow,one_pow]
    · rw [ho.neg_one_pow,ho.neg_one_pow]

/-- **The contribution of a set `B` of vertices without vertices on the defect**, at fixed positive
times of the other edges, is the action of the polynomial `bulkPoly` of `Γ[B]` on the contracted
test, with the signs `insertionOrientation` and `(-1)^(d (|B|-1))`, where `d` is the dimension of
the bulk. -/
theorem oriented_bulk (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      cutAction d.D d.G B d.q d.a ν A volume
        (bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q)) := by
  have hn : ¬(B ∩ d.D).Nonempty :=
    mt innerMarks_nonempty.mpr (Finset.not_nonempty_iff_eq_empty.mpr hd)
  rw [canonical_bulk d B hc ht hg hd A ho ν hν,mul_left_comm,cut_action d B (by omega) ht ν hν,
    bulk_mass_at,rootH,ite_eq_right hn]
  field_simp [vertexFactor_ne]

end Diagram

end HTProof.Graph.Defect
end
