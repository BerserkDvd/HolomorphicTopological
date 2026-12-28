module

public import HTProof.Universal.DefectRimWedge
public import HTProof.Universal.DefectRimRoot

/-!
# The contracted test with its upper normal

Section 7, U7. The signed coefficient on the quotient retains the normal
differential. The insertion orientation is unchanged.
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
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)

def cutScalar (x : Positions n (h+r) (t+s)) :=
  let q := (x,frozen (G.edgeSet C) τ)
  outsideShift G C u q *
    rimTop (outerMarks D C) j h t r s (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialPull (collapse C) (a x)) * cutPull D G C h t r s (outside D G C q))

def cutJet (l : List (Fin C.card × Fin (h+r))) (z : W × Spectators D C h t r s) :=
  positionWord (l.map (placed C)) (cutScalar D G C j u a τ) (place D C h t r s (O.ρ z.1,z.2))

def cutAction (μ : Measure W) : Module.Dual ℂ (Momenta C.card h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    normalization (outerMarks D C) h r *
      ∫ z, cutJet D G C j u a τ O (Finsupp.toMultiset d).toList z ∂(μ.prod volume)

omit [BorelSpace W] [MeasurableSpace W] [FiniteDimensional ℝ W] in
theorem cut_jet (hτ : ∀ i, 0 < τ i) (l : List (Fin C.card × Fin (h+r))) :
    exteriorJet (G.outerEdge C j).val D G C u a (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ O l =
      cutSign D G C h t r s • cutJet D G C j u a τ O l := by
  have he : exteriorScalar (G.outerEdge C j).val D G C u a
      (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ =
      cutSign D G C h t r s • cutScalar D G C j u a τ := by
    funext x
    rw [exteriorScalar,cut_external D G C j u _ (fun i => ?_),mul_assoc]
    · rfl
    · simp only [frozen,dite_eq_left (G.outerEdge C i).prop]
      exact hτ _
  funext z
  rw [exteriorJet,he,scale_word]
  rfl

variable (d : Diagram h t r s) (B : Finset (Fin d.n))
  (j : Fin (d.G.edgeSet B)ᶜ.card)

omit [BorelSpace W] [FiniteDimensional ℝ W] in
theorem cut_action (hd : 0 < h+r+(t+s)) (ht : tau d.D d.G B h t r s = 0)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i)
    (A : Orbit (innerMarks d.D B) h t r s W) (μ : Measure W) (P : Momenta B.card h r) :
    d.relativeFactor B *
      exteriorAction (d.G.outerEdge B j).val d.D d.G B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ P =
      insertionOrientation d.D d.G B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        cutAction d.D d.G B j d.q d.a ν A μ P := by
  suffices d.relativeFactor B •
      exteriorAction (d.G.outerEdge B j).val d.D d.G B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ =
      (insertionOrientation d.D d.G B h t r s * (vertexFactor (rootH d.D B h r))⁻¹) •
        cutAction d.D d.G B j d.q d.a ν A μ from DFunLike.congr_fun this P
  apply (MvPolynomial.basisMonomials _ ℂ).ext
  intro b
  rw [LinearMap.smul_apply,LinearMap.smul_apply,cutAction,Module.Basis.constr_basis,
    exteriorAction,Module.Basis.constr_basis,cut_jet _ _ _ _ _ _ _ A hν]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [← mul_assoc,Diagram.cut_factor d B hd ht,mul_assoc]

theorem oriented_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    insertion d (d.G.outerEdge B j).val B ν = insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      cutAction d.D d.G B j d.q d.a ν (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
          t hg ⟨v,hv⟩ hc) := by
  rw [canonical_marked d (d.G.outerEdge B j).val B hc ht hg hv ν hν,cut_action d B j (by omega) ht ν hν,
    rootH,ite_eq_left (innerMarks_nonempty.mp ⟨v,hv⟩),add_zero]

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
  rw [canonical_bulk d (d.G.outerEdge B j).val B hc ht hg hd A ho ν hν,mul_left_comm,cut_action d B j (by omega) ht ν hν,
    Diagram.bulk_mass_at,rootH,ite_eq_right hn]
  field_simp [vertexFactor_ne]


end HTProof.Graph.Defect.Rim
end
