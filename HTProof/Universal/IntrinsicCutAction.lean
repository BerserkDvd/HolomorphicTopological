module

public import HTProof.Universal.IntrinsicOrientation

/-!
# The differential operator on the contracted frame with intrinsic fields

Section 7, U8(d). Pull back the odd variables before applying the
holomorphic derivatives in the original positions. The restriction
of the even variables comes after differentiation.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)

def cutScalar (x : Positions n (h+r) (t+s)) :=
  let q := (x,frozen (G.edgeSet C) τ)
  outsideShift G C u q *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialPull (collapse C) (a x)) * cutPull D G C h t r s (outside D G E C q))

def cutJet (l : List (Fin C.card × Fin (h+r))) (z : W × Spectators D C h t r s) :=
  positionWord (l.map (placed C)) (cutScalar D G E C u a τ) (place D C h t r s (O.ρ z.1,z.2))

def cutAction (μ : Measure W) : Module.Dual ℂ (Momenta C.card h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    normalization (outerMarks D C) h r *
      ∫ z, cutJet D G E C u a τ O (Finsupp.toMultiset d).toList z ∂(μ.prod volume)

omit [BorelSpace W] [MeasurableSpace W] [FiniteDimensional ℝ W] in
theorem cut_jet (l : List (Fin C.card × Fin (h+r))) :
    exteriorJet D G E C u a (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ O l =
      cutSign D G E C h t r s • cutJet D G E C u a τ O l := by
  have he : exteriorScalar D G E C u a
      (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ =
      cutSign D G E C h t r s • cutScalar D G E C u a τ := by
    funext x
    rw [exteriorScalar,cut_external D G E C u _,mul_assoc]
    rfl
  funext z
  rw [exteriorJet,he,scale_word]
  rfl

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

theorem cut_factor (ht : tau d.D d.G d.E B h t r s = 0) :
    d.relativeFactor B * cutSign d.D d.G d.E B h t r s =
      insertionOrientation d.D d.G d.E B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        normalization (outerMarks d.D B) h r := by
  rw [relativeFactor,normalization_cut,← orientation_eq d.D d.G d.E B ht,pow_add,
    positionDegree,totalWidth,totalWidth]
  ring

omit [BorelSpace W] [FiniteDimensional ℝ W] in
theorem cut_action (ht : tau d.D d.G d.E B h t r s = 0)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ)
    (A : Orbit (innerMarks d.D B) h t r s W) (μ : Measure W) (P : Momenta B.card h r) :
    d.relativeFactor B *
      exteriorAction d.D d.G d.E B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ P =
      insertionOrientation d.D d.G d.E B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        cutAction d.D d.G d.E B d.q d.a ν A μ P := by
  suffices d.relativeFactor B •
      exteriorAction d.D d.G d.E B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ =
      (insertionOrientation d.D d.G d.E B h t r s * (vertexFactor (rootH d.D B h r))⁻¹) •
        cutAction d.D d.G d.E B d.q d.a ν A μ from DFunLike.congr_fun this P
  apply (MvPolynomial.basisMonomials _ ℂ).ext
  intro b
  rw [LinearMap.smul_apply,LinearMap.smul_apply,cutAction,Module.Basis.constr_basis,
    exteriorAction,Module.Basis.constr_basis,cut_jet _ _ _ _ _ _ _ A]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [← mul_assoc,cut_factor d B ht,mul_assoc]

theorem oriented_marked (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s * (vertexFactor h)⁻¹ *
      cutAction d.D d.G d.E B d.q d.a ν (markedOrbit h t r s hv) volume
        (markedPoly (innerMarks d.D B) (d.G.induced B) (innerSpecies d.G d.E B) (d.G.innerWord B d.q)
          t hg ⟨v,hv⟩ (inner_allowed d.D d.G d.E B d.allowed) hc) := by
  rw [canonical_marked d B hp₀ hc ht hg hv ν hν,cut_action d B ht ν,
    rootH,ite_eq_left (innerMarks_nonempty.mp ⟨v,hv⟩),add_zero]

theorem oriented_bulk (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      cutAction d.D d.G d.E B d.q d.a ν A volume
        (bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q)) := by
  have hn : ¬(B ∩ d.D).Nonempty :=
    mt innerMarks_nonempty.mpr (Finset.not_nonempty_iff_eq_empty.mpr hd)
  rw [canonical_bulk d B hp₀ hc ht hg hd A ho ν hν,mul_left_comm,cut_action d B ht ν,
    Defect.Diagram.bulk_mass_at,rootH,ite_eq_right hn]
  field_simp [vertexFactor_ne]

end Diagram

end HTProof.Graph.Defect.Intrinsic
end
