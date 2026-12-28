module

public import HTProof.Universal.DefectQuotient

/-!
# Absolute integrability of the substituted momentum polynomial

Section 7, U8(d). The jet identity integrates term by term. The only
regularity used here is regularity of the original graph test.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory MvPolynomial
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure]

theorem cutSign_ne : cutSign D G C h t r s ≠ 0 := by
  rw [cutSign,edge_sign_eq,before_eq,after_eq]
  simp

def quotientDensity (z : W × Spectators D C h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r • quotientAt D G C u a τ (quotientPosition D C O z)

def quotientIntegral (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  ∫ z, quotientDensity D G C u a τ O z P ∂(μ.prod volume)

theorem cut_integrable (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (l : List (Fin C.card × Fin (h+r))) (hl : ∀ i ∈ l, Allowed (innerMarks D C) h r i) :
    Integrable (cutJet D G C u a τ O l) (μ.prod volume) := by
  have he := (exterior_jet D G C u a
    (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ O μ hg ha ht l hl).1
  rw [cut_jet _ _ _ _ _ _ _ ht] at he
  simpa only [smul_smul,inv_mul_cancel₀ (cutSign_ne D G C),one_smul] using
    he.smul (cutSign D G C h t r s)⁻¹

theorem quotient_action (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    {P : Momenta C.card h r} (hP : P ∈ allowedSpan (innerMarks D C) h r) :
    Integrable (fun z => quotientDensity D G C u a τ O z
      (aeval (G.momentumOperator C) P)) (μ.prod volume) ∧
    cutAction D G C u a τ O μ P =
      quotientIntegral D G C u a τ O μ (aeval (G.momentumOperator C) P) := by
  unfold allowedSpan at hP
  unfold quotientIntegral
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,hl,rfl⟩ := hP
    obtain ⟨d,hd,hperm⟩ := variablesOf_monomial l
    have hw : ∀ i ∈ (Finsupp.toMultiset d).toList, Allowed (innerMarks D C) h r i :=
      fun i hi => hl i (hperm.mem_iff.mp hi)
    have he (z) : quotientDensity D G C u a τ O z (aeval (G.momentumOperator C) (variablesOf l)) =
        normalization (outerMarks D C) h r *
          cutJet D G C u a τ O (Finsupp.toMultiset d).toList z := by
      rw [quotientDensity,LinearMap.smul_apply,smul_eq_mul,quotient_jet _ _ _ _ _ _ _ _ ha ht,
        hd,variablesOf_list]
    simp_rw [he]
    refine ⟨(cut_integrable D G C u a τ O μ hg ha ht _ hw).const_mul _,?_⟩
    rw [integral_const_mul,hd]
    exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  | zero => simp
  | add P Q _ _ hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,by rw [integral_add hp.1 hq.1,hp.2,hq.2]⟩
  | smul c P _ hp =>
    simp only [map_smul,smul_eq_mul]
    exact ⟨hp.1.const_mul _,by rw [integral_const_mul,hp.2]⟩

theorem substitute_bulk {ι : Type} (q : List (Fin m × Fin (h+r))) (T : ℕ)
    (f : Fin n × Fin (h+r) → MvPolynomial ι ℂ) :
    aeval f (bulkPoly G T q) = if G.Laman (h+r) T then G.substituteI T q f else 0 := by
  rw [bulkPoly]
  split
  · cases n with
    | zero => exact map_zero (aeval f)
    | succ n =>
      cases m with
      | zero => exact map_zero (aeval f)
      | succ m =>
        have he : (aeval f).comp (aeval (fun i : Fin n × Fin (h+r) =>
              (MvPolynomial.X (i.1.castSucc,i.2) : MvPolynomial (Fin (n+1) × Fin (h+r)) ℂ))) =
            aeval (fun i : Fin n × Fin (h+r) => f (i.1.castSucc,i.2)) := by
          ext
          simp
        exact DFunLike.congr_fun he (G.momentumPoly T q.get)
  · exact map_zero _

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

theorem quotient_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      quotientIntegral d.D d.G B d.q d.a ν (markedOrbit h t r s hv) volume
        (aeval (d.G.momentumOperator B)
          (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
            t hg ⟨v,hv⟩ hc)) := by
  rw [oriented_marked d B hc ht hg hv ν hν]
  exact congrArg (_ * ·) (quotient_action d.D d.G B d.q d.a ν _ volume d.connected
    d.test hν (poly_allowed _ _ _ hg ⟨v,hv⟩ hc)).2

theorem quotient_bulk (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      quotientIntegral d.D d.G B d.q d.a ν A volume
        (if (d.G.induced B).Laman (h+r) (t+s) then d.G.insertionPoly B (t+s) d.q else 0) := by
  have ha : bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q) ∈
      allowedSpan (innerMarks d.D B) h r := by rw [hd]; exact allowed_empty _
  rw [oriented_bulk d B hc ht hg hd A ho ν hν,
    (quotient_action d.D d.G B d.q d.a ν A volume d.connected d.test hν ha).2,substitute_bulk]
  rfl

end Diagram

end HTProof.Graph.Defect
end
