import HTProof.Defect

/-! A client of the interface for one defect. It uses no example theory and no other import. -/

open HTProof HTProof.Pairing Operator
open Defect.Intrinsic (FiniteCoupling)
open scoped TensorProduct

section Defect

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} (G : PairingData ι (h+r) (t+s))
  (A : PairingData κ h t) (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible)
  (hA : A.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s)))
  (δ : FiniteCoupling G A P)

/-- One positive scale is enough. -/
example (H : Defect.Master G A P g δ 1) (L : ℝ) (hL : 0 < L) : Defect.Master G A P g δ L :=
  ((Defect.solution_iff G A hd hc hG hA P g δ 1 one_pos).mpr H).master hA L hL

/-- The bulk of a solution is a solution for the bulk interface. -/
example (S : Defect.Solution G A hd hc hG P g δ) : Bulk.Heat G P g := S.bulkSolution.heat

/-- Limits and the Ward identity do not need the equations. -/
example : Defect.OffShell G A hd hc hG P g δ := Defect.offShell G A hd hc hG hA P g δ

/-- The operations on the interactions of the defect. -/
example (S : Defect.Solution G A hd hc hG P g δ) {m n : ℕ}
    {X Y : In (Defect.defectTheory G A).odd h ⊗[ℂ] R}
    (hX : (Defect.defectTheory G A).HasDegree P m X)
    (hY : (Defect.defectTheory G A).HasDegree P n Y) :
    (S.operations hA).differential ((S.operations hA).bracket X Y) =
      (S.operations hA).bracket ((S.operations hA).differential X) Y +
        (-1 : ℂ) ^ m • (S.operations hA).bracket X ((S.operations hA).differential Y) :=
  (S.operations hA).differential_bracket hX hY

end Defect

section Background

variable {κ κ' R : Type} [Ring R] [Algebra ℂ R] [Fintype κ] {h t r s : ℕ} {q : κ → Bool}
  {D : MomentumData (h+r) (t+s) q} (A : PairingData κ' h t) (hd : 0 < h+t) (hc : 0 < r+s)
  (hA : A.fields.Compatible) (P : Parameters R)
  (hF : (cotangent (h+r) (t+s) q).Consistent D.density)

/-- The equation for a bulk with a term `e O`, whose coefficient `e` is a propagator from the
defect. Every solution has the operations of `Defect/Operations.lean`. -/
example (X : Unit → D.Descent) {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
    {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P} (hδ : Defect.Background.NoMomenta δ)
    (k : Unit → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n)
    (h0 : (Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
      ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val +
        Defect.Background.inflow A X k x = 0) (L : ℝ) (hL : 0 < L) :
    Defect.Master (Defect.Background.theory X) A P (Defect.Background.bulk X hF hx hx')
      (Defect.Background.defect X δ k hk) L :=
  (Defect.Background.solve X hF hx hx' hA hd hc k hk hδ h0).master hA L hL

end Background

section Interface

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} (G : PairingData ι (h+0) (t+1))
  (A : PairingData κ h t) (hd : 0 < h+t) (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (P : Parameters R) (g : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)

/-- An interface between equal couplings is a defect of codimension one. -/
example (S : Defect.Solution G A hd one_pos hG P g δ) : Defect.Interface.Solution G A hd hG P g g δ :=
  (Defect.Interface.solution_same G A hd hG hA P δ g).mpr S

end Interface

section Point

variable {ι R : Type} [Ring R] [Algebra ℂ R] {r s : ℕ} (G : PairingData ι (0+r) (0+s))
  (hc : 0 < r+s) (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (0+r+(0+s)))
  (δ : Defect.Coupling G.odd P 0 0 r)

/-- An interaction at a point. -/
example (h₁ : G.eta (by omega) hG (Bulk.signed (0+r) (0+s) P) g = 0)
    (h₂ : Defect.Point.pointEta G hc P g δ = 0) (L : ℝ) (hL : 0 < L) :
    Defect.Point.Master G hc hG P g δ L :=
  (Defect.Point.solve G hc hG P g δ h₁ h₂).master L hL

end Point
