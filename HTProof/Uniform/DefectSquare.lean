module

public import HTProof.Uniform.DefectEta
public import HTProof.Uniform.EtaSquare

/-!
# The vector field on pairs of uniform couplings squares to zero

Layer D, for statement M6 of `SPEC.md`, section 8. For a uniform coupling `δ` on the defect and an interaction `z` on
the defect of the opposite parity `δ.shift z` is the coupling `δ + θ z` with a new odd parameter `θ`. By `eta_square`
and `defectEta_square` the coefficient of `θ` in the value of the vector field `(η_∞, η_(Y,∞))` at
`(g + θ η_∞(g), δ + θ η_(Y,∞)(g, δ))` is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι κ C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-- **The coupling `δ + θ z`** on the defect with a new odd parameter `θ`. Since `z` has the parity `h + t + 1`, `θ z`
is `(-1)^(h+t+1) z θ`. -/
def DefectSpace.shift (δ : DefectSpace q q' G A P) (z : Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1)) :
    DefectSpace q q' G A P.extend :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ δ.val +
    (-1 : ℂ) ^ (h+t+1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · refine couplings_mapBy (s := 0) (fun r => ?_) (.inl fun r hr => ?_) δ.2
        · rw [pow_zero, one_smul]
          exact OddExtension.parity_base P.parity r
        · change OddExtension.body P.parity (base P.parity r) ∈ P.ideal
          rwa [OddExtension.body_base]
      · have h1 := couplings_mapBy (s := 1) (timesTheta_parity P) (.inl fun r _ => timesTheta_mem P r) z.2
        rw [add_assoc] at h1
        have h2 : couplings (theory G.odd A r).odd (defectTypes q q' r) h P.extend (fun _ => False) (h+t+(1+1)) =
            couplings (theory G.odd A r).odd (defectTypes q q' r) h P.extend (fun _ => False) (h+t) := by
          unfold couplings
          rw [show (-1 : ℂ) ^ (h+t+(1+1)) = (-1 : ℂ) ^ (h+t) by rw [pow_add, one_add_one_eq_two, neg_one_sq, mul_one]]
        rw [h2] at h1
        exact couplings_free (fun _ => False.elim) h1⟩

/-- The value of `δ + θ z`. -/
theorem value_defectShift (δ : DefectSpace q q' G A P) (z : Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1))
    {τ : I → C} [Fintype I] : value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P.extend
      (δ.shift z).val = (base P.parity).toLinearMap.lTensor _
        (value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P δ.val) +
          (theory (G.matrices q τ).odd (A.matrices q' τ) r).moveTheta P
            (value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P z.val) := by
  change value _ _ P.extend (_ + _ • _) = _
  rw [map_add, map_smul, value_mapBy (P := P) (base_hbar P), value_mapBy (P := P) (timesTheta_hbar P),
    moveTheta_eq _ (value_mem _ (Names.defect G A) z.2)]

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A)

/-- The value of `g + θ η_∞(g)`. -/
theorem shift_ev (g : Space q G P (h+r+(t+s))) (τ : I → C) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) :
    Space.ev (g.shift (eta (Defect.dim_pos hc) hG hq g)) τ (base P.parity ħ) (P.atLoop ħ he).extend.even =
      (G.matrices q τ).shiftCoupling (P.atLoop ħ he) (g.ev τ ħ he)
        (bulkEta (matrices_compatible q τ hG) (Defect.dim_pos hc) (g.ev τ ħ he)) := by
  refine Subtype.ext ((value_shift (P := P.atLoop ħ he) g (eta (Defect.dim_pos hc) hG hq g) (G.matrices q τ)
    (Names.self G)).trans ?_)
  exact congrArg (fun y => ((G.matrices q τ).shiftCoupling (P.atLoop ħ he) (g.ev τ ħ he) y).val)
    (eta_ev (Defect.dim_pos hc) hG hq g τ ħ he)

/-- The value of `δ + θ η_(Y,∞)(g, δ)`. -/
theorem defectShift_ev (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) (τ : I → C) [Fintype I] (ħ : R)
    (he : P.parity ħ = ħ) : DefectSpace.ev (δ.shift (defectEta hd hc hA hq hq' g δ)) τ (base P.parity ħ)
      (P.atLoop ħ he).extend.even = (δ.ev τ ħ he).shift (FiniteCoupling.eta hd hc (g.ev τ ħ he) (δ.ev τ ħ he)) := by
  refine Subtype.ext ((value_defectShift (P := P.atLoop ħ he) δ (defectEta hd hc hA hq hq' g δ)).trans ?_)
  exact congrArg (fun y => ((δ.ev τ ħ he).shift y).val) (defectEta_ev hd hc hA hq hq' g δ τ ħ he)

/-- **M6: the vector field on pairs squares to zero.** The coefficient of `θ` in `η_(Y,∞)` at
`(g + θ η_∞(g), δ + θ η_(Y,∞)(g, δ))` is zero. The coefficient of `θ` in `η_∞(g + θ η_∞(g))` is zero by `eta_square`. -/
theorem defectEta_square (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    (Coeff.mapBy (coeff P.parity)).lTensor _ (defectEta hd hc hA hq hq' (g.shift (eta (Defect.dim_pos hc) hG hq g))
      (δ.shift (defectEta hd hc hA hq hq' g δ))).val = 0 := by
  let z := defectEta hd hc hA hq hq' (g.shift (eta (Defect.dim_pos hc) hG hq g))
    (δ.shift (defectEta hd hc hA hq hq' g δ))
  have h1 : (Coeff.mapBy (coeff P.parity)).lTensor _ z.val ∈
      couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun _ => True) (h+t+1+1) := by
    refine couplings_mapBy (P := P.extend) (s := 1) (fun x => ?_) (.inr fun _ => trivial)
      (couplings_free (fun _ => False.elim) z.2)
    rw [pow_one, neg_one_smul]
    exact (neg_eq_iff_eq_neg.mpr (OddExtension.coeff_parity P.parity x)).symm
  refine eq_zero_of_values h1 fun I _ τ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ _ => ?_⟩
  let Q := P.atNumber ħ
  refine (value_mapBy (P := Q.extend) (P' := Q) (coeff_hbar Q) _ (Names.defect G A) _).trans ?_
  have h2 := defectEta_ev (P := P.extend) hd hc hA hq hq' (g.shift (eta (Defect.dim_pos hc) hG hq g))
    (δ.shift (defectEta hd hc hA hq hq' g δ)) τ (base P.parity (algebraMap ℂ R ħ)) Q.extend.even
  rw [shift_ev hc hG hq g τ (algebraMap ℂ R ħ) (P.parity.commutes ħ),
    defectShift_ev hd hc hA hq hq' g δ τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)] at h2
  refine Eq.trans (congrArg _ (congrArg Subtype.val h2)) ?_
  exact FiniteCoupling.square_zero (P := Q) (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd hc
    (g.evNumber τ ħ) (δ.evNumber τ ħ)

end HTProof.Uniform
end
