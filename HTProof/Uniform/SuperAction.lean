module

public import HTProof.Uniform.SuperExpansion

/-!
# The effective action for supermatrices

Layer D, statement M7 of `SPEC.md`, section 8. Let `S(g)` be the uniform coupling of the blocks of supermatrices for a
uniform coupling `g`, written with supertraces, and let `φ` be a test field with values in supermatrices. The part of
the effective action of `S(g)` of the genus `k` with `b` traces at the parameters `λ_β` is the sum over the graphs with
the supertraces of `φ` along the new words, at the sums of the `(-1)^(ϖ β) λ_β` with `r β = a` in the place of `ν_a`
(`actionAt_super`, `superParameter`). So it depends on the `λ_β` only through these sums (`actionAt_super_congr`). The
same holds for the left side of the master equation.

For the numbers `N_β` of indices the parameters are `λ_β = ħ N_β`, and the sum is `ħ` times the signed number of the
indices (`superParameter_sizes`). This is also the value of a closed index line (`value_superCoeff_empty`). For
`𝔤𝔩(N|M)` the signed number is `N - M` (`superSize_gl`, `superParameter_gl`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open TestIntegral (effective insertion)
open scoped Classical

variable {ι A B R I σ J : Type} [Fintype B] [Fintype I] [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {q : Types ι A} {r : B → A} {ϖ : B → Bool} {H T : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-! ## The numbers of the indices -/

section Sizes

variable (r ϖ) in
/-- **The signed number of the indices**: the sum of the `(-1)^(ϖ β) N_β` with `r β = a`. -/
def superSize (N : B → ℕ) (a : A) : ℂ := ∑ β with r β = a, paritySign (parityBit (ϖ β)) * N β

/-- For `𝔤𝔩(N|M)` the set `A` has one element, and `B` has the even type `false` and the odd type `true`. The signed
number of the indices is `N - M`. -/
theorem superSize_gl (N : Bool → ℕ) : superSize (fun _ : Bool => ()) id N () = N false - N true := by
  simp [superSize, parityBit, paritySign, sub_eq_neg_add]

/-- **The value of a closed index line** of the type `a` in a theory of supermatrices is `ħ` times the signed number of
the indices. -/
theorem value_superCoeff_empty (N : B → ℕ) (a : A) :
    Coeff.value P N (superCoeff R r ϖ (Coeff.empty a)) = superSize r ϖ N a • P.hbar := by
  rw [superCoeff_empty, map_sum, superSize, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, Coeff.value_empty, mul_smul, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- **The parameters of a theory of supermatrices.** For `λ_β = ħ N_β` the sum of the `(-1)^(ϖ β) λ_β` with `r β = a` is
`ħ` times the signed number of the indices. -/
theorem superParameter_sizes (N : B → ℕ) (a : A) :
    (superParameter r ϖ P (boundarySizes P N) a).1 = superSize r ϖ N a • P.hbar := by
  rw [superSize, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ => ?_
  change _ • ((N β : R) * P.hbar) = _
  rw [mul_smul, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- **For `𝔤𝔩(N|M)` only `N - M` enters**: the parameters for `N|M` and for `N'|M'` are equal if `N - M = N' - M'`. So
`actionAt_super_congr` applies to them. -/
theorem superParameter_gl {N N' : Bool → ℕ} (h : (N false - N true : ℂ) = N' false - N' true) :
    superParameter (fun _ : Bool => ()) id P (boundarySizes P N) =
      superParameter (fun _ : Bool => ()) id P (boundarySizes P N') :=
  funext fun _ => Subtype.ext (by
    rw [superParameter_sizes, superParameter_sizes]
    exact congrArg (· • P.hbar) ((superSize_gl N).trans (h.trans (superSize_gl N').symm)))

end Sizes

/-! ## The effective action -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T)) {τ : I → B}
  (φ : TestField ((G.supermatrices q r ϖ).matrices (superTypes q r) τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
  (l : B → {x : R // P.parity x = x}) (k b : ℕ)
include hd hG hq hL

section Family

variable {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  {N : ℕ} (hN : P.ideal ^ N = ⊥)
include hf hg hN

/-- **M7: the effective action for couplings written with supertraces.** For every presentation of `g` by words the
effective action of `S(g)` is the image under `S` of the sum over the graphs with supertraces. -/
theorem action_super : (g.super r ϖ).action φ L = superWords R r ϖ (Grassmann σ) (evaluateSum
    (IntegralSum.value (effective L)) (f.superExpansion (SuperNames.self ϖ G) (Names.self (G.supermatrices q r ϖ)) φ
      (wickOrder (H + T)) N)) := by
  have h1 : (f.super (SuperNames.self (r := r) ϖ G)).sum (G.supermatrices q r ϖ).odd = (g.super r ϖ).val :=
    (f.sum_super _).trans (congrArg _ hg)
  rw [action_eq hd (super_compatible ϖ hG) (super_opposite ϖ) (g.super r ϖ) φ hL
    (hf.super (SuperNames.self ϖ G) fun _ h => h) h1 hN, TraceFamily.expansion_super _ _ φ (SuperNames.self_respects G)
      hq, evaluateSum_super (IntegralSum.value _) (value_mapSum _)]

/-- The left side of the master equation for couplings written with supertraces. -/
theorem anomaly_super : (g.super r ϖ).anomaly φ L = superWords R r ϖ (Grassmann σ) (evaluateSum
    (IntegralSum.value (insertion L)) (f.superExpansion (SuperNames.self ϖ G) (Names.self (G.supermatrices q r ϖ)) φ
      (masterOrder (H + T)) N)) := by
  have h1 : (f.super (SuperNames.self (r := r) ϖ G)).sum (G.supermatrices q r ϖ).odd = (g.super r ϖ).val :=
    (f.sum_super _).trans (congrArg _ hg)
  rw [anomaly_eq hd (super_compatible ϖ hG) (super_opposite ϖ) (g.super r ϖ) φ hL
    (hf.super (SuperNames.self ϖ G) fun _ h => h) h1 hN, TraceFamily.expansion_super _ _ φ (SuperNames.self_respects G)
      hq, evaluateSum_super (IntegralSum.value _) (value_mapSum _)]

/-- **M7: the parts of the effective action** of the genus `k` with `b` traces. The parameters `λ_β` enter only through
the sums of the `(-1)^(ϖ β) λ_β` with `r β = a`, which are in the place of `ν_a`. -/
theorem actionAt_super : (g.super r ϖ).actionAt φ L l k b = partAt P (superParameter r ϖ P l) k b (evaluateSum
    (IntegralSum.value (effective L)) (f.superExpansion (SuperNames.self ϖ G) (Names.self (G.supermatrices q r ϖ)) φ
      (wickOrder (H + T)) N)) := by
  rw [Space.actionAt, action_super hd hG hq g φ hL hf hg hN, partAt_super]

/-- The parts of the left side of the master equation. -/
theorem anomalyAt_super : (g.super r ϖ).anomalyAt φ L l k b = partAt P (superParameter r ϖ P l) k b (evaluateSum
    (IntegralSum.value (insertion L)) (f.superExpansion (SuperNames.self ϖ G) (Names.self (G.supermatrices q r ϖ)) φ
      (masterOrder (H + T)) N)) := by
  rw [Space.anomalyAt, anomaly_super hd hG hq g φ hL hf hg hN, partAt_super]

end Family

variable {l} {l' : B → {x : R // P.parity x = x}} (h : superParameter r ϖ P l = superParameter r ϖ P l')
include h

/-- **M7: only the differences of the numbers of even and odd indices enter.** The parts of the effective action of
`S(g)` at `λ` and at `λ'` are equal if for every `a` the sums of the `(-1)^(ϖ β) λ_β` and of the `(-1)^(ϖ β) λ'_β` over
the `β` with `r β = a` are equal. -/
theorem actionAt_super_congr : (g.super r ϖ).actionAt φ L l k b = (g.super r ϖ).actionAt φ L l' k b := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [actionAt_super hd hG hq g φ hL l k b hf hg P.nil, actionAt_super hd hG hq g φ hL l' k b hf hg P.nil, h]

/-- The same for the parts of the left side of the master equation. -/
theorem anomalyAt_super_congr : (g.super r ϖ).anomalyAt φ L l k b = (g.super r ϖ).anomalyAt φ L l' k b := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [anomalyAt_super hd hG hq g φ hL l k b hf hg P.nil, anomalyAt_super hd hG hq g φ hL l' k b hf hg P.nil, h]

end HTProof.Uniform
end
