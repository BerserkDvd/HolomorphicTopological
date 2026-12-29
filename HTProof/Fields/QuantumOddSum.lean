module

public import HTProof.Fields.PresentedCoupling
public import HTProof.Fields.TangentIdeal

/-!
# Changes of the parameters, and the sum of two odd parameters

Layer F, for statements D1 and D5 of `SPEC.md`, section 5. A change of the parameters is a
homomorphism of parameter algebras which respects the parity, the ideals and the loop parameters
(`Quantum.Change`). For parameters `P` with the algebra `R` the parameters `P.extend` have the
algebra `R[θ]` with a new odd parameter `θ`. Its elements are `a + b θ`, and `b` is the coefficient
of `θ`.

* `transport G f` is the map of the couplings of a theory `G` for a change `f`.
* `inclusion P` is the inclusion of `R` in `R[θ]`, and `Change.forget P` puts `θ = 0`.
* `Change.prolong f` extends a change `f : R → V` to `R[θ] → V[θ]`.
* `Change.diagonal P` is the change `R[θ] → R[θ][θ']` with `θ ↦ θ + θ'`. No element of its image has
  a term with the product of the two odd parameters (`Change.no_mixed`).
* `Deformation.identity` and `Deformation.compose` are the identity and the composition of changes.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open OddExtension TensorProduct

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
  (P : Parameters R) (Q : Parameters V)

/-- A change of parameters: a map of algebras which respects the ideals, the parities and the loop
parameters. -/
structure Change (P : Parameters R) (Q : Parameters V) where
  /-- The homomorphism of the algebras. -/
  alg : R →ₐ[ℂ] V
  /-- The nilpotent ideal is mapped to the nilpotent ideal. -/
  ideal : ∀ r ∈ P.ideal, alg r ∈ Q.ideal
  /-- The homomorphism commutes with the parity. -/
  graded : ∀ r, Q.parity (alg r) = alg (P.parity r)
  /-- The loop parameter is mapped to the loop parameter. -/
  hbar : alg P.hbar = Q.hbar

/-- **The coupling after a change of the parameters.** -/
def transport {ι : Type} {H T : ℕ} (G : Operator.PairingData ι H T) {P : Parameters R}
    {Q : Parameters V} (f : Change P Q) (g : G.SpaceAt P (H+T)) : G.SpaceAt Q (H+T) :=
  G.mapCoupling P Q f.alg f.ideal f.graded g

/-- The inclusion of the parameters in those with a new odd parameter `θ`. -/
def inclusion (P : Parameters R) : Change P P.extend :=
  ⟨base P.parity,fun r hr => show body P.parity (base P.parity r) ∈ P.ideal by
    rwa [body_base],parity_base _,rfl⟩

namespace Change

/-- The change of the parameters which puts the new odd parameter to zero. -/
def forget : Change P.extend P where
  alg := reduce P.parity
  ideal _ h := h
  graded x := (body_parity _ x).symm
  hbar := body_base _ _

variable {P Q} (f : Change P Q)

/-- The homomorphism `a + b θ ↦ f(a) + f(b) θ` for a change `f` of the parameters. -/
def prolongAlg : Ext P.parity →ₐ[ℂ] Ext Q.parity where
  toFun x := pair Q.parity (f.alg (body P.parity x)) (f.alg (coeff P.parity x))
  map_zero' := by rw [map_zero,map_zero,map_zero,map_zero,pair_base,map_zero]
  map_one' := by rw [body_one,coeff_one,map_one,map_zero,pair_base,map_one]
  map_add' x y := by
    apply ext_pair Q.parity <;> simp only [map_add,body_pair,coeff_pair]
  map_mul' x y := by
    apply ext_pair Q.parity <;>
      simp only [body_pair,coeff_pair,body_mul,coeff_mul,map_mul,map_add,f.graded]
  commutes' z := by
    rw [← (base P.parity).commutes,body_base,coeff_base,map_zero,pair_base,
      AlgHom.commutes,AlgHom.commutes]

/-- The extension of `f` to `R[θ]` is `f` on the elements without `θ`. -/
theorem prolong_base (x : R) :
    f.prolongAlg (base P.parity x) = base Q.parity (f.alg x) := by
  change pair _ _ _ = _
  rw [body_base,coeff_base,map_zero,pair_base]

/-- The extension of `f` to `R[θ]` maps `x θ` to `f(x) θ`. -/
theorem prolong_mark (x : R) :
    f.prolongAlg (mark P.parity x) = mark Q.parity (f.alg x) := by
  apply ext_pair Q.parity
  · exact (body_pair _ _ _).trans (by rw [body_mark,map_zero,body_mark])
  · exact (coeff_pair _ _ _).trans (by rw [coeff_mark,coeff_mark])

/-- **The extension of a change `f` of the parameters to a new odd parameter**,
`a + b θ ↦ f(a) + f(b) θ`. -/
def prolong : Change P.extend Q.extend where
  alg := f.prolongAlg
  ideal x hx := by
    change body Q.parity (pair _ _ _) ∈ Q.ideal
    rw [body_pair]
    exact f.ideal _ hx
  graded x := by
    change Q.extend.parity _ = f.prolongAlg (parity P.parity x)
    change parity Q.parity (pair _ _ _) = pair _ _ _
    apply ext_pair Q.parity
    · rw [body_parity,body_pair,body_pair,f.graded,body_parity]
    · rw [coeff_parity,coeff_pair,coeff_pair,f.graded,coeff_parity,map_neg]
  hbar := (f.prolong_base P.hbar).trans (congrArg (base Q.parity) f.hbar)

/-- The coefficient of `θ` commutes with the extension of a change of the parameters. -/
theorem coeff_prolong (x : Ext P.parity) :
    coeff Q.parity (f.prolong.alg x) = f.alg (coeff P.parity x) :=
  coeff_pair _ _ _

variable (P)

/-- The homomorphism `R[θ] → R[θ][θ']` which maps `θ` to `θ + θ'`, that is,
`a + b θ ↦ (a + b θ) + b θ'`. -/
def diagonalAlg : Ext P.parity →ₐ[ℂ] Ext P.extend.parity where
  toFun x := pair P.extend.parity x (base P.parity (coeff P.parity x))
  map_zero' := by rw [map_zero,map_zero,pair_base,map_zero]
  map_one' := by rw [coeff_one,map_zero,pair_base,map_one]
  map_add' x y := by
    apply ext_pair P.extend.parity <;> simp only [map_add,body_pair,coeff_pair]
  map_mul' x y := by
    apply ext_pair P.extend.parity
    · rw [body_pair,body_mul,body_pair,body_pair]
    rw [coeff_pair,coeff_mul P.extend.parity,coeff_pair,coeff_pair,body_pair,body_pair]
    change _ = x * _ + _ * parity P.parity y
    apply ext_pair P.parity
    · rw [body_base,map_add,body_mul,body_mul,body_base,body_base,body_parity,coeff_mul]
    · simp only [coeff_base,map_add,coeff_mul,body_base,coeff_parity,mul_zero,zero_mul,
        zero_add,add_zero,mul_neg,add_neg_cancel]
  commutes' z := by
    rw [← (base P.parity).commutes,coeff_base,map_zero,pair_base,
      AlgHom.commutes,AlgHom.commutes]

/-- **The sum of two odd parameters**: the change of the parameters `R[θ] → R[θ][θ']` with
`θ ↦ θ + θ'`. -/
def diagonal : Change P.extend P.extend.extend where
  alg := diagonalAlg P
  ideal x hx := by
    change body P.extend.parity (pair _ x _) ∈ P.extend.ideal
    rwa [body_pair]
  graded x := by
    change parity P.extend.parity (pair _ x _) = pair _ _ _
    apply ext_pair P.extend.parity
    · rw [body_parity,body_pair,body_pair]
    · rw [coeff_parity,coeff_pair,coeff_pair]
      change -(parity P.parity _) = base P.parity (coeff P.parity (parity P.parity x))
      rw [parity_base,coeff_parity,map_neg]
  hbar := by
    change pair _ (base P.parity P.hbar) (base P.parity (coeff P.parity (base P.parity P.hbar))) = P.extend.extend.hbar
    rw [coeff_base,map_zero,pair_base]
    rfl

/-- The change `θ ↦ θ + θ'` of the parameters does not change the elements without `θ`. -/
theorem diagonal_base (x : R) :
    (diagonal P).alg (base P.parity x) = base P.extend.parity (base P.parity x) := by
  change pair _ _ _ = _
  rw [coeff_base,map_zero,pair_base]

/-- The change `θ ↦ θ + θ'` of the parameters maps `x θ` to `x θ + x θ'`. -/
theorem diagonal_mark (x : R) :
    (diagonal P).alg (mark P.parity x) =
      base P.extend.parity (mark P.parity x) + mark P.extend.parity (base P.parity x) := by
  change pair _ _ _ = _
  apply ext_pair P.extend.parity
  · rw [body_pair,map_add,body_base,body_mark,add_zero]
  · rw [coeff_pair,coeff_mark,map_add,coeff_base,coeff_mark,zero_add]

/-- The image of an element of `R[θ]` under the change `θ ↦ θ + θ'` has no term with the product of
`θ` and `θ'`. -/
theorem no_mixed (x : Ext P.parity) :
    coeff P.parity (coeff P.extend.parity ((diagonal P).alg x)) = 0 := by
  change coeff P.parity (coeff P.extend.parity (pair _ x _)) = 0
  rw [coeff_pair,coeff_base]

end Change

end HTProof.Pairing.Quantum

namespace HTProof.Pairing

open TensorProduct OddExtension
variable {R M : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M] {P : Parameters R}

/-- An element of `M ⊗ R` has no term with `θ` in `M ⊗ R[θ]`. -/
theorem coeff_base_tensor (x : M ⊗[ℂ] R) :
    (coeff P.parity).lTensor M ((base P.parity).toLinearMap.lTensor M x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, coeff_base, tmul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]

end HTProof.Pairing

namespace HTProof.Pairing.Deformation

open Quantum (Change)
variable {R S U : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  [Ring U] [Algebra ℂ U] {P : Parameters R} {Q : Parameters S} {L : Parameters U}

/-- The identity of the parameters. -/
def identity (P : Parameters R) : Change P P :=
  ⟨AlgHom.id ℂ R,fun _ h => h,fun _ => rfl,rfl⟩

/-- The composition of two changes of the parameters, first `f` and then `k`. -/
def compose (f : Change P Q) (k : Change Q L) : Change P L where
  alg := k.alg.comp f.alg
  ideal x hx := k.ideal _ (f.ideal x hx)
  graded x := (k.graded _).trans (congrArg k.alg (f.graded x))
  hbar := (congrArg k.alg f.hbar).trans k.hbar

end HTProof.Pairing.Deformation

namespace HTProof.Pairing.Quantum

open Koszul
variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- An odd parameter `c` passes an element `y` of the algebra: `c y = ȳ c`, where `ȳ` is the image
of `y` under the parity. -/
theorem odd_move {c : R} (hc : P.parity c = -c) (y : R) : c * y = P.parity y * c := by
  have h : eigen P.parity 1 c := by rw [eigen, hc, pow_one, neg_one_smul]
  have h0 := P.graded h (OddExtension.sum_parts _ P.invol y).1
  have h1 := P.graded h (OddExtension.sum_parts _ P.invol y).2
  simp only [interchange, mul_zero, pow_zero, one_smul, mul_one, pow_one, neg_one_smul, mul_add,
    add_mul, mul_sub, sub_mul] at h0 h1
  refine smul_right_injective (M := R) (show (2 : ℂ) ≠ 0 by norm_num) ?_
  change (2 : ℂ) • (c * y) = (2 : ℂ) • (P.parity y * c)
  rw [two_smul ℂ, two_smul ℂ]
  calc c * y + c * y = (c * y + c * P.parity y) + (c * y - c * P.parity y) := by abel
    _ = _ := (congrArg₂ (· + ·) h0 h1).trans (by abel)

end HTProof.Pairing.Quantum
end
