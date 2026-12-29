module

public import HTProof.Fields.QuantumFamilies

/-!
# Vector fields on the pairs of couplings of a bulk and a defect

Layer D, for statement D8 of `SPEC.md`, section 7. A point is a pair of couplings over the same
parameters, one in the bulk and one on the defect (`Point`). The vector field on these pairs has two
components: eta of the bulk, and a component on the defect which can depend on both couplings. The
second one is described here only by two properties (`Vertical`): it commutes with changes of the
parameters, and its coefficients are in the square of the ideal.

* `Vertical.Solves`: the pair is a zero of both components. The pair zero is a zero
  (`Vertical.pointed`), if the square of the ideal is zero every pair is a zero
  (`Vertical.tangent`), and a change of the parameters maps zeros to zeros
  (`Vertical.solves_change`).
* `Vertical.shift`: the flow of the vector field with a new odd parameter `θ`.
* `Vertical.obstruction`: the coefficient of `θ` in the component on the defect after the flow. It
  is zero at a pair if the vector field squares to zero there, and then the flow with `θ` followed
  by the flow with a second odd parameter `θ'` is the flow with `θ + θ'` (`Vertical.shift_twice`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Deformation
open Operator TensorProduct OddExtension Quantum
open scoped Classical

variable {ι κ R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {H T h t : ℕ} (G : PairingData ι H T) (D : PairingData κ h t)
  (P : Parameters R) (Q : Parameters S)

/-- A pair of couplings over the parameters `P`, the first one in the bulk and the second one on the
defect. -/
abbrev Point := G.SpaceAt P (H+T) × D.SpaceAt P (h+t)

variable {P Q}

/-- The image of a pair of couplings under a change of the parameters. -/
def change (f : Change P Q) (x : Point G D P) : Point G D Q :=
  (transport G f x.1,transport D f x.2)

/-- **The component on the defect of a vector field on the pairs of couplings.** It is only assumed
that it commutes with changes of the parameters and that its coefficients are in the square of the
ideal. -/
structure Vertical where
  /-- The value at a pair of couplings: an interaction on the defect of the opposite parity. -/
  dir : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R),
    Point G D P → D.SpaceAt P (h+t+1)
  /-- The values commute with changes of the parameters. -/
  natural : ∀ {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    {P : Parameters R} {Q : Parameters S} (f : Change P Q) (x : Point G D P),
    D.mapCoupling P Q f.alg f.ideal f.graded (dir P x) = dir Q (change G D f x)
  /-- The coefficients of the values are in the square of the ideal. -/
  quadratic : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (x : Point G D P),
    (dir P x).val ∈ couplings P.parity D.odd h (P.ideal^2) (h+t+1)

variable {G D}

/-- An interaction whose coefficients are in the ideal zero is zero. -/
theorem zero_of_bot {d : ℕ} (z : G.SpaceAt P d)
    (hz : z.val ∈ couplings P.parity G.odd H ⊥ d) : z = 0 := by
  obtain ⟨y,hy⟩ := hz.1
  apply Subtype.ext
  rw [← hy]
  have he : ((⊥ : Ideal R).restrictScalars ℂ).subtype = 0 := by
    ext i
    exact Ideal.mem_bot.mp i.prop
  rw [he,LinearMap.lTensor_zero]; rfl

/-- The parameters `P` with the ideal zero in place of the ideal of `P`. -/
def residual (P : Parameters R) : Parameters R where
  parity := P.parity
  invol := P.invol
  graded := P.graded
  ideal := ⊥
  stable _ hx := by rw [Ideal.mem_bot] at hx ⊢; rw [hx,map_zero]
  bound := 1
  nil := Submodule.pow_one _
  hbar := P.hbar
  central := P.central
  even := P.even

/-- The change of the parameters from the ideal zero to the ideal of `P`. -/
def origin (P : Parameters R) : Change (residual P) P where
  alg := AlgHom.id ℂ R
  ideal _ h := (Ideal.mem_bot.mp h).symm ▸ (zero_mem P.ideal)
  graded _ := rfl
  hbar := rfl

/-- The image of the coupling zero under a change of the parameters is zero. -/
theorem transport_zero (f : Change P Q) :
    transport G f 0 = 0 := Subtype.ext (map_zero (f.alg.toLinearMap.lTensor _))

variable (hd : 0 < H+T) (hG : G.fields.Compatible)

/-- **The coupling zero is a zero of eta.** -/
theorem eta_origin (P : Parameters R) : G.eta hd hG P 0 = 0 := by
  have he := G.eta_natural hd hG (residual P) P (origin P).alg (origin P).ideal
    (origin P).graded (origin P).hbar 0
  rw [zero_of_bot _ (G.eta hd hG (residual P) 0).prop] at he
  exact (congrArg (G.eta hd hG P) (transport_zero (G := G) (origin P)).symm).trans
    (he.symm.trans (Subtype.ext (map_zero ((origin P).alg.toLinearMap.lTensor _))))

namespace Vertical
variable (V : Vertical G D) (x : Point G D P)

/-- The component on the defect vanishes at the pair zero. -/
theorem dir_zero (P : Parameters R) : V.dir P 0 = 0 := by
  have he := V.natural (origin P) 0
  have hc : change G D (origin P) 0 = 0 :=
    Prod.ext (transport_zero _) (transport_zero _)
  rw [hc,zero_of_bot _ (V.dir (residual P) 0).prop] at he
  exact he.symm.trans (Subtype.ext (map_zero ((origin P).alg.toLinearMap.lTensor _)))

/-- The pair of couplings is a zero of eta of the bulk and of the component on the defect. -/
def Solves : Prop := G.eta hd hG P x.1 = 0 ∧ V.dir P x = 0

/-- The pair zero is a zero of the vector field. -/
theorem pointed (P : Parameters R) : V.Solves hd hG (0 : Point G D P) :=
  ⟨eta_origin hd hG P,V.dir_zero P⟩

/-- If the square of the ideal is zero, every pair of couplings is a zero of the vector field. -/
theorem tangent (h2 : P.ideal^2 = ⊥) : V.Solves hd hG x := by
  constructor
  · exact zero_of_bot _ (h2 ▸ G.eta_quadratic hd hG P x.1)
  · exact zero_of_bot _ (h2 ▸ V.quadratic P x)

/-- A change of the parameters maps zeros of the vector field to zeros. -/
theorem solves_change (f : Change P Q) (hx : V.Solves hd hG x) :
    V.Solves hd hG (change G D f x) := by
  unfold Solves
  rw [← V.natural,show (change G D f x).1 = transport G f x.1 from rfl,
    transport,← G.eta_natural hd hG P Q f.alg f.ideal f.graded f.hbar,hx.1,hx.2]
  constructor <;> exact Subtype.ext (map_zero (f.alg.toLinearMap.lTensor _))

/-- **The flow of the vector field on the pairs of couplings** with a new odd parameter `θ`: both
couplings are shifted by `θ` times their component of the vector field. -/
def shift : Point G D P.extend :=
  (flow P G hd hG x.1,D.shiftCoupling P x.2 (V.dir P x))

/-- The coupling on the defect after the flow is `δ + (-1)^(h+t+1) v θ`, where `δ` is the coupling
on the defect and `v` is the component of the vector field there. -/
theorem shift_val :
    (V.shift hd hG x).2.val = (base P.parity).toLinearMap.lTensor _ x.2.val +
      (-1 : ℂ)^(h+t+1) • (mark P.parity).lTensor _ (V.dir P x).val := by
  simp only [shift,PairingData.shiftCoupling,PairingData.moveTheta_val]

/-- For `θ = 0` the flow is the original pair. -/
theorem forget_shift : change G D (Change.forget P) (V.shift hd hG x) = x := by
  refine Prod.ext (forget_flow P G hd hG x.1) (Subtype.ext ?_)
  change (body P.parity).lTensor _ (V.shift hd hG x).2.val = _
  rw [shift_val,← map_smul,← D.over_val x.2,D.reduce_perturbation]

/-- The flow commutes with changes of the parameters. -/
theorem shift_natural (f : Change P Q) :
    change G D f.prolong (V.shift hd hG x) = V.shift hd hG (change G D f x) := by
  refine Prod.ext (flow_natural P Q G hd hG f x.1) (Subtype.ext ?_)
  change f.prolong.alg.toLinearMap.lTensor _ (V.shift hd hG x).2.val =
    (V.shift hd hG (change G D f x)).2.val
  rw [shift_val,shift_val,map_add,map_smul,(prolong_tensor f _).1,(prolong_tensor f _).2,
    ← V.natural]
  rfl

/-- **The coefficient of `θ` in the component on the defect after the flow.** It is zero if the
vector field squares to zero at the pair. -/
def obstruction : In D.odd h ⊗[ℂ] R :=
  (coeff P.parity).lTensor _ (V.dir P.extend (V.shift hd hG x)).val

/-- The coefficient `obstruction` is zero if and only if the component on the defect does not change
under the flow. -/
theorem square_iff :
    V.obstruction hd hG x = 0 ↔
      V.dir P.extend (V.shift hd hG x) = D.over (V.dir P x) := by
  have hb := V.natural (Change.forget P) (V.shift hd hG x)
  rw [forget_shift] at hb
  constructor
  · intro hz
    apply Subtype.ext
    unfold obstruction at hz
    refine (split_tensor P.parity _).symm.trans ?_
    rw [hz,map_zero,add_zero,← D.under_val]
    exact congrArg (fun v => (D.over v).val) hb
  · intro he
    rw [obstruction,he,PairingData.over_val]
    generalize (V.dir P x).val = z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,coeff_base,tmul_zero]
    | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]

/-- **Two flows with odd parameters `θ` and `θ'` are the flow with `θ + θ'`**, if the vector field
squares to zero at the pair. -/
theorem shift_twice (hs : V.obstruction hd hG x = 0) :
    V.shift hd hG (V.shift hd hG x) = change G D (Change.diagonal P) (V.shift hd hG x) := by
  refine Prod.ext (flow_twice P G hd hG x.1) (Subtype.ext ?_)
  change (V.shift hd hG (V.shift hd hG x)).2.val =
    (Change.diagonal P).alg.toLinearMap.lTensor _ (V.shift hd hG x).2.val
  rw [shift_val,(V.square_iff hd hG x).mp hs,PairingData.over_val,shift_val,map_add,
    map_add,map_smul,map_smul,diagonal_base_tensor,diagonal_mark_tensor,smul_add,add_assoc]

end Vertical
end HTProof.Pairing.Deformation
end
