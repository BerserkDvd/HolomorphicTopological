module

public import HTProof.Fields.AffineRelation
public import HTProof.Analysis.TensorCoefficients
public import HTProof.Fields.QuantumAffineTest
public import HTProof.Fields.QuantumFlow
public import HTProof.Fields.Solutions.InfinitesimalParameters

/-!
# Functions on the formal space of the couplings

Layer F, for statement D5 of `SPEC.md`. The formal space of the couplings of a theory `F`
is known through its points: the small couplings with coefficients in the parameters `Q`, for all
algebras of parameters `Q`. A function on this space with values in a vector space `N`
(`FormalFunction F P N`) has a value in `N ⊗ Q` for every small coupling with coefficients in `Q`,
for every change of the parameters from `P` to `Q`, and it commutes with changes of the parameters.

* The functions are a vector space. `FormalFunction.eval n` is the value at a coupling `n` with
  coefficients in `P`, and `FormalFunction.over f` is the function with more parameters.
* `FormalFunction.affine`: **every function is linear to first order.** Let `J` be an ideal of the
  parameters whose square is zero, let `x` and `y` be couplings which differ from `n` by terms with
  coefficients in `J`, and let `z = x + q (y - n)` with an even parameter `q`. Then the values
  satisfy the same relation. This follows from the behaviour under changes of the parameters alone.
  For the proof the four couplings are written as the images of one coupling with coefficients in
  the algebra of the quadruples of parameters which satisfy the relation (`exists_quadruple`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

/-! ### Four couplings with an affine relation -/

namespace Operator.PairingData

open JetWord Quantum Quantum.AffineTest.Corner

variable {ν : Type} {H T : ℕ} (F : PairingData ν H T) {R : Type} [Ring R] [Algebra ℂ R]
  {P : Parameters R}

/-- **Four couplings which satisfy an affine relation** modulo an ideal whose square is zero are the
images of one coupling with coefficients in the algebra of the quadruples of parameters which
satisfy the relation. -/
theorem exists_quadruple (J : Infinitesimals P) {q : R} (hq : P.parity q = q)
    {n x y z : F.SpaceAt P (H+T)} (hx : x.val - n.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hy : y.val - n.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hz : AffineRelation q n.val x.val y.val z.val) :
    ∃ l : F.SpaceAt (AffineTest.params J hq) (H+T),
      transport F (AffineTest.project J hq origin) l = n ∧
        transport F (AffineTest.project J hq first) l = x ∧
          transport F (AffineTest.project J hq second) l = y ∧
            transport F (AffineTest.project J hq result) l = z := by
  obtain ⟨A, _, U, u, a, hu, ha, eu, gu⟩ :=
    F.coupling_presentation P.parity P.ideal _ P.invol P.stable n.prop
  obtain ⟨B, _, X, v, b, hv, hb, ev, gv⟩ :=
    F.coupling_presentation P.parity J.ideal _ P.invol J.stable hx
  obtain ⟨C, _, Y, w, c, hw, hc, ew, gw⟩ :=
    F.coupling_presentation P.parity J.ideal _ P.invol J.stable hy
  -- the coefficients of the words of `x - n` and of `y - n` in the four couplings
  let s : AffineTest.Corner → R := fun k => match k with | first | result => 1 | _ => 0
  let t : AffineTest.Corner → R := fun k => match k with | second => 1 | result => q | _ => 0
  let Z := Sum.elim U (Sum.elim X Y)
  let f : A ⊕ B ⊕ C → AffineTest.Corner → R := Sum.elim (fun i _ => a i)
    (Sum.elim (fun i k => s k * b i) fun i k => t k * c i)
  have hm (i) : J.Affine q (f i origin) (f i first) (f i second) (f i result) := by
    rcases i with i | i | i
    · exact J.const _ _
    · simp only [f, s, Sum.elim_inr, Sum.elim_inl, one_mul, zero_mul]
      exact ⟨by simpa using hb i, by simp, by simp⟩
    · simp only [f, t, Sum.elim_inr, one_mul, zero_mul]
      exact ⟨by simp, by simpa using hc i, by simp⟩
  let d : A ⊕ B ⊕ C → ↥(AffineTest.square J hq) := fun i => ⟨f i, hm i⟩
  let p : A ⊕ B ⊕ C → ℕ := Sum.elim u (Sum.elim v w)
  have h1 (i) : d i ∈ (AffineTest.params J hq).ideal := by
    intro k
    rcases i with i | i | i
    · exact ha i
    · exact J.le (Ideal.mul_mem_left _ _ (hb i))
    · exact J.le (Ideal.mul_mem_left _ _ (hc i))
  have h2 (i) : (AffineTest.params J hq).parity (d i) = (-1 : ℂ) ^ p i • d i := by
    refine Subtype.ext (funext fun k => ?_)
    change P.parity (f i k) = (-1 : ℂ) ^ p i • f i k
    rcases i with i | i | i
    · exact eu i
    · cases k <;> simp [f, p, s, ev]
    · cases k <;> simp [f, p, t, hq, ew]
  have h3 (i) : (-1 : ℂ) ^ (degree F.odd (Z i) + p i) = (-1 : ℂ) ^ (H+T) := by
    rcases i with i | i | i
    · exact hu i
    · exact hv i
    · exact hw i
  have key (k : AffineTest.Corner) (n' : F.SpaceAt P (H+T)) (h : n'.val = n.val +
      (coeffMul _ (s k) (x.val - n.val) + coeffMul _ (t k) (y.val - n.val))) :
      transport F (AffineTest.project J hq k)
        ⟨F.present Z d, F.present_mem Z p d _ _ h3 h1 h2⟩ = n' := by
    refine Subtype.ext ?_
    change (AffineTest.project J hq k).alg.toLinearMap.lTensor _ (F.present Z d) = _
    rw [F.present_map, h, ← gv, ← gw, ← gu]
    simp only [present, Fintype.sum_sum_type, map_sum, coeffMul_tmul]
    rfl
  refine ⟨_, key origin n ?_, key first x ?_, key second y ?_, key result z ?_⟩
  · simp [s, t]
  · simp [s, t, coeffMul_one]
  · simp [s, t, coeffMul_one]
  · rw [show z.val = _ from hz]
    simp only [s, t, coeffMul_one]
    rw [← add_assoc, add_sub_cancel]
    rfl

end Operator.PairingData

/-! ### Functions -/

/-- **A function on the formal space of the couplings** of the theory `F` over the parameters `P`,
with values in the vector space `N`. For every change `f` of the parameters from `P` to `Q` it has a
value in `N ⊗ Q` at every small coupling with coefficients in `Q`. The values commute with further
changes of the parameters. -/
structure FormalFunction {ν : Type} {H T : ℕ} (F : PairingData ν H T) {R : Type} [Ring R]
    [Algebra ℂ R] (P : Parameters R) (N : Type) [AddCommGroup N] [Module ℂ N] where
  /-- The value at a small coupling. -/
  value : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}, Change P Q →
    F.SpaceAt Q (H+T) → N ⊗[ℂ] V
  /-- The values commute with changes of the parameters. -/
  natural : ∀ {V W : Type} [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {Q : Parameters V}
    {S : Parameters W} (f : Change P Q) (g : Change Q S) (n : F.SpaceAt Q (H+T)),
      g.alg.toLinearMap.lTensor N (value f n) =
        value (Deformation.compose f g) (transport F g n)

namespace FormalFunction

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V W : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {P : Parameters R} {Q : Parameters V}
  {S : Parameters W} {N : Type} [AddCommGroup N] [Module ℂ N]

/-- Two functions with the same values are equal. -/
theorem ext {Φ Ψ : FormalFunction F P N} (h : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (f : Change P Q) (n : F.SpaceAt Q (H+T)), Φ.value f n = Ψ.value f n) : Φ = Ψ := by
  obtain ⟨a, _⟩ := Φ
  obtain ⟨b, _⟩ := Ψ
  obtain rfl : @a = @b := by
    funext V _ _ Q f n
    exact h f n
  rfl

/-- The value for equal changes of the parameters and equal couplings. -/
theorem value_congr (Φ : FormalFunction F P N) {f f' : Change P Q} {n n' : F.SpaceAt Q (H+T)}
    (h : f = f') (h' : n = n') : Φ.value f n = Φ.value f' n' := by rw [h, h']

/-! ### The vector space of the functions -/

instance : Add (FormalFunction F P N) := ⟨fun Φ Ψ =>
  ⟨fun f n => Φ.value f n + Ψ.value f n, fun f g n => by rw [map_add, Φ.natural, Ψ.natural]⟩⟩

instance : Zero (FormalFunction F P N) := ⟨⟨fun _ _ => 0, fun _ _ _ => map_zero _⟩⟩

instance : Neg (FormalFunction F P N) := ⟨fun Φ =>
  ⟨fun f n => -Φ.value f n, fun f g n => by rw [map_neg, Φ.natural]⟩⟩

instance : SMul ℂ (FormalFunction F P N) := ⟨fun c Φ =>
  ⟨fun f n => c • Φ.value f n, fun f g n => by rw [map_smul, Φ.natural]⟩⟩

instance : AddCommGroup (FormalFunction F P N) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (FormalFunction F P N) where
  one_smul _ := ext fun _ _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ _ => mul_smul _ _ _
  smul_zero _ := ext fun _ _ => smul_zero _
  smul_add _ _ _ := ext fun _ _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ => add_smul _ _ _
  zero_smul _ := ext fun _ _ => zero_smul _ _

/-- **The value of a function** at a small coupling `n` with coefficients in `P`. -/
def eval (n : F.SpaceAt P (H+T)) : FormalFunction F P N →ₗ[ℂ] N ⊗[ℂ] R where
  toFun Φ := Φ.value (Deformation.identity P) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The function with more parameters.** -/
def over (f : Change P Q) : FormalFunction F P N →ₗ[ℂ] FormalFunction F Q N where
  toFun Φ := ⟨fun g n => Φ.value (Deformation.compose f g) n,
    fun g g' n => Φ.natural (Deformation.compose f g) g' n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a function in terms of `eval` and `over`. -/
theorem value_eq (Φ : FormalFunction F P N) (f : Change P Q) (n : F.SpaceAt Q (H+T)) :
    Φ.value f n = eval n (over f Φ) := rfl

/-- Two functions are equal, if they have the same values after all changes of the parameters. -/
theorem ext_eval {Φ Ψ : FormalFunction F P N} (h : ∀ {V : Type} [Ring V] [Algebra ℂ V]
    {Q : Parameters V} (f : Change P Q) (n : F.SpaceAt Q (H+T)),
      eval n (over f Φ) = eval n (over f Ψ)) : Φ = Ψ := ext h

/-- Two changes of the parameters, one after the other. -/
theorem over_over (f : Change P Q) (g : Change Q S) (Φ : FormalFunction F P N) :
    over g (over f Φ) = over (Deformation.compose f g) Φ := rfl

/-- **The values commute with changes of the parameters.** -/
theorem eval_over (f : Change P Q) (Φ : FormalFunction F P N) (n : F.SpaceAt P (H+T)) :
    eval (transport F f n) (over f Φ) = f.alg.toLinearMap.lTensor N (eval n Φ) :=
  (Φ.natural (Deformation.identity P) f n).symm

/-- The function with the same parameters. -/
theorem over_identity (Φ : FormalFunction F P N) : over (Deformation.identity P) Φ = Φ :=
  ext fun _ _ => rfl

/-- The function with the change of the parameters which is the composition of two changes. -/
theorem over_eq (Φ : FormalFunction F P N) {f : Change P Q} {g : Change Q S} {k : Change P S}
    (h : Deformation.compose f g = k) : over g (over f Φ) = over k Φ :=
  congrArg (fun k => over k Φ) h

/-! ### Linearity to first order -/

open Quantum in
/-- **Every function on the formal space of the couplings is linear to first order.** Let `J` be an
ideal of the parameters whose square is zero, let `x - n` and `y - n` have coefficients in `J`, and
let `z = x + q (y - n)` with an even parameter `q`. Then the values of the function at these four
couplings satisfy the same relation. -/
theorem affine (Φ : FormalFunction F P N) (J : Infinitesimals P) {q : R} (hq : P.parity q = q)
    {n x y z : F.SpaceAt P (H+T)} (hx : x.val - n.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hy : y.val - n.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hz : AffineRelation q n.val x.val y.val z.val) :
    AffineRelation q (eval n Φ) (eval x Φ) (eval y Φ) (eval z Φ) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := F.exists_quadruple J hq hx hy hz
  -- the parameters as constant quadruples
  let c : Change P (AffineTest.params J hq) :=
    { alg :=
        { toFun := fun r => ⟨fun _ => r, J.const q r⟩
          map_zero' := rfl
          map_one' := rfl
          map_add' := fun _ _ => rfl
          map_mul' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      ideal := fun _ hr _ => hr
      graded := fun _ => rfl
      hbar := rfl }
  have h5 (k : AffineTest.Corner) (m : F.SpaceAt P (H+T))
      (h : transport F (AffineTest.project J hq k) l = m) :
      eval m Φ = (AffineTest.project J hq k).alg.toLinearMap.lTensor N (Φ.value c l) := by
    rw [Φ.natural c (AffineTest.project J hq k) l, h]
    rfl
  rw [h5 _ _ h1, h5 _ _ h2, h5 _ _ h3, h5 _ _ h4]
  induction Φ.value c l using TensorProduct.inductionOn with
  | add X Y hX hY =>
    rw [map_add, map_add, map_add, map_add]
    exact hX.add hY
  | tmul m r => exact AffineRelation.tmul (J := J) r.prop m

end FormalFunction

end HTProof.Pairing
end
