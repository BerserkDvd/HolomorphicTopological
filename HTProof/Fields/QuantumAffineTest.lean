module

public import HTProof.Fields.EvenParameter
public import HTProof.Fields.QuantumOddSum

/-!
# D5. Square-zero tests of natural functions

Four coefficients satisfying the affine relation on an infinitesimal
ideal form a parameter algebra. Its projections are admissible changes
of parameters. This lets us deduce exact first-order linearity from
naturality alone, including multiplication by an even dual number.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open Operator Operator.PairingData TensorProduct

namespace AffineTest

inductive Corner | origin | first | second | result
open Corner

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  (J : Infinitesimals P) {r : R} (he : P.parity r = r)

def square (he : P.parity r = r) : Subalgebra ℂ (Corner → R) where
  carrier := {f | J.Affine r (f origin) (f first) (f second) (f result)}
  add_mem' := by
    intro x y hx hy
    change J.Affine r _ _ _ _
    simp only [Pi.add_apply]
    exact ⟨by rw [add_sub_add_comm]; exact add_mem hx.left hy.left,
      by rw [add_sub_add_comm]; exact add_mem hx.right hy.right,
      by rw [hx.value,hy.value,add_sub_add_comm,mul_add,add_add_add_comm]⟩
  mul_mem' := fun hx hy => Infinitesimals.Affine.mul hx hy (P.commute_even he)
  algebraMap_mem' := fun z => J.const r (algebraMap ℂ R z)

def parity : ↥(square J he) →ₐ[ℂ] ↥(square J he) where
  toFun x := ⟨fun i => P.parity (x.val i),by
    have hx : J.Affine r _ _ _ _ := x.prop
    exact ⟨by rw [← map_sub]; exact J.stable _ hx.left,
      by rw [← map_sub]; exact J.stable _ hx.right,
      by dsimp only; rw [hx.value,map_add,map_mul,map_sub,he]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  commutes' c := Subtype.ext (funext fun _ => P.parity.commutes c)

def ideal : Ideal ↥(square J he) where
  carrier := {x | ∀ i, x.val i ∈ P.ideal}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hx hy i => add_mem (hx i) (hy i)
  smul_mem' := fun _ _ hy i => Ideal.mul_mem_left _ _ (hy i)

theorem power (n : ℕ) (x : ↥(square J he)) (hx : x ∈ ideal J he ^ n) :
    ∀ i, x.val i ∈ P.ideal ^ n := by
  induction n generalizing x with
  | zero => simp [Submodule.pow_zero,Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · exact fun a ha b hb i => Ideal.mul_mem_mul (ih _ ha i) (hb i)
    · exact fun _ _ ha hb i => add_mem (ha i) (hb i)

def params (he : P.parity r = r) : Parameters ↥(square J he) where
  parity := parity J he
  invol x := Subtype.ext (funext fun _ => P.invol _)
  graded := by
    intro p q x y hx hy
    apply Subtype.ext
    funext i
    exact P.graded (p := p) (q := q) (x := x.val i) (y := y.val i)
      (congrArg (fun z : ↥(square J he) => z.val i) hx)
      (congrArg (fun z : ↥(square J he) => z.val i) hy)
  ideal := ideal J he
  stable := fun _ hx i => P.stable _ (hx i)
  bound := P.bound
  nil := by
    rw [eq_bot_iff]
    intro x hx
    apply Ideal.mem_bot.mpr
    apply Subtype.ext
    funext i
    have hi := power J he _ x hx i
    rw [P.nil,Ideal.mem_bot] at hi
    exact hi
  hbar := ⟨fun _ => P.hbar,J.const _ _⟩
  central x := Subtype.ext (funext fun i => (P.central (x.val i)).eq)
  even := Subtype.ext (funext fun _ => P.even)

def project (he : P.parity r = r) (i : Corner) : Change (params J he) P where
  alg := {
    toFun := fun x => x.val i
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  ideal := fun _ hx => hx i
  graded := fun _ => rfl
  hbar := rfl

end AffineTest

end HTProof.Pairing.Quantum
end
