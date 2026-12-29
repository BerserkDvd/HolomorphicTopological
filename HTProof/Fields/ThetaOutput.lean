module

public import HTProof.Fields.GradedCoupling
public import HTProof.Fields.OutputParity

/-!
# Multiplying the inner bracket by an odd element

Layers F and D, statements F1 and D1. Put an odd element z on
the left of an actual output word. This moves z through the free
fields before left multiplication on the tensor coefficient. The
result is right multiplication by z with sign (-1)^(d+1).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {R M N ι : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {n k l H T : ℕ} {w : Fin l → Fin (n+1)}

def OddAgainst (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (z : R) : Prop :=
  ∀ i, z * r i = (-1 : ℂ)^(t i) • (r i * z)

theorem odd_collect (f t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (z : R)
    (hz : OddAgainst t r z) (B : Finset (Fin (n+1))) :
    z * collect f t r B = (-1 : ℂ)^(∑ i ∈ B, t i) • (collect f t r B * z) := by
  have hm (u : List (Fin (n+1))) :
      z * (u.map r).prod = (u.map fun i => (-1 : ℂ)^t i).prod • ((u.map r).prod * z) := by
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← mul_assoc,hz,
        smul_mul_assoc,mul_assoc,ih,mul_smul_comm,← mul_assoc,mul_smul]
  rw [collect,mul_smul_comm,hm,indices_prod,Finset.prod_pow_eq_pow_sum,
    smul_mul_assoc,smul_comm]

theorem carry_right (g : M →ₗ[ℂ] N ⊗[ℂ] R) (z : R) (x : M ⊗[ℂ] R) :
    LoopPolynomial.carry g (times z x) = times z (LoopPolynomial.carry g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y r => rw [times_tmul,LoopPolynomial.carry_tmul,LoopPolynomial.carry_tmul,times_product]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h z : R) {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (P : Jets (Fin (sectionSet w B).card) H)

def selectedOutput :=
  let f := count (oddPlaces G.odd a) w
  let i := B.orderEmbOfFin hB
  G.gradedOutput (f ∘ i) (t ∘ i) (r ∘ i) (a ∘ sectionLabel w B) h q P

def thetaOutput :=
  (-1 : ℂ)^(oddPlaces G.odd (a ∘ sectionLabel w B ∘ freeLabel q)).card •
    (LinearMap.mulLeft ℂ z).lTensor _ (G.selectedOutput a t r h q P)

theorem thetaOutput_eq (hd : 0 < H+T)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T)) (hz : OddAgainst t r z)
    (hh : Commute h z) :
    G.thetaOutput a t r h z q P =
      (-1 : ℂ)^(H+T+1) • times z (G.selectedOutput a t r h q P) := by
  unfold thetaOutput selectedOutput gradedOutput loopOutput
  dsimp only
  rw [collect_restrict,times_tmul,LinearMap.lTensor_tmul,times_tmul,LinearMap.mulLeft_apply]
  by_cases hn : G.output (a ∘ sectionLabel w B) 1 q P = 0
  · simp [hn]
  rw [← mul_assoc,← (hh.pow_left _).eq,mul_assoc,odd_collect _ _ _ _ hz,
    mul_smul_comm,TensorProduct.tmul_smul,smul_smul,← pow_add,
    G.selected_parity a t q P hd hp hn,mul_assoc]

end Operator.PairingData
end HTProof.Pairing
end
