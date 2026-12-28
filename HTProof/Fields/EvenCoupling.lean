module

public import HTProof.Fields.LoopSquare
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Even coefficients of the interaction

Layers F and D, statements F2 and D1. Each word carries its own
coefficient in a commutative complex algebra. The first bracket
uses just the coefficients of the selected inputs. Its output
carries their product into the second bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

section
variable {R M N : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem times_product (r s : R) (z : M ⊗[ℂ] R) :
    times r (times s z) = times (s * r) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x t => rw [times_tmul,times_tmul,times_tmul,mul_assoc]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem times_zero (z : M ⊗[ℂ] R) : times (0 : R) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x t => rw [times_tmul,mul_zero,TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]

theorem map_times (f : M →ₗ[ℂ] N) (r : R) (z : M ⊗[ℂ] R) :
    f.rTensor R (times r z) = times r (f.rTensor R z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x t => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

end

variable {R S M N ι : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {n k l H T : ℕ} {w : Fin l → Fin (n+1)}

theorem carry_times (f : M →ₗ[ℂ] N ⊗[ℂ] R) (r s : R) (z : M ⊗[ℂ] R) :
    LoopPolynomial.carry ((times r).comp f) (times s z) =
      times (s * r) (LoopPolynomial.carry f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x t =>
    rw [times_tmul,LoopPolynomial.carry_tmul,LoopPolynomial.carry_tmul,LinearMap.comp_apply,
      times_product,times_product,mul_comm r,mul_assoc]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

variable (r : Fin (n+1) → R) (B : Finset (Fin (n+1)))

section
omit [Algebra ℂ R]

def innerCoeffs (hB : B.card = k+1) : Fin (k+1) → R :=
  r ∘ B.orderEmbOfFin hB

def outerCoeffs : Fin (Bᶜ.card+1) → R :=
  Fin.snoc (fun i => r (outerVertex B i)) 1

theorem inner_prod (hB : B.card = k+1) :
    ∏ i, innerCoeffs r B hB i = ∏ i ∈ B, r i := by
  rw [← Finset.prod_coe_sort B]
  exact Fintype.prod_equiv (B.orderIsoOfFin hB).toEquiv _ _ (fun _ => rfl)

theorem outer_prod :
    ∏ i, outerCoeffs r B i = ∏ i ∈ Bᶜ, r i := by
  rw [Fin.prod_univ_castSucc,← Finset.prod_coe_sort Bᶜ]
  simp only [outerCoeffs,Fin.snoc_castSucc,Fin.snoc_last,mul_one]
  exact Fintype.prod_equiv (outerVertex B).toEquiv _ _ (fun _ => rfl)

theorem prod_vanishes {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hr : ∀ i, r i ∈ I)
    (hn : b ≤ n+1) : ∏ i, r i = 0 := by
  have hp (C : Finset (Fin (n+1))) : ∏ i ∈ C, r i ∈ I^C.card := by
    induction C using Finset.induction_on with
    | empty => simp
    | insert i C hi h =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
      exact Ideal.mul_mem_mul (hr i) h
  have hz := Ideal.pow_le_pow_right (I := I) hn
  rw [hb] at hz
  apply Ideal.mem_bot.mp
  apply hz
  simpa using hp Finset.univ

end

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (h : R) (hw : Monotone w) (hd : 0 < H+T)

def evenOutput (p : Matching w) (P : Jets (Fin l) H) :=
  times (∏ i, r i) (G.loopOutput a p P h)

def evenBracket : Inputs G.odd w H →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  (times (∏ i, r i)).comp (G.loopBracket h hw hd)

theorem evenBracket_word (P : Jets (Fin l) H) :
    G.evenBracket r h hw hd (inputWord G.odd w a P) =
      ∑ p : Matching w, (G.realizeClass (a ∘ freeLabel p)).rTensor R (G.evenOutput r a h p P) := by
  simp only [evenBracket,LinearMap.comp_apply,loopBracket_word,map_sum,evenOutput,map_times]

theorem evenBracket_map (φ : R →ₐ[ℂ] S) (x : Inputs G.odd w H) :
    φ.toLinearMap.lTensor _ (G.evenBracket r h hw hd x) =
      G.evenBracket (φ ∘ r) (φ h) hw hd x := by
  rw [evenBracket,evenBracket,LinearMap.comp_apply,LinearMap.comp_apply,
    times_map,loopBracket_map,map_prod]
  rfl

theorem evenBracket_permute (P : Jets (Fin l) H) (hG : G.fields.Compatible)
    (ρ : Equiv.Perm (Fin (n+1))) (hp : Parity (oddPlaces G.odd a) w (H+T)) :
    G.evenBracket (r ∘ ρ.symm) h (Tuple.monotone_sort (ρ ∘ w)) hd (G.groupedInput a (ρ ∘ w) P) =
      G.evenBracket r h (Tuple.monotone_sort w) hd (G.groupedInput a w P) := by
  rw [evenBracket,evenBracket,LinearMap.comp_apply,LinearMap.comp_apply,
    G.loopBracket_permute a P h hd hG ρ hp,show ∏ i, (r ∘ ρ.symm) i = ∏ i, r i from ρ.symm.prod_comp r]

theorem evenBracket_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hr : ∀ i, r i ∈ I)
    (hn : b ≤ n+1) : G.evenBracket r h hw hd = 0 := by
  apply LinearMap.ext
  intro x
  rw [evenBracket,prod_vanishes r hb hr hn,LinearMap.comp_apply,times_zero,LinearMap.zero_apply]

end Operator.PairingData

end HTProof.Pairing
end
