module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.EvenCoupling

/-!
# Brackets with homogeneous coupling coefficients

Layer F, statement F2. For prescribed field degrees f and parameter
degrees t, move each parameter past the subsequent fields and keep
the order of the parameters. This scalar extension is linear on
the quotient at fixed word lengths. The field degrees used on a
word are the numbers of its odd letters, taken modulo two.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {R S M N ι : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {n k l H T : ℕ} {w : Fin l → Fin (n+1)}

theorem times_smul (z : ℂ) (r : R) (m : M ⊗[ℂ] R) :
    times (z • r) m = z • times r m := by
  induction m using TensorProduct.inductionOn with
  | tmul x t => rw [times_tmul,times_tmul,mul_smul_comm,TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]

/-- Only the loop weight has to commute with the exterior
coefficients. The two products of coefficients stay in order. -/
theorem carry_order (g : M →ₗ[ℂ] N ⊗[ℂ] R) (x : M) (r s h : R) (hh : Commute h r) :
    LoopPolynomial.carry ((times r).comp g) (x ⊗ₜ[ℂ] (h * s)) =
      times (r * s) (LoopPolynomial.carry g (x ⊗ₜ[ℂ] h)) := by
  rw [LoopPolynomial.carry_tmul,LoopPolynomial.carry_tmul,LinearMap.comp_apply,
    times_product,times_product,← mul_assoc,← hh.eq,mul_assoc]

namespace Operator.PairingData

variable (G : PairingData ι H T) (f t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  (a : Fin l → ι) (h : R) (hw : Monotone w) (hd : 0 < H+T)

def gradedOutput (p : Matching w) (P : Jets (Fin l) H) :=
  times (collect f t r Finset.univ) (G.loopOutput a p P h)

def gradedBracket : Inputs G.odd w H →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  (times (collect f t r Finset.univ)).comp (G.loopBracket h hw hd)

theorem gradedBracket_word (P : Jets (Fin l) H) :
    G.gradedBracket f t r h hw hd (inputWord G.odd w a P) =
      ∑ p : Matching w,
        (G.realizeClass (a ∘ freeLabel p)).rTensor R (G.gradedOutput f t r a h p P) := by
  simp only [gradedBracket,LinearMap.comp_apply,loopBracket_word,map_sum,gradedOutput,map_times]

theorem gradedBracket_map (φ : R →ₐ[ℂ] S) (x : Inputs G.odd w H) :
    φ.toLinearMap.lTensor _ (G.gradedBracket f t r h hw hd x) =
      G.gradedBracket f t (φ ∘ r) (φ h) hw hd x := by
  rw [gradedBracket,gradedBracket,LinearMap.comp_apply,LinearMap.comp_apply,
    times_map,loopBracket_map,collect_map]

theorem gradedBracket_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hr : ∀ i, r i ∈ I)
    (hn : b ≤ n+1) : G.gradedBracket f t r h hw hd = 0 := by
  apply LinearMap.ext
  intro x
  rw [gradedBracket,collect_cutoff _ _ _ hb hr hn,LinearMap.comp_apply,times_zero,
    LinearMap.zero_apply]

end Operator.PairingData
end HTProof.Pairing
end
