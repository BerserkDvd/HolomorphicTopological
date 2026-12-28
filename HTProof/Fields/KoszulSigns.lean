module

public import Mathlib.Basic.Complex.Basic

/-!
# Signs of permutations of two homogeneous factors

Layer F, F1. Interchanging factors of degrees a and b introduces the sign
(-1)^(a*b). Its square is one.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open scoped Classical

def interchange (a b : ℕ) := (-1 : ℂ) ^ (a*b)

theorem interchange_add (a b c : ℕ) :
    interchange a (b+c) = interchange a b * interchange a c := by
  rw [interchange,interchange,interchange,mul_add,pow_add]

theorem negOne_sq (a : ℕ) : (-1 : ℂ)^a * (-1 : ℂ)^a = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem interchange_sq (a b : ℕ) : interchange a b * interchange a b = 1 := negOne_sq _

end HTProof.Pairing.Koszul
end
