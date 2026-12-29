module

public import HTProof.Fields.QuadraticComposition
public import HTProof.Fields.MatchingLetters

/-!
# The quadratic identities, summed over the matchings

Layer F, for statement D1 of `SPEC.md`, section 5. For a list of letters at the vertices the sum
`nestedSum` runs over the sets `B` of vertices, over the matchings of letters at the vertices in
`B`, and over the matchings of the remaining letters, such that both graphs are Laman graphs. Each
term is the value of the two successive contractions, with the powers of the loop parameter and the
signs of the quadratic identities U7. The factor `c p` of a matching `p` of all these pairs is
arbitrary but without derivatives.

* `nestedSum_eq`: this is the sum over the matchings `p` of all letters and over the ways to divide
  the pairs of `p` by a set `B`.
* `quadratic_pairings`, `nestedSum_zero`: the sum is a sum of total derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n l H T : ℕ} {w : Fin l → Fin (n+1)}
variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
variable (L : Letters d l) (c : Matching w → A) (P : Jets (Fin l) H)

/-- The value of the two successive contractions for the matching `p` and the set `B` of vertices,
with the factor `c p`. -/
noncomputable def pairValue (T : ℕ) (B : Finset (Fin (n+1))) (p : Matching w) : A :=
  c p * (freeLetters p L).realize
    (compose (freeOwner p) B (graph p) T (arrange p P))

/-- **The sum over the pairs of successive matchings**, first of letters at the vertices in `B` and
then of the remaining letters, with the powers of the loop parameter and the signs of the quadratic
identities. -/
noncomputable def nestedSum (T : ℕ) (hbar : A) : A :=
  ∑ B : Finset (Fin (n+1)), ∑ a : Inside w B, ∑ b : Outside B a.val,
    if acceptsPair B H T (fun _ F => F.Laman H T) a b then
      hbar ^ loops B.card a.val.val.card *
        (hbar ^ loops (Bᶜ.card + 1) b.val.val.card *
          (blockSign (graph (glue B ⟨a,b⟩)) B (H+T) • pairValue L c P T B (glue B ⟨a,b⟩)))
    else 0

/-- The sum over the pairs of successive matchings is a sum over the matchings `p` of all letters
and over the sets `B` which divide `p`. -/
theorem nestedSum_eq (hd : 0 < H + T) (hbar : A) :
    nestedSum L c P T hbar =
      ∑ p : Matching w, ∑ B, if accepts (graph p) B H T (fun _ F => F.Laman H T) then
        hbar ^ loops (n+1) p.val.card *
          ((graph p).insertionSign B (H+T) • pairValue L c P T B p) else 0 := by
  rw [nestedSum, Finset.sum_comm (s := (Finset.univ : Finset (Matching w)))]
  exact Finset.sum_congr rfl fun B _ =>
    (signed_sum_cut B hd (fun _ F => F.Laman H T) hbar (pairValue L c P T B)).symm

/-- The powers of an element without derivatives have no derivatives. -/
theorem derivative_const_pow (hbar : A) (hh : ∀ a, d.D a hbar = 0) (k : ℕ) (a : Fin H) :
    d.D a (hbar ^ k) = 0 := by
  induction k with
  | zero =>
    have h := d.leibniz a 1 1
    simp only [one_mul, mul_one] at h
    rw [pow_zero]
    exact add_left_cancel (show d.D a 1 + d.D a 1 = d.D a 1 + 0 by rw [← h,add_zero])
  | succ k ih => rw [pow_succ, d.leibniz, ih, hh, zero_mul, mul_zero, add_zero]

/-- **The sum over the pairs of successive matchings is a sum of total derivatives.** There is no
condition on the polynomial `P` in the derivatives of the letters. -/
theorem quadratic_pairings (hd : 0 < H + T) (hbar : A)
    (hh : ∀ a, d.D a hbar = 0) (hc : ∀ p a, d.D a (c p) = 0) :
    nestedSum L c P T hbar ∈ outputDerivatives d := by
  rw [nestedSum_eq L c P hd]
  refine Submodule.sum_mem _ fun p _ => ?_
  have hv := (freeLetters p L).realize_mem
    (quadratic_composition (freeOwner p) (graph p) hd (arrange p P))
  have h := mul_constant_mem (derivative_const_pow hbar hh (loops (n+1) p.val.card))
    (mul_constant_mem (hc p) hv)
  rw [map_sum, Finset.mul_sum, Finset.mul_sum] at h
  convert h using 1
  refine Finset.sum_congr rfl fun B _ => ?_
  split <;> simp [pairValue]

/-- The class of the sum `nestedSum` modulo total derivatives is zero. -/
theorem nestedSum_zero (hd : 0 < H + T) (hbar : A)
    (hh : ∀ a, d.D a hbar = 0) (hc : ∀ p a, d.D a (c p) = 0) :
    (Submodule.Quotient.mk (nestedSum L c P T hbar) : A ⧸ outputDerivatives d) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr (quadratic_pairings L c P hd hbar hh hc)

end HTProof.Pairing
