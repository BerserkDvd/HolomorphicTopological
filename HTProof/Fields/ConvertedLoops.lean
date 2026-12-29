module

public import HTProof.Fields.ConvertedDirections
public import HTProof.Fields.OddSymmetry

/-!
# The converted theory in every dimension

Layers F and D, for statement D22 of `SPEC.md`. In `ConvertedDirections.lean` two topological
directions of a theory on `ℂ^H × ℝ^T` become one holomorphic direction. The converted theory lives
on `ℂ^H' × ℝ^T'` with `H' + T' + 1 = H + T`, for example `H' = H+1` and `T' = T-2`. Its density is
`F_κ = F_0 + κ K`, where `F_0 = ∑_j b_j 𝒬 X^j`, and `K` is the kinetic term of the new direction.
If a topological direction is left, the brackets of `F_0` have no terms with loops. For `T' = 0`
they can have terms with one loop. Here it is proved that these terms cancel. So the converted
theory exists in every dimension. Apart from the matrix `ω`, which exists if the pairing of the old
theory is nondegenerate, the only condition is `𝒬² = 0` on the fields of the old theory, and this
follows from the classical master equation (`PairingData.fieldVariation_square`).

* `PairingData.converted_zero_consistent`: `F_0` defines a theory.
* `PairingData.converted_consistent`: `F_κ` defines a theory for every `κ`.
* `PairingData.Consistent.converted`: this holds if the old theory exists.
* `PairingData.converted_eta`: the coefficient of the kinetic term can be a parameter which is
  independent of the coupling parameter.

**Sources.** For `T' ≥ 1` there is no anomaly at one loop by Gwilliam–Rabinovich–Williams
(arXiv:2107.06734, Theorem 5.1). For `T' = 0` existence is known in Costello's formalism for the
Poisson sigma model on a flat surface (Li, arXiv:1612.01292, Proposition 3.27, with a sketch of the
proof), four-dimensional Chern–Simons theory (Costello, arXiv:1303.2632, Theorem 5.2.1, for
semisimple Lie algebras), Poisson BF theory (Elliott–Williams, arXiv:2008.02302, Lemma 3.6) and
twists of four-dimensional `N=2` and `N=4` gauge theories (Costello, arXiv:1111.4234, Corollary
16.6.3, for the holomorphic twists of the pure theories of a simple group). For these twists the
loops cancel in pairs, as here: Saberi–Williams (arXiv:1910.04120, Proposition 7.1, and cases (I)
and (II) in the proof of Proposition 7.7) for the holomorphic twist of `N=2` theories with matter,
Gwilliam–Rabinovich–Williams (Proposition 6.5) for the twists of the pure `N=2` theory, and
Elliott–Gwilliam–Williams (arXiv:2108.13392, Propositions 3.10 and 3.12) for those of the `N=4`
theory.

**The proof.** Up to total derivatives (`PairingData.localClass_dzPart`) the density `F_0` is `δ W`,
where `W = F(X)` is the old density, and `δ X^k = ∑_a ⟨φ^k, φ^a⟩ b_a`, `δ b_a = 0`. This vector
field preserves the pairing, because `⟨δ X^k, X^l⟩` and `-(-1)^|k| ⟨X^k, δ X^l⟩` are both equal to
`⟨φ^k, φ^l⟩` (`PairingData.dzSymmetry`). The fields `X^k` have no pairings among themselves. So
`OddSymmetry.consistent_iff` applies.

The cancellation has the following meaning. In the graph of a matching with one loop direct every
edge from the momentum to the field `X`. Then exactly one edge starts at every vertex. A connected
graph with one loop has two such choices of the directions. They differ in the direction of the
loop, and their contributions cancel. In superfields the reason is that every edge has a factor
`dz_i - dz_j`, where `i` and `j` are its vertices. Along a closed loop these one-forms add up to
zero, so their product is zero. For two vertices this is the argument of Li. (This explanation is
not formalized.)
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct
open scoped Classical

namespace Operator

namespace PairingData

/-! ### The converted theory -/

section Converted

variable {ι R : Type} [Fintype ι] [Ring R] [Algebra ℂ R] {H T H' T' : ℕ} {G : PairingData ι H T}

/-- The parity of `m`, if two parities add up to the parity of `m+1`. -/
theorem odd_of_parity {x y : Bool} {m : ℕ} (h : (-1 : ℂ) ^ (x.toNat + y.toNat) = (-1) ^ (m + 1)) :
    decide (Odd m) = !(x ^^ y) := by
  rcases Nat.even_or_odd m with he | he
  · rw [he.add_one.neg_one_pow] at h
    rw [decide_eq_false (Nat.not_odd_iff_even.mpr he)]
    cases x <;> cases y <;> first | rfl | exact absurd h (by norm_num)
  · rw [he.add_one.neg_one_pow] at h
    rw [decide_eq_true he]
    cases x <;> cases y <;> first | rfl | exact absurd h (by norm_num)

/-- **The vector field `δ X^k = ∑_a ⟨φ^k, φ^a⟩ b_a`, `δ b_a = 0`** on the fields of the converted
theory is an odd linear symmetry of the pairing. -/
def dzSymmetry (hG : G.fields.Compatible) (hd : H' + T' + 1 = H + T) (h : 0 < H' + T') :
    (cotangent H' T' G.odd).OddSymmetry where
  matrix := Sum.elim (fun k => Sum.elim (fun _ => 0) (G.pair k)) fun _ _ => 0
  odd i j h0 := by
    rcases i with k | k
    · rcases j with a | a
      · exact absurd rfl h0
      · have h1 := G.parity k a h0
        rw [show H + T - 1 = H' + T' - 1 + 1 by omega] at h1
        change (G.odd a ^^ decide (Odd (H' + T' - 1))) ≠ G.odd k
        rw [odd_of_parity h1]
        cases G.odd k <;> cases G.odd a <;> decide
    · exact absurd rfl h0
  square i k := by rcases i with i | i <;> simp
  pair i j := by
    rcases i with k | k <;> rcases j with l | l
    · have hc : G.pair l k = (-1 : ℂ) ^ (H + T) * exchange G.odd k l * G.pair k l := hG k l
      suffices h1 : G.pair k l + (-1) ^ (G.odd k).toNat * (G.pair l k * ((-1) ^ (H' + T') *
          exchange (cotangentOdd H' T' G.odd) (.inl k) (.inr k))) = 0 by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h1
      rw [hc]
      by_cases h0 : G.pair k l = 0
      · rw [h0, mul_zero, zero_mul, mul_zero, zero_add]
      · have h1 := G.parity k l h0
        rw [show H + T - 1 = H' + T' - 1 + 1 by omega] at h1
        have h2 : exchange (cotangentOdd H' T' G.odd) (.inl k) (.inr k) =
            (-1) ^ ((G.odd k).toNat * (G.odd k ^^ decide (Odd (H' + T' - 1))).toNat) :=
          exchange_eq _ _ _
        have h3 : (-1 : ℂ) ^ (G.odd k).toNat * (exchange G.odd k l *
            exchange (cotangentOdd H' T' G.odd) (.inl k) (.inr k)) = 1 := by
          rw [h2, exchange_eq, odd_of_parity h1]
          cases G.odd k <;> cases G.odd l <;> norm_num
        rw [← hd, pow_succ]
        linear_combination -G.pair k l * h3 - G.pair k l * ((-1) ^ (G.odd k).toNat *
          (exchange G.odd k l * exchange (cotangentOdd H' T' G.odd) (.inl k) (.inr k))) *
            negOne_sq (H' + T')
    · simp
    · simp
    · simp

/-- The images of the fields are the components along `dz`. -/
theorem dzSymmetry_value (hG : G.fields.Compatible) (hd : H' + T' + 1 = H + T)
    (h : 0 < H' + T') : (dzSymmetry hG hd h).value = dzPart G H' T' := by
  funext i
  rcases i with k | a
  · simp only [OddSymmetry.value, dzSymmetry, dzPart, Sum.elim_inl, Fintype.sum_sum_type, zero_smul,
      Finset.sum_const_zero, zero_add, Sum.elim_inr]
  · simp only [OddSymmetry.value, dzSymmetry, dzPart, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero]

variable (K : G.Kinetic) (u : Fin H ↪ Fin H') (z : Fin H') (hd : H' + T' + 1 = H + T)
  {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)

/-- **The density `∑_j b_j 𝒬 X^j` defines a theory**, in every dimension. The only condition is
`𝒬² = 0` on the fields of the old theory. -/
theorem converted_zero_consistent (hG : G.fields.Compatible)
    (hQ : ∀ j, G.evolution (G.fieldVariation F) (G.fieldVariation_parity (by omega) hF)
      (G.fieldVariation F j) = 0) :
    (cotangent H' T' G.odd).Consistent (converted K u z hd hF 0).density := by
  let D := converted K u z hd hF 0
  have hT : 0 < H' + T' := Nat.add_pos_left z.pos T'
  refine ((dzSymmetry hG hd hT).consistent_iff (S := Set.range Sum.inl) ?_ hT
    (cotangent_compatible H' T' G.odd) (intoConverted_base _ u T' F) ?_ (D.density_parity hT)
      ?_).mpr ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rfl
  · rw [hd]
    exact hF.intoConverted u T'
  · refine (localClass_dzPart K u z hd hF).symm.trans ?_
    simp only [OddSymmetry.variation, dzSymmetry_value]
  · rw [D.selfBracket_density hT, D.charge_density (converted_charge K u z hd hF hQ 0),
      show D.W = 0 from zero_smul _ _, map_zero, map_zero, smul_zero]

/-- **The converted theory exists in every dimension.** Let `𝒬² = 0` on the fields of the old
theory. Then the density `F_κ` defines a theory for every coefficient `κ` of the kinetic term. -/
theorem converted_consistent (hG : G.fields.Compatible)
    (hQ : ∀ j, G.evolution (G.fieldVariation F) (G.fieldVariation_parity (by omega) hF)
      (G.fieldVariation F j) = 0) (κ : ℂ) :
    (cotangent H' T' G.odd).Consistent (converted K u z hd hF κ).density :=
  (converted_consistent_iff K u z hd hF hG 0 κ).mp (converted_zero_consistent K u z hd hF hG hQ)

/-- **The converted theory exists if the old theory exists.** By `exists_kinetic` this applies to
every theory with a nondegenerate pairing. -/
theorem Consistent.converted (h : G.Consistent F) (κ : ℂ) :
    (cotangent H' T' G.odd).Consistent (PairingData.converted K u z hd h.homogeneous κ).density :=
  converted_consistent K u z hd h.homogeneous h.compatible
    (G.fieldVariation_square h.pos h.compatible h.homogeneous h.classical) κ

/-- **An independent coefficient of the kinetic term**, in every dimension. Let `𝒬² = 0` on the
fields of the old theory. To the density `∑_j b_j 𝒬 X^j` with a small even parameter `x` one can add
the kinetic term with any small even parameter `k`. -/
theorem converted_eta (hG : G.fields.Compatible)
    (hQ : ∀ j, G.evolution (G.fieldVariation F) (G.fieldVariation_parity (by omega) hF)
      (G.fieldVariation F j) = 0) (P : Parameters R) {x k : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k) :
    (cotangent H' T' G.odd).eta (Nat.add_pos_left z.pos T') (cotangent_compatible H' T' G.odd) P
      ((cotangent H' T' G.odd).coupling P ((converted K u z hd hF 0).density_parity
        (Nat.add_pos_left z.pos T')) hx hx' +
          (cotangent H' T' G.odd).coupling P (kineticTerm_parity K z hd) hk hk') = 0 :=
  converted_eta_of_zero K u z hd hF P hx hx' hk hk' hG
    (converted_zero_consistent K u z hd hF hG hQ)

end Converted

end PairingData

end Operator

end HTProof.Pairing
end
