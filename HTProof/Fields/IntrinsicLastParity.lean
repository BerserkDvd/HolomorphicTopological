module

public import HTProof.Fields.IntrinsicCutOutput
public import HTProof.Fields.IntrinsicResidual

/-!
# Coefficients and parities at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The result of a matching of the letters at a
contracted set of vertices is placed at the last vertex of a graph with the words `x` at the other
vertices. The coefficients of the words `x` have to be moved past the letters at the last vertex. If
they have the parity `d`, this gives the sign `(-1)^d` for each odd letter, which is contained in
the coefficient `Marked.crossed d c`.

* `last_cross`: the multiplication of the amplitude by a coefficient `z` on the right.
* `output_pos`: if the result of a matching is not zero, some letter remains.
* `output_cross`: the number of the odd letters which a matching with a nonzero result leaves has
  the parity of `rootDegree E Finset.univ h t r s + 1 + ∑ i, u i`, where `u i` are the parities of
  the coefficients of the words. So the sign is the same for all matchings.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 170000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial

/-- The amplitude with the coefficient `Marked.crossed d c` of the words `x`, multiplied by `z` on
the right. The result has the coefficient `c * z` and the sign for moving `c`, of parity `d`, past
the odd letters `a` at the last vertex. -/
theorem last_cross (d : ℕ) (c z : R) (P : Jets (Fin l) (h+r)) :
    times z (last G A φ ℏ L D x (Marked.crossed d c) a P) =
      interchange d (oddPlaces (Sum.elim G.odd A.odd) a).card •
        last G A φ ℏ L D x (fun _ => c*z) a P := by
  simp only [last,LinearMap.comp_apply,amplitude,LinearMap.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matching_eq,matching_eq]
  split
  · rw [map_smul,times_tmul,Marked.crossed,mul_smul_comm,smul_mul_assoc,mul_assoc,
      TensorProduct.tmul_smul,smul_comm (_ * wickFactor _ _ _)]
  · rw [map_zero,smul_zero]

variable (E : Finset (Fin (k+1))) (hc : 0 < r+s) {w : Fin l → Fin (k+1)}
  (u : Fin (k+1) → ℕ) (q : Matching w) (P : Jets (Fin l) (h+r))

/-- A matching with a nonzero result leaves a letter. -/
theorem output_pos (hp : output G A E hc a q P ≠ 0) : 0 < (unused q).card := by
  by_contra hn
  have hh : ¬(unused q).Nonempty := mt Finset.card_pos.mpr hn
  simp [output,hh] at hp

/-- **The sign for moving a coefficient of parity `d` past the letters which a matching leaves.** It
depends only on the parities `u` of the coefficients of the words, not on the matching. -/
theorem output_cross (ht : 0 < h+t) (he : E.Nonempty) (d : ℕ)
    (hu : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (width E h t r s))
    (hp : output G A E hc a q P ≠ 0) :
    interchange d (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel q)).card =
      interchange d (rootDegree E Finset.univ h t r s + 1 + ∑ i, u i) := by
  have hw : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A E w a) q ≠ 0 := by
    intro hz
    simp [output,hz] at hp
  have hx : Graph.Defect.Intrinsic.tau E (graph q) (colors E w a q) Finset.univ h t r s = 0 := by
    by_contra hq
    simp [output,Transfer.faceScalar,hq] at hp
  have ha := Intrinsic.output_parity G A E a q hw ht he hx u hu
  have hr : rootDegree E Finset.univ h t r s = h+t := by simp [rootDegree,he]
  rw [hr]
  apply parity_mul (x := d) rfl
  rw [pow_add _ (h+t+1),← ha,pow_add,mul_assoc,negOne_sq,mul_one]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
