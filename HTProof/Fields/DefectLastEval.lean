module

public import HTProof.Fields.DefectIsolate
public import HTProof.Fields.DefectLastRule

/-!
# The word at the last vertex and the coefficients of the other vertices

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). In the product of the coefficients
of the vertices the coefficients of the first `n` vertices pass the letters at the last vertex. The
sign depends on the number of the odd letters there (`crossed`, `last_cross`). If the word at the
last vertex is the output of a matching, the parity of this number is known. It is given by the
dimension of the plane of the new vertex and the parities of the coefficients (`output_degree`,
`output_cross`). So the sign is the same for all matchings.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect LoopPolynomial

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R)

/-- The value of `bulkMap` on the class of a polynomial `P` in the derivatives of the letters `a i`
is the value of `last` on `P`. -/
theorem bulkMap_class (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D)
    (a : Fin l → ι) (hl : 0 < l) (P : Jets (Fin l) (h+r)) :
    bulkMap G φ ℏ L D x b hG hc hL hn hd hu (G.realizeClass a (jetClass _ _ P)) =
      last G φ ℏ L D x b a P := by
  rw [← separate_sum P,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul]
  exact congrArg (P.coeff m.val • ·) (bulkMap_word G φ ℏ L D x b hG hc hL hn hd hu
    ⟨l,hl,a,separate m.val⟩)

/-- The coefficient `c` with the sign for moving an element of parity `d` past `i` odd letters. -/
def crossed (d : ℕ) (c : R) (i : ℕ) : R := interchange d i • c

/-- The amplitude with the coefficient `crossed d c`, multiplied on the right by a coefficient `z`,
is the amplitude with the coefficient `c z`, up to the sign for moving an element of parity `d` past
the letters at the last vertex. -/
theorem last_cross (d : ℕ) (c z : R) (a : Fin l → ι) (P : Jets (Fin l) (h+r)) :
    times z (last G φ ℏ L D x (crossed d c) a P) =
      interchange d (oddPlaces G.odd a).card • last G φ ℏ L D x (fun _ => c*z) a P := by
  simp only [last,LinearMap.comp_apply,amplitude,LinearMap.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [matchingAmplitude_eq,matchingAmplitude_eq]
  split
  · rw [map_smul,times_tmul,crossed,mul_smul_comm,smul_mul_assoc,mul_assoc,
      TensorProduct.tmul_smul,smul_comm (wickFactor _ _ _)]
  · rw [map_zero,smul_zero]

variable (E : Finset (Fin (k+1))) (hc : 0 < r+s) {w : Fin l → Fin (k+1)}
  (a : Fin l → ι) (u : Fin (k+1) → ℕ) (q : Matching w) (P : Jets (Fin l) (h+r))

/-- If the output of a matching is not zero, a letter is left over. -/
theorem output_pos (hp : output G E hc a q P ≠ 0) : 0 < (unused q).card := by
  by_contra hn
  have hh : ¬(unused q).Nonempty := mt Finset.card_pos.mpr hn
  simp [output,hh] at hp

/-- **The parity of the output of a matching.** If the output is not zero, the odd letters which are
left over and the coefficients have together the parity of the dimension of the plane of the new
vertex plus one. -/
theorem output_degree
    (hu : Profile (count (oddPlaces G.odd a) w) u (width E h t r s))
    (hp : output G E hc a q P ≠ 0) :
    (-1 : ℂ)^((oddPlaces G.odd (a ∘ freeLabel q)).card + ∑ i, u i) =
      (-1 : ℂ)^(rootDegree E Finset.univ h t r s + 1) := by
  have ht : Graph.Defect.tau E (graph q) Finset.univ h t r s = 0 := by
    by_contra ht
    simp [output,insert_zero _ _ _ _ hc ht] at hp
  have he : EdgeParity (oddPlaces G.odd a) (rankOf q) (h+r+(t+s)) := by
    refine rank_parity _ _ q (G.fields.pair_parity a) ?_
    intro hz
    simp [output,wickFactor,hz] at hp
  erw [G.fields.free_odd a q]
  exact Pairing.Defect.output_parity E q _ u (by omega) ht he hu

/-- The sign for moving an element of parity `d` past the output of a matching depends only on the
plane of the new vertex and on the parities of the coefficients. -/
theorem output_cross (d : ℕ)
    (hu : Profile (count (oddPlaces G.odd a) w) u (width E h t r s))
    (hp : output G E hc a q P ≠ 0) :
    interchange d (oddPlaces G.odd (a ∘ freeLabel q)).card =
      interchange d (rootDegree E Finset.univ h t r s + 1 + ∑ i, u i) := by
  have ha := output_degree G E hc a u q P hu hp
  apply parity_mul (x := d) rfl
  rw [pow_add _ (rootDegree _ _ _ _ _ _ + 1),← ha,pow_add,mul_assoc,negOne_sq,mul_one]

end HTProof.Pairing.Marked
end
