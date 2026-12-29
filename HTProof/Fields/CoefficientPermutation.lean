module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.InputPermutation

/-!
# Renumbering words with homogeneous coefficients

Layers F and D, statements F1 and D1. The change of coefficient
order and the change of the field crossing sign account together
for the signs of the vertex permutation on the total words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n d : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
  (f t : Fin n → ℕ) (r : Fin n → R) (π : Equiv.Perm (Fin n))

def fieldMove : ℂ := ∏ i, ∏ j, inversion π i j ^ (f i * f j)

theorem crossing_permute (d : ℕ) :
    koszulPairs (crossing f t d) (List.ofFn π.symm) =
      (fieldMove f π * permSign π d) *
        koszulPairs (fun i j => interchange ((t ∘ π.symm) i) ((f ∘ π.symm) j))
          (indices Finset.univ) := by
  rw [indices_univ,pairs_ofFn,pairs_ofFn,fieldMove,sign_inversions,← Finset.prod_mul_distrib,
    ← Equiv.prod_comp π.symm (fun i => (∏ j, inversion π i j ^ (f i * f j)) *
      ∏ j, inversion π i j ^ d),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib,← Equiv.prod_comp π.symm (fun j =>
    inversion π (π.symm i) j ^ (f (π.symm i) * f j) * inversion π (π.symm i) j ^ d),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hs : interchange d d = (-1 : ℂ)^d := by
    simpa [interchange] using square_sign d 1
  rcases lt_trichotomy i j with h|h|h
  · by_cases k : π.symm j < π.symm i
    · simp [crossing,inversion,h,h.not_gt,k,interchange,show (-1 : ℂ)^(d*d) =
        (-1 : ℂ)^d from hs]
      ring
    · simp [crossing,inversion,h,k]
  · simp [h,inversion]
  · simp [inversion,h,h.not_gt]

theorem collect_permute (hp : TotalParity f t d) (hr : SuperCommutes t r) :
    collect f t r Finset.univ =
      (fieldMove f π * permSign π d) •
        collect (f ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm) Finset.univ := by
  have h : (List.ofFn π.symm).Perm (indices Finset.univ) := by
    rw [indices_univ]
    exact Equiv.Perm.ofFn_comp_perm π.symm id
  have he := perm_pairs r (crossing f t d) (crossing_swap f t r hp hr) h
  rw [crossing_permute,crossing_ordered,List.map_ofFn] at he
  rw [collect,← he,mul_smul,collect,indices_univ,List.map_ofFn,Function.comp_id]

end HTProof.Pairing
end
