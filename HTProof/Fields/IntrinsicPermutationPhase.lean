module

public import HTProof.Fields.IntrinsicVolumePhase
public import HTProof.Fields.IntrinsicPermutationSign

/-!
# The sign of a permutation of forms of different degrees

Layer F, for statement D8 of `SPEC.md`, section 7. Let `f_1, …, f_m` be elements of a ring which
commute up to the signs of forms of the degrees `d_1, …, d_m`, that is,
`f_i f_j = (-1)^(d_i d_j) f_j f_i`. Let the signed product be `f_1 ⋯ f_m` times `(-1)^n`, where `n`
is the sum of `d_i (d_j + 1)` over all `i < j` (`phaseCount`).

`twist_move`: if the factors are permuted by `e`, the signed product changes by the sign of `e` and
by the sign `weightedOrder` of `e` for elements of the degrees `d_i + 1` (`reduced`).

This is applied to the forms of the edges. The degree of such a form is the dimension of the bulk or
of the defect, and `d_i + 1` has the parity of the degree of the propagator. The sign `(-1)^n` is
`wickPhase`, and the sign of `e` is the one for the permutation of the times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 1000000
variable {n m k h t r s : ℕ}

variable (d : Fin m → ℕ) (e : Equiv.Perm (Fin m))

/-- The sign `(-1)^(d_i (d_j + 1))`. -/
def pairPhase (i j : Fin m) := (-1 : ℂ)^(d i * (d j + 1))

/-- A factor for two indices in the wrong order: `-(-1)^((d_i + 1) (d_j + 1))` if `j < i`, and `1`
if not. -/
def extra (i j : Fin m) :=
  if j < i then (-1 : ℂ)^((d i + 1) * (d j + 1)) * (-1) else 1

/-- The product of `pairPhase` and `extra`. With these signs the products `f_i f_j` and `f_j f_i`
agree (`twist_swap`). -/
def twist (i j : Fin m) := pairPhase d i j * extra d i j

/-- The product of the signs `pairPhase` over all pairs of a list in their order is
`(-1)^phaseCount`. -/
theorem phase_pairs (L : List (Fin m)) :
    koszulPairs (pairPhase d) L = (-1 : ℂ)^phaseCount (L.map d) := by
  induction L with
  | nil => simp [koszulPairs,phaseCount]
  | cons i L ih =>
    rw [koszulPairs,List.map_cons,phaseCount,pow_add,ih,List.length_map]
    congr 1
    clear ih
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,List.length_cons,pairPhase,
        ← pow_add,← mul_add]
      congr 2
      omega

/-- In the order of the indices the product of the signs `twist` is `(-1)^phaseCount`. -/
theorem twist_ordered :
    koszulPairs (twist d) (List.ofFn id) = (-1 : ℂ)^phaseCount ((List.finRange m).map d) := by
  rw [← phase_pairs,← List.ofFn_id,pairs_ofFn,pairs_ofFn]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hi : i < j <;> simp [hi,twist,extra,show i < j → ¬j < i from fun h => h.not_gt]

/-- In the order which is permuted by `e` the product of the signs `twist` is `(-1)^phaseCount` for
the permuted degrees, times `weightedOrder` for the degrees `d_i + 1` and the sign of `e`. -/
theorem twist_permuted :
    koszulPairs (twist d) (List.ofFn e.symm) =
      (-1 : ℂ)^phaseCount ((List.finRange m).map (d ∘ e.symm)) *
        (weightedOrder e (reduced d) * permSign e 1) := by
  have hp : (List.finRange m).map (d ∘ e.symm) = (List.ofFn e.symm).map d := by
    rw [List.ofFn_eq_map,List.map_map]
  rw [hp,← phase_pairs,pairs_ofFn,pairs_ofFn]
  have hx : (∏ i, ∏ j, if i < j then extra d (e.symm i) (e.symm j) else 1) =
      weightedOrder e (reduced d) * permSign e 1 := by
    rw [weightedOrder,sign_inversions,Finset.prod_comm (f := fun i j => inversion e i j ^ 1),
      ← Finset.prod_mul_distrib,Finset.prod_comm]
    refine Fintype.prod_equiv e.symm _ _ fun i => ?_
    rw [← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv e.symm _ _ fun j => ?_
    simp only [extra,reduced,inversion,Equiv.apply_symm_apply,pow_one]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt]
    · subst j
      simp
    · by_cases hj : e.symm i < e.symm j <;> simp [h,h.not_gt,hj,mul_comm]
  rw [← hx,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h,twist]

variable {M : Type} [Ring M] [Algebra ℂ M] (f : Fin m → M)
  (hf : ∀ i j, f i * f j = (-1 : ℂ)^(d i * d j) • (f j * f i))
include hf

/-- For `i < j` the products `f_i f_j` and `f_j f_i` agree up to the signs `twist`. -/
theorem twist_swap (i j : Fin m) (hij : i < j) :
    twist d i j • (f i * f j) = twist d j i • (f j * f i) := by
  rw [hf,smul_smul]
  suffices twist d i j * (-1 : ℂ)^(d i*d j) = twist d j i by rw [this]
  simp only [twist,pairPhase,extra,hij,hij.not_gt,↓reduceIte,mul_one]
  ring_nf
  rw [(Even.mul_left even_two (d j)).neg_one_pow,mul_one]

/-- **The signed product after a permutation of the factors.** The two signed products agree up to
the sign of `e` and the sign `weightedOrder` for the degrees `d_i + 1`. -/
theorem twist_move :
    ((-1 : ℂ)^phaseCount ((List.finRange m).map (d ∘ e.symm)) *
        (weightedOrder e (reduced d) * permSign e 1)) • (List.ofFn (f ∘ e.symm)).prod =
      (-1 : ℂ)^phaseCount ((List.finRange m).map d) • (List.ofFn f).prod := by
  have hb (i j) : twist d i j • (f i * f j) = twist d j i • (f j * f i) := by
    rcases lt_trichotomy i j with h|h|h
    · exact twist_swap d f hf i j h
    · rw [h]
    · exact (twist_swap d f hf j i h).symm
  have hp : (List.ofFn e.symm).Perm (List.ofFn (id : Fin m → Fin m)) :=
    Equiv.Perm.ofFn_comp_perm e.symm id
  have h := perm_pairs f (twist d) hb hp
  rw [twist_permuted,twist_ordered,List.map_ofFn,List.map_ofFn,Function.comp_id] at h
  exact h

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
