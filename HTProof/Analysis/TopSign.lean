module

public import HTProof.Analysis.TopCut
public import HTProof.Analysis.GrassmannShuffle

/-!
# The sign of a division of the generators into two ordered blocks

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let the ordered generators be
divided into two blocks, with the order of the generators in each of them. The sign `splitSign` of
the division is `(-1)^N`, where `N` is the number of pairs in which a generator of the second block
stands before one of the first block (`splitSign_eq`). The number `N` is written as a sum over all
pairs of generators (`cutCount`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical
variable {J A B : Type} [Fintype J] [LinearOrder J] [Fintype A] [LinearOrder A]
  [Fintype B] [LinearOrder B]

/-- The number of pairs `j < i` for which `i` has the property `p` and `j` does not have it. -/
def cutCount (p : J → Prop) [DecidablePred p] :=
  ∑ i, ∑ j, if p i ∧ ¬p j ∧ j < i then 1 else 0

/-- For the increasing list of all indices the number of inversions `invCount p` is `cutCount p`. -/
theorem cutCount_eq (p : J → Prop) [DecidablePred p] :
    invCount p Finset.univ.sort = cutCount p := by
  rw [invCount_ordered p _ (Finset.sortedLT_sort _).pairwise,Finset.sort_toFinset,
    Finset.sum_filter,cutCount]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> simp [h,Finset.filter_filter,Finset.sum_boole]

/-- The volume element of a block is the product of its generators in their order. -/
theorem ordered_block {u : A → J} (hu : StrictMono u)
    (p : J → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ Set.range u) :
    ext u (monomial Finset.univ) =
      ((Finset.univ.sort.filter (fun j => p j)).map (θ : J → Grassmann J)).prod := by
  have h : (Finset.univ.sort.map u) = (Finset.univ.sort.filter fun j => p j) := by
    apply ((Finset.sortedLT_sort _).pairwise.map _ (fun _ _ e => hu e)).sortedLT.eq_of_mem_iff
      ((Finset.sortedLT_sort _).pairwise.filter _).sortedLT
    intro j
    simp [hp,Set.mem_range]
  rw [monomial_sorted,map_list_prod,← h,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => ext_θ hu.injective i)

/-- **The sign of a division into two ordered blocks** is `(-1)` to the number of the pairs in which
a generator of the second block stands before one of the first block. -/
theorem splitSign_eq {u : A → J} {v : B → J} (hu : StrictMono u) (hv : StrictMono v)
    (p : J → Prop) [DecidablePred p] (hp : ∀ j, p j ↔ j ∈ Set.range u)
    (hq : ∀ j, ¬p j ↔ j ∈ Set.range v) :
    splitSign u v = (-1 : ℂ)^cutCount p := by
  have he : monomial (Finset.univ : Finset J) =
      (-1 : ℂ)^cutCount p • (ext u (monomial Finset.univ) * ext v (monomial Finset.univ)) := by
    rw [ordered_block hu p hp,ordered_block hv (fun j => ¬p j) hq,← cutCount_eq,monomial_sorted]
    exact prod_map_ι_shuffle p (fun j => Pi.single j (1 : ℂ)) Finset.univ.sort
  have ht := congrArg (coeff Finset.univ) he
  rw [map_smul,smul_eq_mul,show coeff Finset.univ (monomial (Finset.univ : Finset J)) = 1
    by simp [coeff]] at ht
  change 1 = (-1 : ℂ)^cutCount p * splitSign u v at ht
  apply mul_left_cancel₀ (pow_ne_zero (cutCount p) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← ht,← mul_pow]
  simp

end HTProof.Grassmann
end
