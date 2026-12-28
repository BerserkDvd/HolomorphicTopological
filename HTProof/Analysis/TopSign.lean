module

public import HTProof.Analysis.TopCut
public import HTProof.Analysis.GrassmannShuffle

/-!
# Sign of splitting a volume into two ordered parts

Layer A, for §7 and U8(d). Write the relative orientation as a sum
over the original index set to allow blocks of unequal size.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical
variable {J A B : Type} [Fintype J] [LinearOrder J] [Fintype A] [LinearOrder A]
  [Fintype B] [LinearOrder B]

def cutCount (p : J → Prop) [DecidablePred p] :=
  ∑ i, ∑ j, if p i ∧ ¬p j ∧ j < i then 1 else 0

theorem cutCount_eq (p : J → Prop) [DecidablePred p] :
    invCount p Finset.univ.sort = cutCount p := by
  rw [invCount_ordered p _ (Finset.sortedLT_sort _).pairwise,Finset.sort_toFinset,
    Finset.sum_filter,cutCount]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> simp [h,Finset.filter_filter,Finset.sum_boole]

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
