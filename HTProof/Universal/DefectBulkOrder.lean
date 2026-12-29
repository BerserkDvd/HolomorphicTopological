module

public import HTProof.Universal.DefectBulkVolume
public import HTProof.Universal.GraphTightTime

/-!
# The order of the differentials if no vertex lies on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral of a graph with
the vertices `D` on the defect is defined by the coefficient of the product of all differentials
(`top` in `DefectDivergence.lean`). In the bulk one first integrates over the differentials of the
positions, which also gives a factor `π^(-Hn)`, and then takes the coefficient of the product of all
`dt_e`. If `D` is empty, the two are the same (`top_empty`). The reason is that the differentials of
the positions come before those of the times in the order of the generators (`full_order`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n m H T h t r s : ℕ}

/-- The generators in their order: first the differentials of the positions, vertex by vertex, then
the `dt_e`. -/
theorem full_order :
    (Finset.univ : Finset (GraphDir n m H T)).sort =
      posList ++ (List.finRange m).map time := by
  have ht : ((List.finRange m).map (time : Fin m → GraphDir n m H T)).Pairwise (· < ·) :=
    (List.sortedLT_finRange m).pairwise.map _ (fun _ _ h => Sum.Lex.inr h)
  have hs : ((posList : List (GraphDir n m H T)) ++ (List.finRange m).map time).Pairwise
      (· < ·) := by
    refine List.pairwise_append.mpr ⟨posList_pairwise,ht,fun a ha b hb => ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    rcases GraphDir.cases a with ⟨v,i,rfl⟩|⟨j,rfl⟩
    · exact Sum.Lex.sep _ _
    · exact (time_notMem_posList j ha).elim
  apply (Finset.sortedLT_sort _).eq_of_mem_iff hs.sortedLT
  intro j
  rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
  · simp [GraphDir.pos_mem_posList]
  · simp

/-- The product of all generators is the product of the differentials of the positions times the
product of the `dt_e`. -/
theorem full_ref :
    monomial (Finset.univ : Finset (GraphDir n m H T)) = refElt n H T Finset.univ := by
  have he : (Finset.univ : Finset (Fin m)).sort = List.finRange m :=
    (Finset.sortedLT_sort _).eq_of_mem_iff (List.sortedLT_finRange _) (by simp)
  rw [monomial_sorted,full_order,List.map_append,List.prod_append,refElt,
    monomial_sorted,he,map_list_prod,List.map_map,List.map_map]
  congr 2
  exact List.map_congr_left fun e _ => (ext_θ (f := time) (fun _ _ hh => time_inj.mp hh) e).symm

/-- **The top coefficient after integration over the differentials of the positions** is `π^(-Hn)`
times the top coefficient. -/
theorem full_coeff (a : Grassmann (GraphDir n m H T)) :
    coeff Finset.univ (fibreMap n m H T a) =
      ((Real.pi ^ (-((H*n : ℕ) : ℝ)) : ℝ) : ℂ) * coeff Finset.univ a := by
  have he : (fibreSet (Finset.univ : Finset (Fin m)) : Finset (GraphDir n m H T)) =
      Finset.univ := by
    ext j
    rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
    · simp [pos_mem_fibreSet]
    · simp [time_mem_fibreSet]
  have h := eq_mul_coeff_of_scale (coeff Finset.univ ∘ₗ fibreMap n m H T) Finset.univ
    (fun κ _ b => by rw [coeff_fibreMap_scale,he]) a
  rw [full_ref,coeff_fibreMap_refElt] at h
  exact h

/-- The inclusion of the differentials of all positions and times into `Dir`, if no vertex lies on
the defect. Then no differential is lost in the restriction to the defect. -/
def allDir (n m h t r s : ℕ) : J n m h t r s ↪ Dir (emptySet n) m h t r s :=
  ⟨fun i => ⟨i,by simp [Kept,emptySet]⟩,fun _ _ h => congrArg Subtype.val h⟩

/-- If no vertex lies on the defect, the restriction of forms preserves the top coefficient. -/
theorem full_projection (a : Grassmann (J n m h t r s)) :
    coeff Finset.univ (ExteriorAlgebra.map (proj (emptySet n) m h t r s) a) =
      coeff Finset.univ a := by
  let f := allDir n m h t r s
  let φ := ExteriorAlgebra.map (proj (emptySet n) m h t r s)
  have hf : StrictMono f := fun _ _ h => h
  have hθ (i) : φ (θ i) = θ (f i) := by
    rw [θ,θ,ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    have he : j.val = i ↔ j = f i := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp [proj,Pi.single_apply,he]
  have hm (I : Finset (J n m h t r s)) : φ (monomial I) = monomial (I.map f) := by
    rw [monomial_sorted,monomial_sorted,← (hf.strictMonoOn (s := I)).map_finsetSort,
      map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i _ => hθ i))
  have htop : Finset.univ.map f = Finset.univ := by
    ext j
    exact iff_of_true (Finset.mem_map.mpr ⟨j.val,Finset.mem_univ _,Subtype.ext rfl⟩)
      (Finset.mem_univ _)
  have he : coeff Finset.univ ∘ₗ φ.toLinearMap = coeff Finset.univ := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hm]
    conv_lhs => arg 1; rw [← htop]
    simp [coeff,Finsupp.single_apply]
  exact DFunLike.congr_fun he a

/-- **If no vertex lies on the defect**, the functional `top` is the integral over the differentials
of the positions followed by the top coefficient in the times. -/
theorem top_empty (a : Grassmann (J n m h t r s)) :
    top (emptySet n) m h t r s a = coeff Finset.univ (fibreMap n m (h+r) (t+s) a) := by
  rw [full_coeff,top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    full_projection,smul_eq_mul]
  simp [normalization,emptySet,add_mul]

end HTProof.Graph.Defect
end
