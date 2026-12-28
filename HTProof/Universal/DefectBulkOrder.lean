module

public import HTProof.Universal.DefectBulkVolume
public import HTProof.Universal.GraphTightTime

/-!
# Orientation of the unmarked integral

Section 7, U8(d). The ambient order is the vertex order followed by
the clock order. With no deleted generators the top functional agrees
with the normalized bulk Berezin integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n m H T h t r s : ℕ}

theorem pos_sorted :
    (posList : List (GraphDir n m H T)).Pairwise (· < ·) := by
  rw [posList,List.pairwise_flatMap]
  constructor
  · intro v _
    rw [List.pairwise_append,List.pairwise_ofFn,List.pairwise_ofFn]
    refine ⟨fun i j h => Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inl h)),
      fun i j h => Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inr h)),?_⟩
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.sep _ _))
  · refine (List.sortedLT_finRange n).pairwise.imp ?_
    intro v w hv a ha b hb
    simp only [List.mem_append,List.mem_ofFn] at ha hb
    rcases ha with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hb with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      exact Sum.Lex.inl (Prod.Lex.left _ _ hv)

theorem full_order :
    (Finset.univ : Finset (GraphDir n m H T)).sort =
      posList ++ (List.finRange m).map time := by
  have ht : ((List.finRange m).map (time : Fin m → GraphDir n m H T)).Pairwise (· < ·) :=
    (List.sortedLT_finRange m).pairwise.map _ (fun _ _ h => Sum.Lex.inr h)
  have hs : ((posList : List (GraphDir n m H T)) ++ (List.finRange m).map time).Pairwise
      (· < ·) := by
    refine List.pairwise_append.mpr ⟨pos_sorted,ht,fun a ha b hb => ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    rcases GraphDir.cases a with ⟨v,i,rfl⟩|⟨j,rfl⟩
    · exact Sum.Lex.sep _ _
    · exact (time_notMem_posList j ha).elim
  apply (Finset.sortedLT_sort _).eq_of_mem_iff hs.sortedLT
  intro j
  rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
  · simp [GraphDir.pos_mem_posList]
  · simp

theorem full_ref :
    monomial (Finset.univ : Finset (GraphDir n m H T)) = refElt n H T Finset.univ := by
  have he : (Finset.univ : Finset (Fin m)).sort = List.finRange m :=
    (Finset.sortedLT_sort _).eq_of_mem_iff (List.sortedLT_finRange _) (by simp)
  rw [monomial_sorted,full_order,List.map_append,List.prod_append,refElt,
    monomial_sorted,he,map_list_prod,List.map_map,List.map_map]
  congr 2
  exact List.map_congr_left fun e _ => (ext_θ (f := time) (fun _ _ hh => time_inj.mp hh) e).symm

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

def allDir (n m h t r s : ℕ) : J n m h t r s ↪ Dir (emptySet n) m h t r s :=
  ⟨fun i => ⟨i,by simp [Kept,emptySet]⟩,fun _ _ h => congrArg Subtype.val h⟩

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

theorem top_empty (a : Grassmann (J n m h t r s)) :
    top (emptySet n) m h t r s a = coeff Finset.univ (fibreMap n m (h+r) (t+s) a) := by
  rw [full_coeff,top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    full_projection,smul_eq_mul]
  simp [normalization,emptySet,add_mul]

end HTProof.Graph.Defect
end
