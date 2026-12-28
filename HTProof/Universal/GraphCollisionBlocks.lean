module

public import HTProof.Universal.GraphCollisionProject

/-!
# Position and time order in the two reference volumes

Layer U, statement U8(d). In collision order, the relative position
blocks precede the quotient position blocks. Moving the inner time
monomial through the second block accounts for the remaining interchange.
-/

@[expose] public section

namespace HTProof

open GraphDir Grassmann

namespace Grassmann

theorem ext_θ_list {J K : Type*} [LinearOrder J] [LinearOrder K] {f : J → K}
    (hf : Function.Injective f) (l : List J) :
    Grassmann.ext f (l.map θ).prod = ((l.map f).map θ).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, ext_θ hf]

theorem ext_monomial_list {J K : Type*} [LinearOrder J] [LinearOrder K] [Fintype J] {f : J → K}
    (hf : Function.Injective f) (I : Finset J) :
    ∃ l : List K, l.length = I.card ∧ Grassmann.ext f (monomial I) = (l.map θ).prod := by
  let l := (List.finRange I.card).map (I.orderEmbOfFin rfl)
  refine ⟨l.map f, by simp [l], ?_⟩
  rw [← ext_θ_list hf, monomial_eq_prod_θ I rfl, List.ofFn_eq_map, List.map_map]
  rfl

theorem commute_θ_lists {J : Type*} [LinearOrder J] (l l' : List J) :
    (l.map θ).prod * (l'.map θ).prod =
      (-1 : ℂ) ^ (l.length * l'.length) • ((l'.map θ).prod * (l.map θ).prod) := by
  unfold θ
  simpa only [List.map_map, List.length_map, Function.comp_def] using
    prod_mul_prod_comm (l.map fun j => Pi.single j (1 : ℂ))
      (l'.map fun j => Pi.single j (1 : ℂ))

theorem ext_comp_injective {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] {f : I → J} {g : J → K}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : Grassmann I) :
    Grassmann.ext g (Grassmann.ext f x) = Grassmann.ext (g ∘ f) x := by
  have h : (Grassmann.ext g).comp (Grassmann.ext f) = Grassmann.ext (g ∘ f) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change Grassmann.ext g (Grassmann.ext f (θ j)) = Grassmann.ext (g ∘ f) (θ j)
    rw [ext_θ hf, ext_θ hg, ext_θ (hg.comp hf)]
    rfl
  exact DFunLike.congr_fun h x

end Grassmann

namespace Graph.Split

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b)

def InBlockOrder : Prop :=
  List.finRange (n + 1) = (List.finRange s).map (fun i => (S.vin i).castSucc) ++
    (List.finRange (r + 1)).map S.quotVertex

theorem posList_blocks (h : S.InBlockOrder) :
    (posList : List (GraphDir (n + 1) (m + 1) H T)) =
      (posList : List (GraphDir s (a + 1) H T)).map S.relDir ++
      (posList : List (GraphDir (r + 1) b H T)).map S.quotDir := by
  unfold InBlockOrder at h
  simp only [posList, h, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    List.map_append, List.map_ofFn]
  rfl

theorem rel_time_ext (x : Grassmann (Fin (a + 1))) :
    Grassmann.ext (S.relDir (H := H) (T := T)) (Grassmann.ext time x) =
      Grassmann.ext time (Grassmann.ext S.ein x) := by
  rw [ext_comp_injective (fun _ _ h => time_inj.mp h) S.relDir_injective,
    ext_comp_injective S.ein_injective (fun _ _ h => time_inj.mp h)]
  rfl

theorem quot_time_ext (x : Grassmann (Fin b)) :
    Grassmann.ext (S.quotDir (H := H) (T := T)) (Grassmann.ext time x) =
      Grassmann.ext time (Grassmann.ext S.eout x) := by
  rw [ext_comp_injective (fun _ _ h => time_inj.mp h) S.quotDir_injective,
    ext_comp_injective S.eout_injective (fun _ _ h => time_inj.mp h)]
  rfl

theorem ordered_refElt (h : S.InBlockOrder) (K : Finset (Fin (a + 1))) (L : Finset (Fin b)) :
    Grassmann.ext S.relDir (refElt s H T K) * Grassmann.ext S.quotDir (refElt (r + 1) H T L) =
      (-1 : ℂ) ^ (K.card * ((H + T) * (r + 1))) •
        (((posList : List (GraphDir (n + 1) (m + 1) H T)).map θ).prod *
          Grassmann.ext time (Grassmann.ext S.ein (monomial K) *
            Grassmann.ext S.eout (monomial L))) := by
  let u := (posList : List (GraphDir (r + 1) b H T)).map S.quotDir
  let t := (time : Fin (m + 1) → GraphDir (n + 1) (m + 1) H T)
  have ht : Function.Injective t := fun _ _ h => time_inj.mp h
  have hcomm : Grassmann.ext t (Grassmann.ext S.ein (monomial K)) * (u.map θ).prod =
      (-1 : ℂ) ^ (K.card * ((H + T) * (r + 1))) •
        ((u.map θ).prod * Grassmann.ext t (Grassmann.ext S.ein (monomial K))) := by
    obtain ⟨l,hl,he⟩ := ext_monomial_list (ht.comp S.ein_injective) K
    rw [ext_comp_injective S.ein_injective ht, he, commute_θ_lists, hl,
      show u.length = (H + T) * (r + 1) by simp only [u, List.length_map, posList_length]]
  unfold refElt
  rw [map_mul (Grassmann.ext S.relDir), map_mul (Grassmann.ext S.quotDir),
    S.rel_time_ext, S.quot_time_ext, ext_θ_list S.relDir_injective, ext_θ_list S.quotDir_injective,
    S.posList_blocks h, List.map_append, List.prod_append, map_mul (Grassmann.ext time),
    mul_assoc, ← mul_assoc _ (u.map θ).prod, hcomm, smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]
  rfl

end Graph.Split

theorem Graph.collisionSplit_order {n m s a : ℕ} (G : Graph (n + 1) (m + 1))
    (C : Finset (Fin (n + 1))) (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1) :
    (G.collisionSplit C hc he).InBlockOrder := by
  let S := G.collisionSplit C hc he
  have hin (i : Fin s) : (S.vin i).val = i.val := by
    simp [S, Graph.Split.vin, Graph.collisionSplit, Graph.partitionVertices]
  have hout (j : Fin (Cᶜ.card + 1)) : (S.quotVertex j).val = s + j.val := by
    induction j using Fin.lastCases with
    | last =>
      rw [S.quotVertex_last, Fin.val_last, Fin.val_last]
      exact S.card_vert.symm
    | cast j =>
      rw [S.quotVertex_cast]
      simp [S, Graph.Split.vout, Graph.collisionSplit, Graph.partitionVertices]
  have hi : StrictMono fun i => (S.vin i).castSucc := by
    intro i j h
    simpa only [Fin.lt_def, Fin.val_castSucc, hin] using (show i.val < j.val from h)
  have ho : StrictMono S.quotVertex := by
    intro i j h
    simpa only [Fin.lt_def, hout, Nat.add_lt_add_iff_left] using (show i.val < j.val from h)
  refine (List.sortedLT_finRange _).eq_of_mem_iff (List.pairwise_append.mpr
    ⟨(List.sortedLT_finRange _).pairwise.map _ (fun _ _ h => hi h),
      (List.sortedLT_finRange _).pairwise.map _ (fun _ _ h => ho h), ?_⟩).sortedLT ?_
  · intro i hi j hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
    change (S.vin u).castSucc < S.quotVertex v
    rw [Fin.lt_def, Fin.val_castSucc, hin, hout]
    omega
  · intro v
    simp only [List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
    by_cases h : v.val < s
    · exact Or.inl ⟨⟨v.val,h⟩, Fin.ext (hin ⟨v.val,h⟩)⟩
    · have hsum := S.card_vert
      refine Or.inr ⟨⟨v.val - s, by omega⟩, Fin.ext ?_⟩
      exact (hout _).trans (Nat.add_sub_of_le (le_of_not_gt h))

end HTProof
