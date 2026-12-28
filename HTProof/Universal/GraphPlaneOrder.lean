module

public import HTProof.Universal.GraphPlanePair
public import HTProof.Universal.GraphCollisionBlocks

/-!
# The Berezin sign after anchoring

Layer U, statement U7. The two position lists in collision order
are consecutive after dropping the root. Move the inner times past
the quotient positions to reduce the Koszul factor to a pure time
coefficient.
-/

@[expose] public section

namespace HTProof.Graph.Split

open GraphDir Grassmann

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b)

theorem anchored_order (h : S.InBlockOrder) :
    List.finRange n = (List.finRange s).map S.vin ++ (List.finRange r).map S.vout := by
  unfold InBlockOrder at h
  rw [List.finRange_succ_last, List.finRange_succ_last, List.map_append,
    List.map_singleton, quotVertex_last, ← List.append_assoc] at h
  have hh := List.append_cancel_right h
  apply List.map_injective_iff.mpr (Fin.castSucc_injective n)
  rw [List.map_append, List.map_map, List.map_map]
  rw [List.map_map] at hh
  simpa only [Function.comp_def, quotVertex_cast] using hh

theorem anchored_posList (h : S.InBlockOrder) :
    (posList : List (GraphDir n (m + 1) H T)) =
      (posList : List (GraphDir s (a + 1) H T)).map S.dirIn ++
      (posList : List (GraphDir r b H T)).map S.dirOut := by
  simp only [posList, S.anchored_order h, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    List.map_append, List.map_ofFn]
  rfl

theorem inner_time_ext (x : Grassmann (Fin (a + 1))) :
    Grassmann.ext (S.dirIn (H := H) (T := T)) (Grassmann.ext time x) =
      Grassmann.ext time (Grassmann.ext S.ein x) := by
  rw [ext_comp_injective (fun _ _ h => time_inj.mp h) S.dirIn_injective,
    ext_comp_injective S.ein_injective (fun _ _ h => time_inj.mp h)]
  rfl

theorem outer_time_ext (x : Grassmann (Fin b)) :
    Grassmann.ext (S.dirOut (H := H) (T := T)) (Grassmann.ext time x) =
      Grassmann.ext time (Grassmann.ext S.eout x) := by
  rw [ext_comp_injective (fun _ _ h => time_inj.mp h) S.dirOut_injective,
    ext_comp_injective S.eout_injective (fun _ _ h => time_inj.mp h)]
  rfl

theorem anchored_refElt (h : S.InBlockOrder) (K : Finset (Fin (a + 1))) (L : Finset (Fin b)) :
    Grassmann.ext S.dirIn (refElt s H T K) * Grassmann.ext S.dirOut (refElt r H T L) =
      (-1 : ℂ) ^ (K.card * ((H + T) * r)) •
        (((posList : List (GraphDir n (m + 1) H T)).map θ).prod *
          Grassmann.ext time (Grassmann.ext S.ein (monomial K) *
            Grassmann.ext S.eout (monomial L))) := by
  let u := (posList : List (GraphDir r b H T)).map S.dirOut
  let t := (time : Fin (m + 1) → GraphDir n (m + 1) H T)
  have ht : Function.Injective t := fun _ _ h => time_inj.mp h
  have hcomm : Grassmann.ext t (Grassmann.ext S.ein (monomial K)) * (u.map θ).prod =
      (-1 : ℂ) ^ (K.card * ((H + T) * r)) •
        ((u.map θ).prod * Grassmann.ext t (Grassmann.ext S.ein (monomial K))) := by
    obtain ⟨l,hl,he⟩ := ext_monomial_list (ht.comp S.ein_injective) K
    rw [ext_comp_injective S.ein_injective ht, he, commute_θ_lists, hl,
      show u.length = (H + T) * r by simp only [u, List.length_map, posList_length]]
  unfold refElt
  rw [map_mul (Grassmann.ext S.dirIn), map_mul (Grassmann.ext S.dirOut),
    S.inner_time_ext, S.outer_time_ext, ext_θ_list S.dirIn_injective, ext_θ_list S.dirOut_injective,
    S.anchored_posList h, List.map_append, List.prod_append, map_mul (Grassmann.ext time),
    mul_assoc, ← mul_assoc _ (u.map θ).prod, hcomm, smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]
  rfl

theorem koszul_anchored (h : S.InBlockOrder) (H T : ℕ) (K : Finset (Fin (m + 1))) :
    S.koszul H T K =
      (-1 : ℂ) ^ ((S.inK K).card * ((H + T) * r)) *
        coeff K (Grassmann.ext S.ein (monomial (S.inK K)) *
          Grassmann.ext S.eout (monomial (S.outK K))) := by
  let x := Grassmann.ext S.ein (monomial (S.inK K)) *
    Grassmann.ext S.eout (monomial (S.outK K))
  have hber : Grassmann.berezin (posList : List (GraphDir n (m + 1) H T))
      (((posList : List (GraphDir n (m + 1) H T)).map θ).prod * Grassmann.ext time x) =
      Grassmann.ext time x := by
    refine Grassmann.berezin_prod_θ_mul _ posList_nodup _ fun i hi => ?_
    exact Grassmann.contract_ext_of_notMem _ (fun e he => time_notMem_posList e (he ▸ hi)) _
  rw [koszul, S.anchored_refElt h, map_smul, hber, map_smul, timePart_ext_time,
    map_smul, smul_eq_mul]

end HTProof.Graph.Split
