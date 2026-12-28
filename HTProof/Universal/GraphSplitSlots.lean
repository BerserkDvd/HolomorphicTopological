module

public import HTProof.Universal.GraphCollisionDensity
public import HTProof.Universal.GraphSplitBerezin

/-!
# Saturation on the inner slots of a proper collision

Layer U, statement U8(d). Every nonzero marked coefficient uses all
relative directions of the tight inner graph, even with an arbitrary
exterior graph and arbitrary test. This fixes its scaling power exactly.
-/

@[expose] public section

namespace HTProof.Graph.Split

theorem slotWeight_merge {n M s r a b H T : ℕ} {G : Graph (n + 1) M}
    (S : G.Split s r a b) (D : Finset (Slot M H T)) (u : Fin a → ℝ) (τ : Fin b → ℝ) :
    slotWeight D (S.mergeT u τ) = slotWeight (S.inR D) u * slotWeight (S.outR D) τ := by
  unfold slotWeight
  rw [S.prod_split]
  simp only [inR, outR, Finset.mem_univ, Finset.filter_true, Finset.mem_filter, true_and,
    slotScale, slotNum, mergeT_ein, mergeT_eout]

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) (e : Fin (a + 1)) (I : Finset (PosDir (n + 1) H T))
  (D : Finset (Slot (m + 1) H T))

theorem inR_card (hD : G.lift.slotConst
    (testFunctional (Finset.univ.erase (S.ein e)) I) D ≠ 0) : (S.inR D).card = a := by
  have hcount (j : Fin (a + 1)) :
      ((S.inR D).filter fun i => i.1 = j).card =
        if j ∈ Finset.univ.erase e then 1 else 0 := by
    have hall : (D.filter fun i => i.1 = S.ein j).card =
        if S.ein j ∈ Finset.univ.erase (S.ein e) then 1 else 0 := by
      by_contra h
      exact hD (G.lift.slotConst_testFunctional_eq_zero_of_card _ I D (S.ein j) h)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, S.ein_injective.eq_iff] at hall ⊢
    rw [← hall]
    refine Finset.card_bij (fun i _ => (S.ein i.1, i.2)) ?_ ?_ ?_
    · rintro ⟨i,c⟩ hi
      simpa [inR, S.ein_injective.eq_iff] using hi
    · intro i _ j _ hij
      exact (S.ein_injective.prodMap (Function.injective_id (α := Fin H ⊕ Fin T))) hij
    · rintro ⟨i,c⟩ hi
      simp only [Finset.mem_filter] at hi
      obtain ⟨hi, rfl⟩ := hi
      exact ⟨(j,c), by simp [inR, hi], rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [hcount, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, smul_eq_mul, mul_one]

theorem inner_slot_bound (hD : G.lift.slotConst
    (testFunctional (Finset.univ.erase (S.ein e)) I) D ≠ 0) (c : Fin H ⊕ Fin T) :
    ((S.inR D)ᶜ.filter fun i => i.2 = c).card ≤ s := by
  let p := fun v : Fin (n + 1) => (posVec v (toLex c) : GraphDir (n + 1) (m + 1) H T → ℂ)
  let f := fun i => p (S.vin i).castSucc - p (Fin.last n)
  let W := Submodule.span ℂ (Set.range f)
  have hr : Module.finrank ℂ W ≤ s := by
    simpa only [Set.finrank, W, Fintype.card_fin] using (finrank_range_le_card (R := ℂ) f)
  have hm (v : Fin (n + 1)) (hv : outIdx S.vert v = Fin.last r) :
      p v - p (Fin.last n) ∈ W := by
    induction v using Fin.lastCases with
    | last => rw [sub_self]; exact W.zero_mem
    | cast v =>
      rw [outIdx_castSucc] at hv
      rcases hh : S.vert v with i | j
      · have h : S.vin i = v := by rw [vin, ← hh, Equiv.symm_apply_apply]
        exact Submodule.subset_span ⟨i, by simp [f, h]⟩
      · rw [hh] at hv
        exact False.elim ((Fin.castSucc_lt_last j).ne hv)
  let Q := (S.inR D)ᶜ.filter fun i => i.2 = c
  let U := Q.image (Prod.map S.ein id)
  have hd : Disjoint U D := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
  have hc : (U \ D).card = Q.card := by
    rw [Finset.sdiff_eq_self_of_disjoint hd]
    exact Finset.card_image_of_injective _ (S.ein_injective.prodMap Function.injective_id)
  by_contra! h
  apply hD
  refine G.lift.slotConst_eq_zero_of_subspace _ D W U ?_ (hr.trans_lt (hc.symm ▸ h))
  intro i hi
  obtain ⟨⟨j,c'⟩, hj, rfl⟩ := Finset.mem_image.mp hi
  have h' : c' = c := (Finset.mem_filter.mp hj).2
  subst c'
  rw [G.lift_posE]
  simpa only [sub_sub_sub_cancel_right, Prod.map, id, p, ein] using
    W.sub_mem (hm _ (S.inner_src j)) (hm _ (S.inner_tgt j))

theorem inner_slot_saturation (hl : S.inner.Laman H T)
    (hD : G.lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D ≠ 0)
    (c : Fin H ⊕ Fin T) : ((S.inR D)ᶜ.filter fun i => i.2 = c).card = s := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin H ⊕ Fin T)),
      ((S.inR D)ᶜ.filter fun i => i.2 = j).card ≤ s := fun j _ => S.inner_slot_bound e I D hD j
  refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_ c (Finset.mem_univ _)
  rw [← Finset.card_eq_sum_card_fiberwise (s := (S.inR D)ᶜ) (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.card_compl, S.inR_card e I D hD, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  rw [S.inner.laman_slot_count hl, Nat.add_sub_cancel]

end HTProof.Graph.Split
