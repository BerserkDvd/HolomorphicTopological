module

public import HTProof.Universal.GraphLaman
public import HTProof.Universal.GraphTestCount
public import HTProof.Universal.GraphTestLift

/-!
# The number of derivatives in the whole-graph term

Layer U, statement U8(d). In a nonzero term of a Laman face, in each direction
there are exactly as many position differentials as relative vertices. Every
other slot carries a time differential. In a holomorphic direction this gives
one factor of `y` per independent cycle before the shift derivatives.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T k : ℕ}

/-- In the lifted graph each position differential is a difference. -/
theorem Graph.lift_posE (G : Graph n m) (e : Fin m) (c : Fin H ⊕ Fin T) :
    (G.lift.posE e c : GraphDir n m H T → ℂ) =
      posVec (G.src e) (toLex c) - posVec (G.tgt e) (toLex c) := by
  simp [Graph.posE, Graph.incidence, Graph.lift, sub_smul, Finset.sum_sub_distrib,
    ite_smul]

/-- In each direction the differentials relative to the last vertex span
a space of dimension at most the number of other vertices. -/
theorem exists_relative_span (c : Fin H ⊕ Fin T) :
    ∃ W : Submodule ℂ (GraphDir (n + 1) m H T → ℂ), Module.finrank ℂ W ≤ n ∧
      ∀ v, posVec v (toLex c) - posVec (Fin.last n) (toLex c) ∈ W := by
  classical
  let p : Fin (n + 1) → (GraphDir (n + 1) m H T → ℂ) := fun v => posVec v (toLex c)
  let f := fun i : Fin n => p i.castSucc - p (Fin.last n)
  let W := Submodule.span ℂ (Set.range f)
  have hm : ∀ v, p v - p (Fin.last n) ∈ W := by
    intro v
    refine Fin.lastCases (by rw [sub_self]; exact W.zero_mem) (fun j => ?_) v
    exact Submodule.subset_span ⟨j, rfl⟩
  have hr : Module.finrank ℂ W ≤ n := by
    simpa only [Set.finrank, W, Fintype.card_fin] using (finrank_range_le_card (R := ℂ) f)
  exact ⟨W, hr, hm⟩

theorem Graph.lift_slot_bound (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir (n + 1) m H T) →ₗ[ℂ] ℂ) (D : Finset (Slot m H T))
    (hD : G.lift.slotConst l D ≠ 0) (c : Fin H ⊕ Fin T) :
    ((Finset.univ.filter fun i : Slot m H T => i.2 = c) \ D).card ≤ n := by
  classical
  obtain ⟨W, hr, hm⟩ := exists_relative_span (n := n) (m := m) c
  by_contra! h
  apply hD
  refine G.lift.slotConst_eq_zero_of_subspace l D W
    (Finset.univ.filter fun i : Slot m H T => i.2 = c) ?_ (hr.trans_lt h)
  intro i hi
  rw [(Finset.mem_filter.mp hi).2, G.lift_posE]
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem (hm (G.src i.1)) (hm (G.tgt i.1))

variable (G : Graph (n + 1) (m + 1))

theorem Graph.lift_slot_card (e : Fin (m + 1)) (I : Finset (PosDir (n + 1) H T))
    (D : Finset (Slot (m + 1) H T))
    (hD : G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0) :
    D.card = m := by
  have hcard : ∀ j : Fin (m + 1), (D.filter fun i => i.1 = j).card =
      if j ∈ Finset.univ.erase e then 1 else 0 := fun j => by
    by_contra h
    exact hD (G.lift.slotConst_testFunctional_eq_zero_of_card _ I D j h)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, smul_eq_mul, mul_one]

theorem Graph.laman_slot_count (hl : G.Laman H T) :
    (m + 1) * (H + T) = (H + T) * n + m := by
  have h := hl.1
  have he : (G.edgeList Finset.univ).length = m + 1 := by simp [Graph.edgeList]
  rw [Graph.tau, Finset.card_univ, Fintype.card_fin, he] at h
  zify
  push_cast at h ⊢
  linarith

/-- On a face of a Laman graph each coordinate saturates the rank bound. -/
theorem Graph.lift_slot_saturation (hl : G.Laman H T) (e : Fin (m + 1))
    (I : Finset (PosDir (n + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hD : G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0)
    (c : Fin H ⊕ Fin T) :
    (Dᶜ.filter fun i => i.2 = c).card = n := by
  classical
  have hm := G.lift_slot_card e I D hD
  have hle : ∀ b ∈ (Finset.univ : Finset (Fin H ⊕ Fin T)),
      (Dᶜ.filter fun i => i.2 = b).card ≤ n := by
    intro b _
    have heq : (Dᶜ.filter fun i => i.2 = b) =
        (Finset.univ.filter fun i : Slot (m + 1) H T => i.2 = b) \ D := by
      ext i
      simp [and_comm]
    rw [heq]
    exact G.lift_slot_bound _ D hD b
  refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_ c (Finset.mem_univ _)
  rw [← Finset.card_eq_sum_card_fiberwise (s := Dᶜ) (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.card_compl, hm, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  rw [G.laman_slot_count hl, Nat.add_sub_cancel]

/-- **Exact order of the holomorphic derivatives for U8(d).** In each surviving
term of the test expansion, the `y` factors of the face together with a shift
word of length `k` give the degree of the polynomial in `Graph.I_polynomial`. -/
theorem Graph.lift_holPart_card (hl : G.Laman H T) (e : Fin (m + 1))
    (I : Finset (PosDir (n + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hD : G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0) (k : ℕ) :
    k + (holPart D).card = k + H * (m + 1) - H * n := by
  classical
  have hc : (holPart Dᶜ).card = H * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hf (a : Fin H) : ((holPart Dᶜ).filter fun j => j.2 = a).card = n := by
      rw [← G.lift_slot_saturation hl e I D hD (Sum.inl a)]
      refine Finset.card_bij (fun j _ => (j.1, Sum.inl j.2)) ?_ ?_ ?_
      · intro j hj
        simpa [holPart] using hj
      · intro x _ y _ h
        exact Prod.ext (Prod.ext_iff.mp h).1 (Sum.inl.inj (Prod.ext_iff.mp h).2)
      · rintro ⟨i, b⟩ h
        obtain ⟨hi, hb⟩ := Finset.mem_filter.mp h
        change b = Sum.inl a at hb
        subst b
        exact ⟨(i, a), by simpa [holPart] using hi, rfl⟩
    simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcomp : holPart Dᶜ = (holPart D)ᶜ := by ext i; simp [holPart]
  rw [hcomp, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm] at hc
  have hle := Finset.card_le_univ (holPart D)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
  omega

end HTProof
