module

public import HTProof.Universal.DefectLaman
public import HTProof.Universal.GraphCollisionDensity

/-!
# Counting the differentials in the form of a tight graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The form of a graph without
defect edges is a product of one-forms, one for each pair of an edge and a direction (`Slot`). Each
of them is a combination of the differentials of the positions of the two ends and of the time of
the edge. So a term of the expanded product is given by the set of the pairs which contribute the
time differential. A graph with a vertex on the defect has two such products, for the directions
along the defect and for the normal ones, with the same times. The equation `τ(Γ) = 0` is a count of
these one-forms (`Balanced`, `balanced`).

* `normal_slots`, `clock_card`, `slot_total`: bounds for the numbers of the differentials of
  positions, and the number of the time differentials, in a term which is not zero.
* `saturated`: in a tight graph with `m+1` edges a term which is not zero and has at most `m` time
  differentials contains the largest possible number of differentials of positions in every
  direction.
* `scale_slots`: so the scaling of its numerical factor in the times is known.
-/

@[expose] public section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n p m h t r s a : ℕ}

/-- The equation between the numbers of one-forms, positions and times which corresponds to
`τ(Γ) = 0`, for a graph with `n+1` vertices, `p` of them in the bulk, and `m+1` bulk edges: the
number of the one-forms along the defect and normal to it is the number of the differentials of the
`n` relative tangential and the `p` normal positions, plus `m`. -/
def Balanced (n p m h t r s : ℕ) :=
  (m+1)*(h+t) + (m+1)*(r+s) = (h+t)*n + (r+s)*p + m

/-- Let a graph with a vertex on the defect satisfy the counting conditions `Laman`, in particular
`τ(Γ) = 0`. Then the numbers of its vertices and edges satisfy the equation `Balanced`. -/
theorem balanced {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}
    (hd : D.Nonempty) (hl : Laman D G h t r s) : Balanced n Dᶜ.card m h t r s := by
  have he := hl.1
  rw [tau_full hd] at he
  unfold Balanced
  zify
  push_cast at he
  linarith

/-- In a term which is not zero, at most `p` of the one-forms in a given normal direction `c`
contribute the differential of a position, where `p` is the number of the vertices in the bulk. Here
`D` is the set of the pairs which contribute a time differential. -/
theorem normal_slots (B : Graph (p+1) a) (J : Finset (PosDir p r s)) (U : Finset (Fin a))
    (D : Finset (Slot a r s)) (hd : B.slotConst (testFunctional U J) D ≠ 0)
    (c : Fin r ⊕ Fin s) : (Dᶜ.filter fun i => i.2 = c).card ≤ p := by
  let L : Fin p → (GraphDir p a r s → ℂ) := fun j => posVec j (toLex c)
  let W := Submodule.span ℂ (Set.range L)
  have hr : Module.finrank ℂ W ≤ p := by
    simpa only [Set.finrank,W,Fintype.card_fin] using (finrank_range_le_card (R := ℂ) L)
  have he : (Dᶜ.filter fun i => i.2 = c) =
      (Finset.univ.filter fun i : Slot a r s => i.2 = c) \ D := by ext; simp [and_comm]
  rw [he]
  by_contra! hn
  refine hd (B.slotConst_eq_zero_of_subspace _ D W _ ?_ (hr.trans_lt hn))
  intro i hi
  rw [(Finset.mem_filter.mp hi).2,posE]
  exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

/-- If a term contributes to the coefficient of the times of the edges in `K`, the number of its
time differentials is the number of these edges. -/
theorem clock_card (G : Graph (n+1) a) (I : Finset (PosDir n h t)) (K : Finset (Fin a))
    (D : Finset (Slot a h t)) (hd : G.slotConst (testFunctional K I) D ≠ 0) :
    D.card = K.card := by
  have he (j : Fin a) : (D.filter fun i => i.1 = j).card = if j ∈ K then 1 else 0 :=
    by_contra fun hn => hd (G.slotConst_testFunctional_eq_zero_of_card K I D j hn)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [he,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_one]

/-- If in every direction at most `n` one-forms contribute the differential of a position, there are
at most `(h+t) n + |D|` one-forms. If this is an equality, there are exactly `n` in every
direction. -/
theorem slot_total (D : Finset (Slot a h t))
    (hd : ∀ c, (Dᶜ.filter fun i => i.2 = c).card ≤ n) :
    a*(h+t) ≤ (h+t)*n + D.card ∧
    (a*(h+t) = (h+t)*n + D.card → ∀ c, (Dᶜ.filter fun i => i.2 = c).card = n) := by
  have hs := Finset.card_eq_sum_card_fiberwise (s := Dᶜ) (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have h0 : D.card + Dᶜ.card = a*(h+t) := by simp
  have hc : (∑ _ : Fin h ⊕ Fin t, n) = (h+t)*n := by simp
  have he (c) (_ : c ∈ Finset.univ) := hd c
  have hi := Finset.sum_le_sum he
  rw [hc,← hs] at hi
  refine ⟨by omega,fun hh c => (Finset.sum_eq_sum_iff_of_le he).mp ?_ c (Finset.mem_univ _)⟩
  rw [hc,← hs]
  omega

/-- **The terms of a tight graph.** Let the numbers of the vertices and of the edges satisfy
`Balanced`. Let `D`, along the defect, and `F`, normal to it, be two terms which are not zero and
have at most `m` time differentials together. Then they have exactly `m`, and `n` differentials of
positions in each direction along the defect and `p` in each normal direction. -/
theorem saturated {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}
    {I : Finset (PosDir (n+1) h t)} {J : Finset (PosDir p r s)}
    {K U : Finset (Fin (m+1))} {D : Finset (Slot (m+1) h t)} {F : Finset (Slot (m+1) r s)}
    (hl : Balanced n p m h t r s) (hk : K.card + U.card ≤ m)
    (hd : G.lift.slotConst (testFunctional K I) D ≠ 0)
    (hf : B.slotConst (testFunctional U J) F ≠ 0) :
    D.card + F.card = m ∧ (∀ c, (Dᶜ.filter fun i => i.2 = c).card = n) ∧
      (∀ c, (Fᶜ.filter fun i => i.2 = c).card = p) := by
  have hu (c) : (Dᶜ.filter fun i => i.2 = c).card ≤ n := by
    have he : (Dᶜ.filter fun i => i.2 = c) =
        (Finset.univ.filter fun i : Slot (m+1) h t => i.2 = c) \ D := by ext; simp [and_comm]
    rw [he]
    exact G.lift_slot_bound _ D hd c
  obtain ⟨ha,ha'⟩ := slot_total D hu
  obtain ⟨hb,hb'⟩ := slot_total F (normal_slots B J U F hf)
  rw [← clock_card _ _ _ _ hd,← clock_card _ _ _ _ hf] at hk
  unfold Balanced at hl
  exact ⟨by omega,ha' (by omega),hb' (by omega)⟩

/-- The scaling of the factor `slotWeight` of a term under `t ↦ r^2 t`, if the term has `m` time
differentials and `n` differentials of positions in every direction. -/
theorem scale_slots {H T : ℕ} (D : Finset (Slot a H T)) (hD : D.card = m)
    (hs : ∀ c, (Dᶜ.filter fun i => i.2 = c).card = n)
    (t : Fin a → ℝ) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ 2) ^ m * (r : ℂ) ^ (n * (2 * H + T)) * slotWeight D (r ^ 2 • t) =
      slotWeight D t := by
  classical
  let p : Fin H ⊕ Fin T → ℂ := Sum.elim (fun _ => (r : ℂ) ^ 2) (fun _ => (r : ℂ))
  let b := fun i : Slot a H T => if i ∈ D then (r : ℂ) ^ 2 else p i.2
  have hp : ∏ i ∈ Dᶜ, p i.2 = (r : ℂ) ^ (n * (2 * H + T)) := by
    rw [← Finset.prod_fiberwise Dᶜ Prod.snd]
    have hf (c : Fin H ⊕ Fin T) : ∏ i ∈ Dᶜ.filter (fun i => i.2 = c), p i.2 = p c ^ n := by
      rw [Finset.prod_congr rfl (g := fun _ => p c)
        (fun i hi => congrArg p (Finset.mem_filter.mp hi).2), Finset.prod_const, hs]
    simp only [hf, Fintype.prod_sum_type, p, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hb : ∏ i, b i = ((r : ℂ) ^ 2) ^ m * (r : ℂ) ^ (n * (2 * H + T)) := by
    rw [← Finset.prod_mul_prod_compl D]
    have h1 : ∏ i ∈ D, b i = ((r : ℂ) ^ 2) ^ m := by
      rw [Finset.prod_congr rfl (g := fun _ => (r : ℂ) ^ 2)
        (fun i hi => ite_eq_left hi), Finset.prod_const, hD]
    rw [h1, ← hp]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi))
  rw [← hb, slotWeight, slotWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨e, c⟩ := i
  cases c <;> simp only [b, p, slotNum, slotScale, Pi.smul_apply, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_pow, Sum.elim_inl, Sum.elim_inr, mul_inv_rev] <;>
    split_ifs <;> field_simp

end HTProof.Graph.Defect
