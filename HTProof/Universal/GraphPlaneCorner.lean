module

public import HTProof.Universal.GraphPlaneFactor
public import HTProof.Universal.GraphCornerLimit

/-!
# The two marked times in a split graph

Layer U, statement U7. The upper edge is fixed at one and the lower
edge marks the scale of the collision. Removing these two differentials
selects the coefficient whose inner degree is the power of the Jacobian.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Grassmann BoxTrace Function

variable {n m s r a b H T k : ℕ} {E : Finset (Fin (m + 1))}
  {i e : Fin (m + 1)}

def cornerSet (i e : Fin (m + 1)) := (Finset.univ.erase e).erase i

theorem cornerCoeff_eq (hne : i ≠ e) (w : Grassmann (Fin (m + 1))) :
    cornerCoeff i e w = cornerCoeff i e (monomial (cornerSet i e)) * coeff (cornerSet i e) w := by
  refine eq_mul_coeff_of_scale _ _ (fun κ hκ p => ?_) w
  have hθ (l) : scale κ (θ l) = κ l • θ l := by
    rw [θ, scale_ι, ← map_smul]
    congr 1
    funext j
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  have h := coeff_scale κ Finset.univ (θ e * (θ i * p))
  rw [map_mul (scale κ), map_mul (scale κ), hθ, hθ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← Finset.mul_prod_erase _ κ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ κ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),
    mul_assoc, mul_assoc] at h
  exact mul_left_cancel₀ (hκ i) (mul_left_cancel₀ (hκ e) h)

noncomputable def cornerTimes (i e : Fin (m + 1)) (u : Fin m → ℝ) :=
  update (e.insertNth (α := fun _ => ℝ) 1 u) i 1

theorem cornerTimes_pos {u : Fin m → ℝ} (hu : u ∈ cube _ 1) (i e l : Fin (m + 1)) :
    0 < cornerTimes i e u l := by
  unfold cornerTimes
  obtain rfl | h := eq_or_ne l i
  · simp
  rw [update_of_ne h]
  exact insertNth_pos e one_pos (fun j => (hu j (Set.mem_univ _)).1) _

namespace Split

variable {F : Graph (n + 1) (m + 1)} (S : F.Split s r a b)
  (hE : ∀ j, j ∈ E ↔ ∃ l, S.ein l = j)

include hE in
theorem outer_not_mem (j : Fin b) : S.eout j ∉ E := by
  intro h
  obtain ⟨l,hl⟩ := (hE _).mp h
  have h' := congrArg S.edge hl
  simp [edge_ein,edge_eout] at h'

include hE in
theorem card_inK_corner (hi : i ∉ E) (he : e ∈ E) :
    (S.inK (cornerSet i e)).card = E.card - 1 := by
  rw [← Finset.card_erase_of_mem he]
  refine Finset.card_bij (fun l _ => S.ein l) ?_ (fun _ _ _ _ h => S.ein_injective h) ?_
  · intro l hl
    have h := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1,
      (hE _).mpr ⟨l,rfl⟩⟩
  · intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨l,rfl⟩ := (hE _).mp hj
    exact ⟨l,by simp [inK, cornerSet, hne, show S.ein l ≠ i from fun h => hi (h ▸ hj)],rfl⟩

include hE in
theorem cornerTimes_merge (hi : i ∉ E) (he : e ∈ E) (u : Fin m → ℝ) (L : ℝ) :
    update (e.insertNth (α := fun _ => ℝ) L (rescale (mask E ∘ e.succAbove) L u)) i 1 =
      S.mergeT (L • (cornerTimes i e u ∘ S.ein)) (cornerTimes i e u ∘ S.eout) := by
  funext l
  obtain ⟨j | j,rfl⟩ := S.edge.symm.surjective l
  · rw [show S.edge.symm (.inl j) = S.ein j from rfl]
    have hj := (hE _).mpr ⟨j,rfl⟩
    have hn : S.ein j ≠ i := fun h => hi (h ▸ hj)
    rw [mergeT_ein, Pi.smul_apply, comp_apply, cornerTimes, update_of_ne hn, update_of_ne hn]
    obtain h | h := eq_or_ne (S.ein j) e
    · simp [h]
    obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq h
    rw [← hv] at hj ⊢
    simp [rescale,factor,mask,hj]
  · rw [show S.edge.symm (.inr j) = S.eout j from rfl]
    have hj := S.outer_not_mem hE j
    rw [mergeT_eout, comp_apply, cornerTimes]
    obtain h | h := eq_or_ne (S.eout j) i
    · simp [h]
    rw [update_of_ne h, update_of_ne h]
    obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq (show S.eout j ≠ e from fun h => hj (h.symm ▸ he))
    rw [← hv] at hj ⊢
    simp [rescale,factor,mask,hj]

end Split

end HTProof.Graph
