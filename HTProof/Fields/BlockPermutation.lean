module

public import HTProof.Fields.WickBracket
public import HTProof.Fields.WickComposition

/-!
# Changing the root inside a composition

Layer F, statements F1 and F2. The error of an inner change of root
is a derivative on the remaining letters of that block only. This
is the input derivative at the marked vertex of the outer operation.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n m k H T : ℕ} {ι : Type} [Fintype ι]

noncomputable def blockLetters (u : Fin k ↪ Fin n) (r : ι → Fin n) :=
  Finset.univ.filter fun i => r i ∈ Set.range u

theorem restricted_sum (u : Fin k ↪ Fin (n+1)) (r : ι → Fin (n+1))
    (x : ι × Fin H → ℂ) (a : Fin H) :
    ∑ j, remainder r x (u j) a = eval x (blockTotal (blockLetters u r) a) := by
  rw [blockTotal, map_sum, blockLetters, Finset.sum_filter]
  unfold remainder
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_X]
  split
  · next h =>
      obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j]
      · rw [hj, ite_eq_left rfl]
      · intro b _ hb
        exact ite_eq_right (fun he => hb (u.injective (he.symm.trans hj.symm)))
      · simp
  · next h =>
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun he => h ⟨j,he.symm⟩)

theorem restricted_sources (u : Fin (k+1) ↪ Fin (n+1)) (r : ι → Fin (n+1))
    (x : ι × Fin H → ℂ) (j : Fin k) :
    sources (restrictOwner u r) x j = remainder r x (u j.castSucc) := by
  funext a
  simp only [sources, remainder, restrictOwner_eq]

theorem restricted_ext (u : Fin (k+1) ↪ Fin (n+1)) (r : ι → Fin (n+1))
    (x : ι × Fin H → ℂ) (hx : ∀ a, eval x (blockTotal (blockLetters u r) a) = 0)
    (j : Fin (k+1)) :
    extLam (sources (restrictOwner u r) x) j = remainder r x (u j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · funext a
    have h := (restricted_sum u r x a).trans (hx a)
    rw [Fin.sum_univ_castSucc] at h
    rw [extLam_last, Pi.neg_apply, Finset.sum_apply]
    simp only [restricted_sources]
    exact (eq_neg_of_add_eq_zero_right h).symm
  · rw [extLam_castSucc, restricted_sources]

theorem onBlock_permute (F : Graph k m) (u : Fin k ↪ Fin (n+1)) (r : ι → Fin (n+1))
    (π : Equiv.Perm (Fin k)) (P : Jets (Letter m ι) H) (T : ℕ) :
    onBlock (F.permVertices π) T (π.symm.toEmbedding.trans u) r P -
        permSign π (H+T) • onBlock F T u r P ∈ Ideal.span (Set.range (blockTotal (blockLetters u r))) := by
  cases k with
  | zero => simp [onBlock]
  | succ k =>
    rw [mem_block_iff]
    intro x hx
    rw [map_sub, sub_eq_zero, onBlock, onBlock, MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
    apply eval_applyI_rename
    funext i
    rw [restricted_sources, permLam, restricted_ext u r x hx]
    rfl

/-- The second contraction carries the ideal at the marked vertex
to the ideal of output total derivatives. -/
theorem applyI_block (F : Graph (n+1) m) (r : Fin k → Fin (n+1)) (v : Fin (n+1)) (T : ℕ)
    {S : Finset (Letter m (Fin k))} (hs : ∀ i, i ∈ S ↔ Sum.elim F.src (Sum.elim F.tgt r) i = v)
    {P : Jets (Letter m (Fin k)) H} (hp : P ∈ Ideal.span (Set.range (blockTotal S))) :
    applyI F T r P ∈ totals (Fin k) H := by
  suffices ∀ Q, linearI F T r (P * Q) ∈ totals (Fin k) H by
    rw [← mul_one P]
    exact this 1
  change P ∈ Submodule.span (Jets (Letter m (Fin k)) H) (Set.range (blockTotal S)) at hp
  induction hp using Submodule.span_induction with
  | mem P h =>
    obtain ⟨a,rfl⟩ := h
    intro Q
    have hs' : S = Finset.univ.filter fun i => Sum.elim F.src (Sum.elim F.tgt r) i = v := by
      ext i
      rw [hs, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    have he : blockTotal S a = jetAt (Sum.elim F.src (Sum.elim F.tgt r)) v a := by
      rw [blockTotal,hs',Finset.sum_filter,jetAt]
    change applyI F T r _ ∈ _
    rw [he, applyI_total]
    split
    · exact (totals _ _).mul_mem_right _ (Ideal.subset_span (Set.mem_range_self a))
    · simp
  | zero => intro Q; simp
  | add x y _ _ hx hy =>
    intro Q
    rw [add_mul, map_add]
    exact (totals _ _).add_mem (hx Q) (hy Q)
  | smul a x _ hx =>
    intro Q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

end HTProof.Pairing
