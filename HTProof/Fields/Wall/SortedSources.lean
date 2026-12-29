module

public import HTProof.Fields.SortedTuples

/-!
# Sorting the tuples with sources

Layer F, for statement D13 of `SPEC.md`. The entries of a tuple come from two finite sets, `β` for
the words of the bulk and `γ` for the words on the wall, or they are the source on the wall. Take a
function of tuples which does not depend on the order of the entries, and which vanishes on tuples
without a word of the bulk. Its sum over all tuples of `n+1` entries, with the factor `1/(n+1)!`, is
also a sum over the numbers `c` of sources and `n+1` of the other entries. The sources can be put in
front, and the factor becomes `1/(c! (n+1)!)` (`sum_sources`). The tuple with `c` sources in front
is `withFront c e`. For inductions on `c` there is a second definition of this tuple, `frontTuple`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect
open scoped Classical

variable {β γ M : Type}

/-- The tuple `e` with `c` sources in front of it. -/
def withFront (c : ℕ) {n : ℕ} (e : Fin (n+1) → β ⊕ γ) : Fin (c+n+1) → β ⊕ (γ ⊕ Unit) :=
  Fin.append (m := c) (n := n+1) (fun _ => .inr (.inr ())) fun i => (e i).map id .inl

/-- A property of all entries of the tuple with sources in front of it. -/
theorem withFront_forall {c n : ℕ} {e : Fin (n+1) → β ⊕ γ} {q : β ⊕ (γ ⊕ Unit) → Prop} :
    (∀ v, q (withFront c e v)) ↔ (0 < c → q (.inr (.inr ()))) ∧ ∀ i, q ((e i).map id .inl) := by
  refine ⟨fun h => ⟨fun hc => ?_, fun i => ?_⟩, fun h v => ?_⟩
  · have h1 := h (Fin.castAdd (n+1) ⟨0, hc⟩)
    rwa [withFront, Fin.append_left] at h1
  · have h1 := h (Fin.natAdd c i)
    rwa [withFront, Fin.append_right] at h1
  · refine Fin.addCases (m := c) (n := n+1) (fun i => ?_) (fun i => ?_) v
    · rw [withFront, Fin.append_left]
      exact h.1 i.pos
    · rw [withFront, Fin.append_right]
      exact h.2 i

/-- The same tuple, if the sources are added one by one. -/
def frontTuple {n : ℕ} : (c : ℕ) → (Fin (n+1) → β ⊕ γ) → Fin (n+c+1) → β ⊕ (γ ⊕ Unit)
  | 0, e => fun v => (e v).map id .inl
  | c+1, e => Fin.cons (.inr (.inr ())) (frontTuple c e)

/-- The two definitions differ only in the way in which the number of the vertices is written. -/
theorem withFront_eq (c : ℕ) {n : ℕ} (e : Fin (n+1) → β ⊕ γ) :
    withFront c e = frontTuple c e ∘ Fin.cast (by omega) := by
  have h1 (i : ℕ) (hi : i < c) : frontTuple c e ⟨i, by omega⟩ = .inr (.inr ()) := by
    induction c generalizing i with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ c ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
  have h2 (i : Fin (n+1)) : frontTuple c e ⟨i+c, by omega⟩ = (e i).map id .inl := by
    induction c with
    | zero => rfl
    | succ c ih => exact ih fun i hi => h1 (i+1) (Nat.succ_lt_succ hi)
  refine funext fun i => Fin.addCases (m := c) (n := n+1) (fun i => ?_) (fun i => ?_) i
  · exact (Fin.append_left _ _ _).trans (h1 i i.isLt).symm
  · refine (Fin.append_right _ _ _).trans ((h2 i).symm.trans (congrArg _ (Fin.ext ?_)))
    exact Nat.add_comm _ _

variable [AddCommGroup M] [Fintype β] [Fintype γ]

/-- The sum over the tuples which have only entries of the first kind. -/
theorem sum_first {n : ℕ} {U : (Fin n → β ⊕ γ) → M} (hU : ∀ e, (∃ v, (e v).isRight) → U e = 0) :
    ∑ e : Fin n → β, U (Sum.inl ∘ e) = ∑ e, U e := by
  refine Fintype.sum_of_injective (fun e : Fin n → β => (Sum.inl ∘ e : Fin n → β ⊕ γ))
    (fun e e' he => funext fun i => Sum.inl_injective (congrFun he i)) _ _ (fun e he => hU e ?_)
    fun _ => rfl
  by_contra! hh
  choose u hu using fun i => Sum.isLeft_iff.mp (Sum.not_isRight.mp (hh i))
  exact he ⟨u, funext fun i => (hu i).symm⟩

variable [Module ℂ M]

/-- **The sources in front.** Let `T` be a function of nonempty tuples which does not depend on the
order of the entries. Let it vanish on tuples without an entry from `β`, and on tuples with more
than `N` entries. Then its sum is a sum over the tuples without sources and over the number `c` of
the sources in front of them. -/
theorem sum_sources {T : ∀ n, (Fin (n+1) → β ⊕ (γ ⊕ Unit)) → M} {N C : ℕ} (hC : N ≤ C)
    (hT : ∀ n e (π : Equiv.Perm (Fin (n+1))), T n (e ∘ π) = T n e)
    (h0 : ∀ n e, (∀ v, (e v).isRight) → T n e = 0) (hN : ∀ n e, N ≤ n → T n e = 0) :
    ∑ n ∈ Finset.range N, (Nat.factorial (n+1) : ℂ)⁻¹ • ∑ e, T n e =
      ∑ n ∈ Finset.range N, (Nat.factorial (n+1) : ℂ)⁻¹ • ∑ e : Fin (n+1) → β ⊕ γ,
        ∑ c ∈ Finset.range C, (Nat.factorial c : ℂ)⁻¹ • T (c+n) (withFront c e) := by
  -- the tuples in which the sources are the first kind of entries
  let σ : Unit ⊕ (β ⊕ γ) ≃ β ⊕ (γ ⊕ Unit) := (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)
  let S : ∀ n, (Fin n → Unit ⊕ (β ⊕ γ)) → M := fun
    | 0, _ => 0
    | n+1, e => T n (σ ∘ e)
  have hS (n) (e : Fin n → Unit ⊕ (β ⊕ γ)) (π : Equiv.Perm (Fin n)) : S n (e ∘ π) = S n e := by
    cases n with
    | zero => rfl
    | succ n => exact hT n (σ ∘ e) π
  let F (i j : ℕ) : M := (Nat.factorial i : ℂ)⁻¹ • (Nat.factorial j : ℂ)⁻¹ • Momentum.blocks S i j
  have h1 (i : ℕ) : F i 0 = 0 := by
    have h2 : Momentum.blocks S i 0 = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun y _ => by
        cases i with
        | zero => rfl
        | succ i =>
          refine h0 _ _ fun v => Fin.addCases (m := i+1) (n := 0) (fun i => ?_) (fun i => i.elim0) v
          exact (congrArg (fun a => (σ a).isRight) (Fin.append_left _ _ i)).trans rfl
    simp only [F, h2, smul_zero]
  have h2 (i j : ℕ) (h : N ≤ i+j) : F i (j+1) = 0 := by
    have h3 : Momentum.blocks S i (j+1) = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun y _ => hN (i+j) _ h
    simp only [F, h3, smul_zero]
  have h3 (n : ℕ) : (Nat.factorial (n+1) : ℂ)⁻¹ • ∑ e, T n e =
      ∑ j ∈ Finset.range (n+1), F (n-j) (j+1) := by
    have h4 : ∑ e, T n e = ∑ e : Fin (n+1) → Unit ⊕ (β ⊕ γ), S (n+1) e :=
      (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl _) σ) fun e => T n e).symm
    rw [h4, Momentum.separate_types S hS, Finset.sum_range_succ']
    refine (congrArg (_ + ·) (h1 (n+1))).trans ((add_zero _).trans
      (Finset.sum_congr rfl fun j _ => ?_))
    rw [Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl fun n _ => h3 n, Finset.sum_range_diag_flip N fun j i => F i (j+1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_subset (Finset.range_mono ((Nat.sub_le N j).trans hC)) fun i _ hi => h2 i j
      (by rw [Finset.mem_range] at hi; omega), Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [F, Momentum.blocks, Finset.univ_unique, Finset.sum_singleton]
  rw [← Finset.smul_sum, smul_comm]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun e _ => congrArg (T (c+j))
    (funext fun i => ?_)))
  refine Fin.addCases (m := c) (n := j+1) (fun i => ?_) (fun i => ?_) i
  · rw [withFront, Fin.append_left]
    exact congrArg σ (Fin.append_left _ _ i)
  · rw [withFront, Fin.append_right]
    refine (congrArg σ (Fin.append_right _ _ i)).trans ?_
    simp only [Function.comp_apply]
    cases e i <;> rfl

end HTProof.Pairing.Defect
end
