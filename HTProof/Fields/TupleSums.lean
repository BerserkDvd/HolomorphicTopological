module

public import HTProof.Fields.MarkInput

/-!
# Tuple sums of a separately linear rule

Layer F, statement F2. On generators it suffices to extend one
slot at a time. The sum over all tuples, including repetitions,
then depends only on the sum of the given generators.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Function
open scoped Classical

variable {α β γ V W : Type} [Fintype β] [Fintype γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [Module ℂ W] in
theorem sum_tuples_last {n : ℕ} (g : β → α) (f : (Fin (n+1) → α) → W) :
    ∑ e : Fin (n+1) → β, f (g ∘ e) =
      ∑ i, ∑ e : Fin n → β, f (finalWord (g ∘ e) (g i)) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => β)).symm
  intro e
  change _ = f (finalWord (g ∘ Fin.init e) (g (e (Fin.last n))))
  rw [← final_comp,finalWord,Fin.snoc_init_self]

theorem sum_tuples_eq (v : α → V) (g : β → α) (h : γ → α)
    (he : ∑ i, v (g i) = ∑ j, v (h j)) {n : ℕ} (f : (Fin n → α) → W)
    (hf : ∀ x i, ∃ L : V →ₗ[ℂ] W, ∀ a, f (update x i a) = L (v a)) :
    ∑ e : Fin n → β, f (g ∘ e) = ∑ e : Fin n → γ, f (h ∘ e) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [sum_tuples_last,sum_tuples_last]
    have step (a : α) :
        ∑ e : Fin n → β, f (finalWord (g ∘ e) a) =
          ∑ e : Fin n → γ, f (finalWord (h ∘ e) a) := by
      refine ih (fun x => f (finalWord x a)) ?_
      intro x i
      obtain ⟨L,hL⟩ := hf (finalWord x a) i.castSucc
      exact ⟨L,fun b => by rw [finalWord,Fin.snoc_update]; exact hL b⟩
    simp_rw [step]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := γ))]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases isEmpty_or_nonempty α with
    | inl ha =>
      have : IsEmpty β := Function.isEmpty g
      have : IsEmpty γ := Function.isEmpty h
      simp
    | inr ha =>
      obtain ⟨a⟩ := ha
      obtain ⟨L,hL⟩ := hf (finalWord (h ∘ e) a) (Fin.last n)
      simp only [finalWord,Fin.update_snoc_last] at hL
      simp only [finalWord,hL,← map_sum,he]

end HTProof.Pairing
end
