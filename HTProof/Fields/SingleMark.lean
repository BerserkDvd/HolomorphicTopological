module

public import HTProof.Fields.ThetaDegree

/-!
# Enumerating Taylor tuples with one marked input

Layer D, statement D1. Swap the marked entry with the last one,
then forget the summand tags. The inverse restores the tags and
swaps back. Only the position is distinguished, so repeated
interaction terms require no stabilizer factors.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.OddExtension

open Koszul
open scoped Classical

variable {β γ M : Type} {n : ℕ}

theorem marks_one (b : Fin n → Bool) :
    marks b = 1 ↔ ∃ i, ∀ j, b j = true ↔ j = i := by
  have h : marks b = (Finset.univ.filter fun i => b i = true).card := by
    rw [marks,Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases b i <;> rfl
  rw [h,Finset.card_eq_one]
  simp only [Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]

def tagged (e : Fin n → β) (y : γ) : Fin (n+1) → β ⊕ γ :=
  finalWord (Sum.inl ∘ e) (Sum.inr y)

def markAt (i : Fin (n+1)) (e : Fin n → β) (y : γ) :=
  tagged e y ∘ Equiv.swap i (Fin.last n)

theorem markAt_iff (i : Fin (n+1)) (e : Fin n → β) (y : γ) (j : Fin (n+1)) :
    (markAt i e y j).isRight = true ↔ j = i := by
  have ht (k : Fin (n+1)) : (tagged e y k).isRight = true ↔ k = Fin.last n := by
    refine Fin.lastCases ?_ (fun m => ?_) k
    · simp [tagged,finalWord]
    · simp [tagged,finalWord,Fin.castSucc_ne_last]
  rw [markAt,Function.comp_apply,ht,← Equiv.eq_symm_apply]
  simp

theorem markAt_surjective (z : Fin (n+1) → β ⊕ γ) (hz : marks (Sum.isRight ∘ z) = 1) :
    ∃ i e y, markAt i e y = z := by
  obtain ⟨i,hi⟩ := (marks_one _).mp hz
  have h (j : Fin n) : ∃ a, z (Equiv.swap i (Fin.last n) j.castSucc) = Sum.inl a := by
    have hn : Equiv.swap i (Fin.last n) j.castSucc ≠ i := by
      rw [Ne,← Equiv.eq_symm_apply]
      simp
    have hf : (z (Equiv.swap i (Fin.last n) j.castSucc)).isRight ≠ true :=
      fun he => hn ((hi _).mp he)
    cases he : z (Equiv.swap i (Fin.last n) j.castSucc) with
    | inl a => exact ⟨a,rfl⟩
    | inr a => exact (hf (by rw [he]; rfl)).elim
  choose e he using h
  have hy : ∃ y, z i = Sum.inr y := by
    have ht : (z i).isRight = true := (hi i).mpr rfl
    cases ha : z i with
    | inl a => simp [ha] at ht
    | inr a => exact ⟨a,rfl⟩
  obtain ⟨y,hy⟩ := hy
  have hu : tagged e y = z ∘ Equiv.swap i (Fin.last n) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [tagged,finalWord,hy]
    · simp [tagged,finalWord,he]
  exact ⟨i,e,y,by funext j; simp [markAt,hu]⟩

theorem sum_single_mark [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : (Fin (n+1) → β ⊕ γ) → M) :
    ∑ z with marks (Sum.isRight ∘ z) = 1, F z =
      ∑ i, ∑ e : Fin n → β, ∑ y : γ, F (markAt i e y) := by
  let A := Fin (n+1) × (Fin n → β) × γ
  let f : A → Fin (n+1) → β ⊕ γ := fun q => markAt q.1 q.2.1 q.2.2
  have hi : Function.Injective f := by
    rintro ⟨i,e,y⟩ ⟨j,d,z⟩ h
    change markAt i e y = markAt j d z at h
    have hij : i = j := (markAt_iff j d z i).mp (h ▸ (markAt_iff i e y i).mpr rfl)
    subst j
    have he : tagged e y = tagged d z := funext fun k => by
      simpa [markAt] using congrFun h (Equiv.swap i (Fin.last n) k)
    have hy : y = z := by simpa [tagged,finalWord] using congrFun he (Fin.last n)
    have hed : e = d := funext fun k => by
      simpa [tagged,finalWord] using congrFun he k.castSucc
    rw [hy,hed]
  have hsum : ∑ q : A, F (f q) = ∑ z with marks (Sum.isRight ∘ z) = 1, F z := by
    refine Finset.sum_bij (fun q _ => f q) ?_ (fun _ _ _ _ he => hi he) ?_ (fun _ _ => rfl)
    · intro q _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (marks_one _).mpr
        ⟨q.1,markAt_iff q.1 q.2.1 q.2.2⟩⟩
    · intro z hz
      obtain ⟨i,e,y,he⟩ := markAt_surjective z (Finset.mem_filter.mp hz).2
      exact ⟨(i,e,y),Finset.mem_univ _,he⟩
  rw [← hsum]
  simp only [A,Fintype.sum_prod_type,f]

end HTProof.Pairing.OddExtension
end
