module

public import HTProof.Universal.DefectCutPull
public import HTProof.Analysis.TopSign

/-!
# Counting directions in a restricted volume

Section 7, U8(d). Position blocks have vertex-dependent sizes.
Schwinger generators still follow all positions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def width (h t r s : ℕ) (v : Fin n) := h+t + if v ∈ D then 0 else r+s

theorem root_card :
    Fintype.card (Root D h t r s) = h+t + if D.Nonempty then 0 else r+s := by
  by_cases hd : D.Nonempty
  · rw [ite_eq_left hd,← Fintype.card_congr (Equiv.ofBijective (tangentRoot D h t r s)
      ⟨(tangentRoot D h t r s).injective,tangentRoot_onto hd⟩)]
    simp [Fintype.card_lex]
  · rw [ite_eq_right hd,Fintype.card_congr (Equiv.ofBijective (forgetRoot D h t r s)
      ⟨(forgetRoot D h t r s).injective,forget_onto (Finset.not_nonempty_iff_eq_empty.mp hd)⟩)]
    simp [Fintype.card_lex]
    omega

abbrev AtVertex (h t r s : ℕ) (v : Fin n) := Root ({v} ∩ D) h t r s

theorem at_mark (v : Fin n) : ({v} ∩ D).Nonempty ↔ v ∈ D := by
  simp [Finset.Nonempty]

theorem vertex_card (v : Fin n) : Fintype.card (AtVertex D h t r s v) = width D h t r s v := by
  simp only [AtVertex,root_card,at_mark,width]

def posDir (m : ℕ) (v : Fin n) (a : AtVertex D h t r s v) : Dir D m h t r s :=
  ⟨pos v a.val,(kept_pos _ _ _).mpr fun hv => a.prop ((at_mark D v).mpr hv)⟩

def clockDir (h t r s : ℕ) (e : Fin m) : Dir D m h t r s :=
  ⟨time e,fun v _ _ => (pos_ne_time v _ e).symm⟩

theorem dir_sum (f : Dir D m h t r s → ℕ) :
    ∑ j, f j = (∑ v, ∑ a : AtVertex D h t r s v, f (posDir D m v a)) +
      ∑ e, f (clockDir D h t r s e) := by
  let g : (Σ v, AtVertex D h t r s v) ⊕ Fin m → Dir D m h t r s :=
    Sum.elim (fun x => posDir D m x.1 x.2) (clockDir D h t r s)
  have hg : Function.Bijective g := by
    constructor
    · rintro (⟨v,a⟩|e) (⟨w,b⟩|f) he <;> replace he := congrArg Subtype.val he
      · obtain ⟨rfl,he⟩ := pos_inj.mp he
        rw [show a = b from Subtype.ext he]
      · exact False.elim (pos_ne_time _ _ _ he)
      · exact False.elim (pos_ne_time _ _ _ he.symm)
      · exact congrArg Sum.inr (time_inj.mp he)
    · rintro ⟨i,hi⟩
      rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨e,rfl⟩
      · exact ⟨.inl ⟨v,⟨a,fun h => (kept_pos _ _ _).mp hi ((at_mark D v).mp h)⟩⟩,rfl⟩
      · exact ⟨.inr e,rfl⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective g hg) f,Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

theorem width_sum : ∑ i ∈ C, width D h t r s i = (h+t)*C.card + (r+s)*(C \ D).card := by
  have he : C.filter (fun i => i ∉ D) = C \ D := by ext; simp
  have hc (i : Fin n) : (if i ∈ D then 0 else r+s) = if i ∉ D then r+s else 0 := by
    by_cases hi : i ∈ D <;> simp [hi]
  simp only [width,Finset.sum_add_distrib,hc,← Finset.sum_filter,
    he,Finset.sum_const,smul_eq_mul]
  ring

theorem dir_card :
    Fintype.card (Dir D m h t r s) = (h+t)*n + (r+s)*Dᶜ.card + m := by
  have he := dir_sum D (fun _ : Dir D m h t r s => 1)
  simpa [vertex_card,width_sum,show Finset.univ \ D = Dᶜ by ext; simp] using he

theorem dir_tight_eq (ht : tau D G Finset.univ h t r s = 0) :
    Fintype.card (Dir D m h t r s) =
      ((h+r)+(t+s))*m + 1 + Fintype.card (Root D h t r s) := by
  rw [dir_card,root_card]
  by_cases hd : D.Nonempty
  · have h₁ := Finset.card_pos.mpr hd
    have h₂ : D.card + Dᶜ.card = n := by simp
    simp [tau,Graph.tau,loss,edgeList] at ht
    zify [h₁] at h₂ ht
    rw [ite_eq_left hd]
    zify
    nlinarith
  · rw [ite_eq_right hd,Finset.not_nonempty_iff_eq_empty.mp hd,Finset.compl_empty,Finset.card_univ,
      Fintype.card_fin]
    simp [tau,Graph.tau,loss,edgeList,Finset.not_nonempty_iff_eq_empty.mp hd] at ht
    zify
    nlinarith

end HTProof.Graph.Defect
end
