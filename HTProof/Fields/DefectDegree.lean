module

public import HTProof.Fields.DefectSigns
public import HTProof.Fields.OutputParity
public import HTProof.Fields.DefectExpansion
public import HTProof.Universal.DefectContract

/-!
# Parity of the output of a mixed collision

Section 7, F1 and D3. Tightness accounts for the loss of normal
positions. The result has the integration degree of the collapsed
vertex plus one, regardless of how many inner vertices were confined.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul Operator JetWord
open scoped Classical

variable {n m h t r s l : ℕ} (D C : Finset (Fin n))

def profile (D : Finset (Fin n)) (h t r s : ℕ) (i : Fin n) :=
  h+t + if i ∈ D then 0 else r+s

def rootDegree (D C : Finset (Fin n)) (h t r s : ℕ) :=
  h+t + if (C ∩ D).Nonempty then 0 else r+s

theorem profile_root :
    profile (Graph.Defect.outerMarks D C) h t r s (Fin.last _) = rootDegree D C h t r s := by
  simp only [profile,rootDegree,Graph.Defect.root_marked]

theorem profile_out (j : Fin Cᶜ.card) :
    profile (Graph.Defect.outerMarks D C) h t r s j.castSucc =
      profile D h t r s (outerVertex C j) := by
  have hh : j.castSucc ∈ Graph.Defect.outerMarks D C ↔ (outerVertex C j).val ∈ D := by
    rw [Graph.Defect.outerMarks,Finset.mem_image]
    refine ⟨?_,fun h => ⟨_,h,collapse_outer C j⟩⟩
    rintro ⟨i,hi,he⟩
    rw [← collapse_outer C j,collapse_eq] at he
    rcases he with rfl|h
    · exact hi
    · exact (Finset.mem_compl.mp (outerVertex C j).prop h.2).elim
  simp only [profile,hh]

theorem profile_card :
    ∑ i ∈ C, profile D h t r s i = (h+t)*C.card + (r+s)*(C \ D).card := by
  have he : C.filter (fun i => i ∉ D) = C \ D := by ext; simp
  have hc (i : Fin n) : (if i ∈ D then 0 else r+s) = if i ∉ D then r+s else 0 := by
    by_cases hi : i ∈ D <;> simp [hi]
  simp only [profile,Finset.sum_add_distrib,hc,← Finset.sum_filter,
    he,Finset.sum_const,smul_eq_mul]
  ring

theorem degree_count (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    ∑ i ∈ C, profile D h t r s i =
      (h+r+(t+s)-1)*(G.edgeSet C).card + (rootDegree D C h t r s + 1) := by
  rw [profile_card,rootDegree]
  rw [Graph.Defect.tau,Graph.tau,← edgeSet_card,Graph.Defect.loss] at ht
  have hm := Finset.card_sdiff_add_card_inter C D
  split
  · rename_i hn
    have hp : 1 ≤ (C ∩ D).card := Finset.card_pos.mpr hn
    zify [hd,hp] at hm ht ⊢
    nlinarith
  · rename_i hn
    have he : C ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he,Finset.card_empty,Nat.sub_eq_zero_of_le (by decide),zero_mul] at ht
    rw [he,Finset.card_empty,add_zero] at hm
    rw [hm]
    zify [hd]
    push_cast at ht
    nlinarith

theorem output_sign (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) {f u : Fin n → ℕ}
    (hp : Profile f u (profile D h t r s)) :
    (-1 : ℂ)^((∑ i ∈ C, f i) + (rootDegree D C h t r s+1 + ∑ i ∈ C, u i)) =
      (-1 : ℂ)^((h+r+(t+s)-1)*(G.edgeSet C).card) := by
  rw [add_comm (rootDegree D C h t r s+1),← add_assoc,pow_add,profile_sum _ _ _ C hp,
    degree_count D C G hd ht,pow_add,mul_assoc,negOne_sq,mul_one]

theorem output_parity (D : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (p : Matching w)
    (σ : Finset (Fin l)) (u : Fin (n+1) → ℕ) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D (graph p) Finset.univ h t r s = 0)
    (he : EdgeParity σ (rankOf p) (h+r+(t+s)))
    (hp : Profile (count σ w) u (profile D h t r s)) :
    (-1 : ℂ)^((freeOdd p σ).card + ∑ i, u i) =
      (-1 : ℂ)^(rootDegree D Finset.univ h t r s+1) := by
  have hh := profile_sum _ _ _ Finset.univ hp
  have hE : (graph p).edgeSet Finset.univ = Finset.univ := by ext; simp [Graph.mem_edgeList]
  rw [pow_add,← field_pow,degree_count D _ _ hd ht,hE,Finset.card_univ,Fintype.card_fin,
    pow_add] at hh
  simp only [Finset.mem_univ,Finset.filter_true] at hh
  rw [free_odd_pow _ _ he,mul_assoc,← pow_add] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hh

variable {ι R : Type} [Ring R] [Algebra ℂ R]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)

theorem tuple_profile (e : Fin n → B.Index ⊕ Y.Index) :
    Profile (degree G.odd ∘ (Sum.elim B.word (liftWord ∘ Y.word) ∘ e))
      (Sum.elim B.parity Y.parity ∘ e) (profile (marked e) h t r s) := by
  intro i
  simp only [Function.comp_apply,profile,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  cases e i with
  | inl b => simpa [show h+t+(r+s) = h+r+(t+s) by omega] using B.degree_eq b
  | inr y => simpa [lift_degree,labels] using Y.degree_eq y

end HTProof.Pairing.Defect
end
