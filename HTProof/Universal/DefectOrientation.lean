module

public import HTProof.Universal.DefectDimensions

/-!
# The orientation of a mixed graph insertion

Section 7, U8(d). Tightness cancels the mixed terms involving the
root, exterior clocks and relative positions. Only a weighted vertex
shuffle and a degree d − 1 edge shuffle survive.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

theorem edge_sign_eq (d : ℕ) :
    edgeSign G C d = (-1 : ℂ)^(d * crossings (G.edgeSet C) (G.edgeSet C)ᶜ) := by
  have hu : (List.finRange m).toFinset = Finset.univ := by ext; simp
  have hc : Finset.univ.filter (fun i => i ∉ G.edgeSet C) = (G.edgeSet C)ᶜ := by ext; simp
  rw [edgeSign,invCount_ordered _ _ (List.sortedLT_finRange _).pairwise,hu,hc,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← pow_mul]
  rfl

theorem reverse_count (S : Finset (Fin m)) :
    crossings S Sᶜ + crossings Sᶜ S = S.card * Sᶜ.card := by
  simp only [crossings,Finset.card_filter]
  rw [Finset.sum_comm (s := Sᶜ),← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ S, ∑ _j ∈ Sᶜ, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hn : i ≠ j := fun h => Finset.mem_compl.mp hj (h ▸ hi)
      rcases lt_or_gt_of_ne hn with h|h <;> simp [h,h.not_gt]
    _ = _ := by simp

private theorem parity {d a b i o v k c e : ℕ} (p : ℕ)
    (hd : 0 < d) (ht : i+a = d*a+1+o) (hb : v+o = i+k) (hc : c+e = a*b) :
    (-1 : ℂ)^(v+i) * ((-1)^ (d*c) * (-1)^((i+a+o)*(d*b)) *
      (-1)^(b*o) * (-1)^(p+b*i+e) * (-1)^o * (-1)^(k+b+d*b)) =
      (-1)^(p+(d-1)*c) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,← pow_add]
  have he : v+i+( (d+1)*c+(i+a+o)*((d+1)*b)+b*o+(p+b*i+e)+o+(k+b+(d+1)*b)) =
      p+d*c + (d+2)*(d+1)*(a*b) + 2*((b+(d+1)*b)*(o+1)+(o+v)) := by
    zify at ht hb hc ⊢
    linear_combination (b+(d+1)*b)*ht - hb + hc
  have h := Nat.even_mul_pred_self (d+2)
  rw [show d+2-1=d+1 by omega] at h
  rw [he,pow_add,pow_add,(h.mul_right _).neg_one_pow,(even_two.mul_right _).neg_one_pow,
    mul_one,mul_one]

def insertionOrientation (h t r s : ℕ) : ℂ :=
  (-1)^(positionInv D Cᶜ h t r s + (h+r+(t+s)-1)*crossings (G.edgeSet C) (G.edgeSet C)ᶜ)

theorem orientation_eq (hd : 0 < h+r+(t+s)) (ht : tau D G C h t r s = 0) :
    (-1 : ℂ)^(totalWidth D h t r s + totalWidth (innerMarks D C) h t r s) *
      cutSign D G C h t r s = insertionOrientation D G C h t r s := by
  have hi : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  have hh := dir_tight_eq _ _ hi
  rw [dir_card] at hh
  rw [cutSign,edge_sign_eq,after_eq,before_eq,inner_width,dir_card,dir_card,wedgeDegree]
  exact parity (positionInv D Cᶜ h t r s) hd hh (width_balance D C) (reverse_count (G.edgeSet C))

end HTProof.Graph.Defect
end
