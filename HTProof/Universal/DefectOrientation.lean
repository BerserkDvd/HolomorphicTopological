module

public import HTProof.Universal.DefectDimensions

/-!
# The sign of the contribution of a set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). For a set `C` of vertices of a
graph `Γ` the differentials of the graph are split into those of the induced graph `Γ[C]` and those
of the contracted graph. The reordering gives the sign `cutSign`. If `τ(Γ[C]) = 0`, this sign and
the signs from the numbers of the differentials of the positions combine to

  `insertionOrientation D G C h t r s = (-1)^(I + (d-1) J)`   with `d = h+r+t+s`

(`orientation_eq`). Here `I` is the sum, over the pairs of a vertex in `C` and a later vertex
outside `C`, of the products of the numbers of directions of the two vertices (`width`). The number
`J` counts the pairs of an edge of `Γ[C]` and an earlier edge outside `Γ[C]` (`crossings`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The sign of moving the propagators of the edges in `C`, that is, with both ends in `C`, to the
front of the product of all propagators, which are forms of degree `d`. The exponent is `d` times
the number of the pairs of an edge in `C` and an earlier edge outside `C`. -/
theorem edge_sign_eq (d : ℕ) :
    edgeSign G C d = (-1 : ℂ)^(d * crossings (G.edgeSet C) (G.edgeSet C)ᶜ) := by
  have hu : (List.finRange m).toFinset = Finset.univ := by ext; simp
  have hc : Finset.univ.filter (fun i => i ∉ G.edgeSet C) = (G.edgeSet C)ᶜ := by ext; simp
  rw [edgeSign,invCount_ordered _ _ (List.sortedLT_finRange _).pairwise,hu,hc,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← pow_mul]
  rfl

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

/-- The sign of the contribution of `C`, in terms of the orders of the vertices and of the edges and
of the numbers of directions of the vertices. -/
def insertionOrientation (h t r s : ℕ) : ℂ :=
  (-1)^(positionInv D Cᶜ h t r s + (h+r+(t+s)-1)*crossings (G.edgeSet C) (G.edgeSet C)ᶜ)

/-- For a set `C` of vertices with `τ(Γ[C]) = 0` the sign `cutSign`, multiplied by the signs from
the numbers of the differentials of the positions, is `insertionOrientation`. -/
theorem orientation_eq (hd : 0 < h+r+(t+s)) (ht : tau D G C h t r s = 0) :
    (-1 : ℂ)^(totalWidth D h t r s + totalWidth (innerMarks D C) h t r s) *
      cutSign D G C h t r s = insertionOrientation D G C h t r s := by
  have hi : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  have hh := dir_tight_eq _ _ hi
  rw [dir_card] at hh
  rw [cutSign,edge_sign_eq,after_eq,before_eq,inner_width,dir_card,dir_card,wedgeDegree]
  exact parity (positionInv D Cᶜ h t r s) hd hh (width_balance D C) 
    (crossings_add_reverse (G.edgeSet C) (G.edgeSet C)ᶜ disjoint_compl_right)

end HTProof.Graph.Defect
end
