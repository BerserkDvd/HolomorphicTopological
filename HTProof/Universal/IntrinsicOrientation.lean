module

public import HTProof.Universal.DefectOrientation
public import HTProof.Universal.IntrinsicCutWedge

/-!
# The sign of the contribution of a subgraph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`. The forms of the bulk edges have the dimension of the bulk as their
degree, and those of the defect edges the dimension of the defect.

Let `C` be a set of vertices with `τ(Γ[C]) = 0`. If the Schwinger times of the edges in `C` go to
zero, the form of the graph turns into the product of the form of the induced graph and that of the
contracted graph. The sign of this reordering is `insertionOrientation`. Its exponent is the sum of
four numbers. Three of them count the interchanges which separate the positions of the vertices in
`C` (`positionInv`), the propagators of the edges in `C` (`crossings`) and the times of these edges
(`Graph.crossings`) from the others, where a propagator counts with its degree. The fourth one is
the degree `innerDegree` of the product of the propagators in `C` times the degree of the product of
the other propagators and time differentials.

* `orientation_eq`: for `τ(Γ[C]) = 0` it is the sign `cutSign`, which is computed in
  `IntrinsicCutWedge.lean` from the order of all differentials, times a sign given by the numbers of
  the directions of the positions.
* `dir_tight_eq`: the number of all differentials for a graph with `τ(Γ) = 0`, which is used in the
  proof.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

/-- If `τ(Γ) = 0`, the number of the differentials of all positions and times is the degree of the
product of the propagators, plus one for a `dt`, plus the number of the directions in which all
vertices can be translated together. -/
theorem dir_tight_eq (ht : tau D G E Finset.univ h t r s = 0) :
    Fintype.card (Dir D m h t r s) =
      ((h+t)*m + (r+s)*Eᶜ.card) + 1 + Fintype.card (Root D h t r s) := by
  rw [dir_card,root_card]
  have h₃ : E.card + Eᶜ.card = m := by simp
  have hu : G.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeSet,edgeList]
  rw [tau,hu,Finset.univ_inter] at ht
  by_cases hd : D.Nonempty
  · have h₁ := Finset.card_pos.mpr hd
    have h₂ : D.card + Dᶜ.card = n := by simp
    simp [Defect.tau,Graph.tau,loss,edgeList] at ht
    zify [h₁] at h₂ h₃ ht
    rw [ite_eq_left hd]
    zify
    nlinarith
  · rw [ite_eq_right hd,Finset.not_nonempty_iff_eq_empty.mp hd,Finset.compl_empty,Finset.card_univ,
      Fintype.card_fin]
    simp [Defect.tau,Graph.tau,loss,edgeList,Finset.not_nonempty_iff_eq_empty.mp hd] at ht
    zify at h₃ ⊢
    nlinarith

private theorem parity {A B a b i o v k c e : ℕ} (p f : ℕ)
    (ht : i+a = A+1+o) (hb : v+o = i+k) (hc : c+e = a*b) :
    (-1 : ℂ)^(v+i) * ((-1)^f * (-1)^((i+a+o)*B) *
      (-1)^(b*o) * (-1)^(p+b*i+e) * (-1)^o * (-1)^(k+b+B)) =
      (-1)^(p+f+c+A*(B+b)) := by
  simp only [← pow_add]
  have he : v+i+(f+(i+a+o)*B+b*o+(p+b*i+e)+o+(k+b+B)) + 2*c =
      p+f+c+A*(B+b) + 2*(i+k+(o+1)*(B+b)) := by
    zify at ht hb hc ⊢
    linear_combination (B+b)*ht + hb + hc
  have hh := congrArg ((-1 : ℂ) ^ ·) he
  rwa [pow_add,pow_add _ _ (2 * (i+k+(o+1)*(B+b))),
    (even_two.mul_right _).neg_one_pow,(even_two.mul_right _).neg_one_pow,mul_one,mul_one] at hh

variable (C : Finset (Fin n))

/-- The degree of the product of the propagators of the edges in `C`: `h+t` for every edge, and
`r+s` more for every bulk edge. -/
def innerDegree (h t r s : ℕ) :=
  (h+t)*(G.edgeSet C).card + (r+s)*(innerSpecies G E C)ᶜ.card

/-- **The sign of the contribution of the set `C`.** It is the sign for separating the positions,
the propagators and the times of the graph induced on `C` from those of the contracted graph, where
each edge counts with the degree of its propagator. -/
def insertionOrientation (h t r s : ℕ) : ℂ :=
  (-1)^(positionInv D Cᶜ h t r s +
    crossings (G.edgeSet C) (edgeDegree E h t r s) (List.finRange m) +
    Graph.crossings (G.edgeSet C) (G.edgeSet C)ᶜ +
    innerDegree G E C h t r s * (wedgeDegree G E C h t r s + (G.edgeSet C)ᶜ.card))

/-- If `τ(Γ[C]) = 0`, then `insertionOrientation` is `(-1)^(M + N)` times the sign `cutSign`. Here
`M` is the number of the directions of the positions of all vertices, and `N` that for the vertices
in `C`. -/
theorem orientation_eq (ht : tau D G E C h t r s = 0) :
    (-1 : ℂ)^(totalWidth D h t r s + totalWidth (innerMarks D C) h t r s) *
      cutSign D G E C h t r s = insertionOrientation D G E C h t r s := by
  have hi : tau (innerMarks D C) (G.induced C) (innerSpecies G E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  have hh := dir_tight_eq _ _ _ hi
  rw [dir_card] at hh
  rw [cutSign,edgeSign,after_eq,before_eq,inner_width,dir_card,dir_card]
  exact parity (positionInv D Cᶜ h t r s) _ hh (width_balance D C)
    (crossings_add_reverse (G.edgeSet C) (G.edgeSet C)ᶜ disjoint_compl_right)

end HTProof.Graph.Defect.Intrinsic
end
