module

public import HTProof.Fields.DefectExpansion
public import HTProof.Fields.DefectSigns

/-!
# The parity of the interaction at the contracted vertex

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). A vertex is integrated
over the defect, of dimension `h+t`, or over the bulk, of dimension `d = h+r+t+s` (`width`). Let a
set `C` of vertices be contracted to one vertex. The new vertex is on the defect if one of the
vertices in `C` is, and `rootDegree` is the dimension of its plane.

* `degree_count`: if `τ(Γ[C]) = 0`, the sum of the dimensions for the vertices in `C` is `d-1` times
  the number of the edges in `C`, plus the dimension for the new vertex, plus one.
* `output_sign`, `output_parity`: so the letters left over in `C` and the coefficients have together
  the parity of the dimension for the new vertex plus one. This does not depend on the number of the
  vertices in `C` which are on the defect.
* `tuple_profile`: the words of two couplings of the parities `d` and `h+t` have the parities given
  by `width`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Koszul Operator JetWord
open scoped Classical

variable {n m h t r s l : ℕ} (D C : Finset (Fin n))

export Graph.Defect (width width_sum)

/-- The dimension of the plane of the new vertex, after the contraction of the vertices in `C`:
`h+t` if one of them is on the defect, and `h+r+t+s` if not. -/
def rootDegree (D C : Finset (Fin n)) (h t r s : ℕ) :=
  h+t + if (C ∩ D).Nonempty then 0 else r+s

/-- **The count of the dimensions.** If `τ(Γ[C]) = 0`, the sum of the dimensions for the vertices in
`C` is `d-1` for each edge in `C`, plus the dimension for the new vertex, plus one. Here `d` is the
dimension of the bulk. -/
theorem degree_count (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) :
    ∑ i ∈ C, width D h t r s i =
      (h+r+(t+s)-1)*(G.edgeSet C).card + (rootDegree D C h t r s + 1) := by
  rw [width_sum,rootDegree]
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

/-- Let `τ(Γ[C]) = 0`, and let the vertices have the total parities given by `width`. Then the odd
letters and the coefficients at the vertices in `C`, the dimension for the new vertex and one have
together the parity of `d-1` for each edge in `C`. -/
theorem output_sign (G : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D G C h t r s = 0) {f u : Fin n → ℕ}
    (hp : Profile f u (width D h t r s)) :
    (-1 : ℂ)^((∑ i ∈ C, f i) + (rootDegree D C h t r s+1 + ∑ i ∈ C, u i)) =
      (-1 : ℂ)^((h+r+(t+s)-1)*(G.edgeSet C).card) := by
  rw [add_comm (rootDegree D C h t r s+1),← add_assoc,pow_add,profile_sum _ _ _ C hp,
    degree_count D C G hd ht,pow_add,mul_assoc,negOne_sq,mul_one]

/-- **The parity of the output.** If the whole graph has `τ = 0`, the odd letters which are left
over and the coefficients have together the parity of the dimension of the plane of the output plus
one. -/
theorem output_parity (D : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (p : Matching w)
    (σ : Finset (Fin l)) (u : Fin (n+1) → ℕ) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.tau D (graph p) Finset.univ h t r s = 0)
    (he : EdgeParity σ (rankOf p) (h+r+(t+s)))
    (hp : Profile (count σ w) u (width D h t r s)) :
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

/-- The words of a coupling in the bulk and a coupling on the defect have, together with their
coefficients, the parities of the dimensions of their planes. -/
theorem tuple_profile (e : Fin n → B.Index ⊕ Y.Index) :
    Profile (degree G.odd ∘ (Sum.elim B.word (liftWord ∘ Y.word) ∘ e))
      (Sum.elim B.parity Y.parity ∘ e) (width (marked e) h t r s) := by
  intro i
  simp only [Function.comp_apply,width,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  cases e i with
  | inl b => simpa [show h+t+(r+s) = h+r+(t+s) by omega] using B.degree_eq b
  | inr y => simpa [lift_degree,labels] using Y.degree_eq y

end HTProof.Pairing.Defect
end
