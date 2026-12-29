module

public import HTProof.Universal.DefectCutPull
public import HTProof.Analysis.TopSign

/-!
# The number of the differentials of a graph with vertices on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The differentials of the
configurations with the vertices `D` on the defect are those of the positions of the vertices, `h+t`
for a vertex on the defect and `h+r+t+s` for the others (`vertex_card`), and those of the times. So
a sum over them is a sum over the vertices and a sum over the edges (`dir_sum`), and their number is
`dir_card`.

For a graph with `m` edges and `τ = 0` this number is `d m + 1`, where `d = h+r+t+s`, plus the
number of the directions in which all vertices can be moved together, `Root` (`dir_tight_eq`). These
are the directions along the defect if a vertex lies on the defect, and all directions if not
(`root_card`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The number of the directions in which all vertices can be moved together: `h+t` if a vertex lies
on the defect, and `h+r+t+s` if not. -/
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

/-- The directions in which the vertex `v` can be moved. -/
abbrev AtVertex (h t r s : ℕ) (v : Fin n) := Root ({v} ∩ D) h t r s

/-- The set `{v} ∩ D` is not empty if and only if the vertex `v` lies on the defect. -/
theorem at_mark (v : Fin n) : ({v} ∩ D).Nonempty ↔ v ∈ D := by
  simp [Finset.Nonempty]

/-- The number of the directions of a vertex is `width`. -/
theorem vertex_card (v : Fin n) : Fintype.card (AtVertex D h t r s v) = width D h t r s v := by
  simp only [AtVertex,root_card,at_mark,width]

/-- The differentials of the position of the vertex `v`. -/
def posDir (m : ℕ) (v : Fin n) (a : AtVertex D h t r s v) : Dir D m h t r s :=
  ⟨pos v a.val,(kept_pos _ _ _).mpr fun hv => a.prop ((at_mark D v).mpr hv)⟩

/-- The differential of the time of the edge `e`. -/
def clockDir (h t r s : ℕ) (e : Fin m) : Dir D m h t r s :=
  ⟨time e,fun v _ _ => (pos_ne_time v _ e).symm⟩

/-- **A sum over all differentials** is a sum over the vertices and their directions plus a sum over
the edges. -/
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

/-- **The number of the differentials** for a graph with `n` vertices and `m` edges is
`(h+t) n + (r+s) b + m`, where `b` is the number of the vertices which are not on the defect. -/
theorem dir_card :
    Fintype.card (Dir D m h t r s) = (h+t)*n + (r+s)*Dᶜ.card + m := by
  have he := dir_sum D (fun _ : Dir D m h t r s => 1)
  simpa [vertex_card,width_sum,show Finset.univ \ D = Dᶜ by ext; simp] using he

/-- **The number of the differentials if `τ = 0`**: the `d` differentials of each propagator, one
differential of a time, and the directions in which all vertices can be moved together. -/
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
