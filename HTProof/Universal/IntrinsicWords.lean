module

public import HTProof.Universal.DefectCoordinates
public import HTProof.Universal.IntrinsicRank

/-!
# The factors of the derivatives in the shifts on the defect

Layer U, for statement U8 of `SPEC.md` with a defect (section 7).

A derivative in the shift `z_e^a` of an edge multiplies the integrand by `-y_e^a`, where
`y = x̄ / t` for the difference `x` of the positions of its ends and its Schwinger time `t`. The
file computes these factors on the configurations with the vertices in `D` on the defect.

* `shift_zero`: for an edge between two vertices on the defect the factor of a normal derivative is
  zero.
* `shift_right`: for a bulk edge the factor of a normal derivative is that of the corresponding edge
  of the graph `G.contract D` at the normal positions, with the defect at the origin. One end of the
  edge may be on the defect.
* `split_word`: the product of the factors of a word is identically zero, or it is the product of
  the factors of a word of tangential derivatives on all edges and of a word of normal derivatives
  on the bulk edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
variable {k : ℕ}

/-- The function `y` of a bulk edge in a normal direction is that of the corresponding edge of the
contracted graph, at the normal positions of the bulk vertices. -/
theorem shift_right (i : Fin (G.edgeSet D)ᶜ.card) (a : Fin r) (z : Points D h t r s m) :
    yCoord (Fin.natAdd h a) (G.lift.anchoredEdgeMap (clocks D G i) (ambient D z)) =
      yCoord a ((G.contract D).anchoredEdgeMap i (z.1.2,z.2 ∘ clocks D G)) := by
  have hh (v : Fin n) : anchorPos _ r s z.1.2 (collapse D v) =
      normalPos (ambient D z) v := by
    have hp := normal_eq D (on_ambient D z) v
    rw [normal_ambient] at hp
    exact hp
  rw [G.lift_anchoredEdgeMap,yCoord,yCoord,anchoredEdgeMap_fst,anchoredDiff_apply]
  simp only [contract,hh]
  rfl

/-- The function `y` of an edge between two vertices on the defect is zero in the normal
directions. -/
theorem shift_zero {e : Fin m} (he : e ∈ G.edgeSet D) (a : Fin r) (z : Points D h t r s m) :
    yCoord (Fin.natAdd h a) (G.lift.anchoredEdgeMap e (ambient D z)) = 0 := by
  obtain ⟨ha,hb⟩ := (G.mem_edgeSet D e).mp he
  rw [G.lift_anchoredEdgeMap,yCoord,edgeMap_apply]
  simp only [Prod.fst_sub,Pi.sub_apply,(on_ambient D z _ ha).1,(on_ambient D z _ hb).1,
    sub_zero,map_zero,zero_div]

/-- **The factors of a word of derivatives in the shifts.** On the configurations with the vertices
in `D` on the defect their product is identically zero, or it is the product for a word `q` of
tangential derivatives on all edges and a word `w` of normal derivatives on the bulk edges. -/
theorem split_word (u : Fin k → Fin m × Fin (h+r)) :
    (∀ z : Points D h t r s m, G.lift.zFactor u (ambient D z) = 0) ∨
    ∃ (b c : ℕ) (q : Fin b → Fin m × Fin h) (w : Fin c → Fin (G.edgeSet D)ᶜ.card × Fin r),
      ∀ z : Points D h t r s m, G.lift.zFactor u (ambient D z) =
        G.lift.zFactor q (z.1.1,z.2) * (G.contract D).zFactor w (z.1.2,z.2 ∘ clocks D G) := by
  induction k with
  | zero =>
    exact .inr ⟨0,0,Fin.elim0,Fin.elim0,fun z => by simp [zFactor]⟩
  | succ k ih =>
    rcases ih (u ∘ Fin.succ) with hz|⟨b,c,q,w,he⟩
    · left
      intro z
      specialize hz z
      simp only [zFactor,Function.comp_apply] at hz
      rw [zFactor,Fin.prod_univ_succ,hz,mul_zero]
    rcases Fin.addCases (motive := fun i =>
      (∃ a, Fin.castAdd r a = i) ∨ (∃ a, Fin.natAdd h a = i))
      (fun a => .inl ⟨a,rfl⟩) (fun a => .inr ⟨a,rfl⟩) (u 0).2 with ⟨a,ha⟩ | ⟨a,ha⟩
    · refine .inr ⟨b+1,c,Fin.cons ((u 0).1,a) q,w,fun z => ?_⟩
      specialize he z
      simp only [zFactor,Function.comp_apply] at he
      rw [zFactor,Fin.prod_univ_succ,← ha,shift_left,he,zFactor,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,zFactor,mul_assoc]
    · by_cases hd : (u 0).1 ∈ G.edgeSet D
      · left
        intro z
        rw [zFactor,Fin.prod_univ_succ,← ha,shift_zero D G hd,neg_zero,zero_mul]
      obtain ⟨i,hi⟩ := (G.outerEdge D).surjective ⟨_,Finset.mem_compl.mpr hd⟩
      have hei : clocks D G i = (u 0).1 := congrArg Subtype.val hi
      refine .inr ⟨b,c+1,q,Fin.cons (i,a) w,fun z => ?_⟩
      specialize he z
      simp only [zFactor,Function.comp_apply] at he
      rw [zFactor,Fin.prod_univ_succ,← ha,← hei,shift_right D G,he,zFactor,zFactor,
        Fin.prod_univ_succ (n := c)]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact mul_left_comm _ _ _

end HTProof.Graph.Defect.Intrinsic
end
