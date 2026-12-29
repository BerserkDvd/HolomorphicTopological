module

public import HTProof.Fields.DefectStencil
public import HTProof.Universal.IntrinsicMarkedPoly
public import HTProof.Universal.IntrinsicSurface

/-!
# The momentum polynomial of a graph which is contracted to one vertex

Layer F, for statement D8 of `SPEC.md`, section 7. If a connected graph is contracted to one vertex,
it acts on the test form as a polynomial in the momenta of its vertices. `symbol` is this
polynomial, for given holomorphic derivatives in the shifts of the edges. Let `D` be the set of the
vertices on the defect. There are three cases.

* If `D` is empty, it is the polynomial `I_Γ` of the bulk theory, times `(-1)^(d (n-1))` for `n`
  vertices and the dimension `d` of the bulk. It is zero if the graph is not Laman.
* If there are vertices of both kinds, it is `mixedPoly`, the polynomial of the limit of the
  boundary terms at small scales.
* If all vertices are on the defect, it is the polynomial `I_Γ` of the theory on the defect, times
  `(-1)^(p (n-1))` for the dimension `p` of the defect. It is zero if the graph is not Laman for
  this dimension, if an edge is not a defect edge, or if a derivative is normal to the defect.

In the last two cases the factor `vertexFactor h = π^(-h)` of the integral over the defect is
divided out. The polynomial does not depend on the order of the derivatives (`symbol_perm`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (hc : 0 < r+s)

/-- **The momentum polynomial of the graph `G`** which is contracted to one vertex. The vertices in
`D` are on the defect, `E` is the set of the defect edges, and `q` is the list of the holomorphic
derivatives in the shifts of the edges. The variables are the momenta of the vertices. The
polynomial is zero if `G` is not connected. -/
def symbol (t : ℕ) (hc : 0 < r+s) (q : List (Fin m × Fin (h+r))) : Momenta n h r :=
  if hg : G.Connected then
    if hd : D.Nonempty then
      if he : E ⊆ G.edgeSet D then
        (vertexFactor h)⁻¹ • Graph.Defect.Intrinsic.markedPoly D G E q t hg hd he hc
      else 0
    else if G.Laman (h+r) (t+s) then
      (-1 : ℂ)^((h+r+(t+s))*(n-1)) • G.substituteI (t+s) q X
    else 0
  else 0

open Graph.Defect.Intrinsic in
private theorem plane_perm {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v)
    : purePoly G E u t = purePoly G E v t := by
  have hm {u v : List (Fin m × Fin (h+r))} (hv : u.Perm v)
      (h₁ : E = Finset.univ ∧ ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = u) :
      E = Finset.univ ∧ ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = v := by
    obtain ⟨he,w,rfl⟩ := h₁
    have hf : Relation.Comp (fun p q => p = List.map (extendIndex r) q)
        List.Perm v w := by rw [List.eq_map_comp_perm]; exact hv.symm
    obtain ⟨z,hz,_⟩ := hf
    exact ⟨he,z,hz.symm⟩
  unfold purePoly
  split
  · rename_i h₁
    have h₂ := hm hu h₁
    rw [dite_eq_left h₂]
    have hi : Function.Injective (extendIndex (n := m) (h := h) r) := by
      rintro ⟨i,j⟩ ⟨k,l⟩ he
      simpa [extendIndex] using he
    have hw : h₁.2.choose.Perm h₂.2.choose := by
      rw [← List.map_perm_map_iff hi,h₁.2.choose_spec,h₂.2.choose_spec]
      exact hu
    unfold planePoly bulkPoly
    split
    · rename_i hg
      by_cases ht : 0 < h+t
      · rw [bulk_perm G hg ht hw]
      have he (q : List (Fin m × Fin h)) : q = [] := by
        cases q with
        | nil => rfl
        | cons i q => have := i.2.isLt; omega
      rw [he h₁.2.choose,he h₂.2.choose]
    · rfl
  · rename_i hn
    rw [dite_eq_right (fun h₂ => hn (hm hu.symm h₂))]

/-- The polynomial does not depend on the order of the derivatives. -/
theorem symbol_perm {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v) :
    symbol D G E t hc u = symbol D G E t hc v := by
  unfold symbol
  split
  · rename_i hg
    split
    · rename_i hd
      split
      · rename_i he
        unfold Graph.Defect.Intrinsic.markedPoly
        split
        · rename_i hU
          rw [Graph.Defect.Intrinsic.mixed_perm D G E hc hg hd hU he hu]
        · rw [plane_perm G E hu]
      · rfl
    · split
      · rename_i hl
        rw [bulk_perm G hl (by omega) hu]
      · rfl
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
