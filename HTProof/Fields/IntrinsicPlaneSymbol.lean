module

public import HTProof.Fields.IntrinsicMixedSymbol

/-!
# The polynomial of a graph with all vertices and edges on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The momentum polynomial `symbol` of a graph
(`IntrinsicStencil.lean`) has the momenta in all holomorphic directions of the bulk as variables.
Let all vertices be on the defect, let all edges be defect edges, and let the derivatives in the
shifts of the edges be along the defect. Then it is the polynomial of the same graph in the theory
on the defect, up to a sign (`plane_symbol`).

A polynomial in derivatives along the defect becomes one in the derivatives of the bulk by
`extendDir`. This is compatible with the operations on such polynomials: the replacement of the
derivatives of paired letters by derivatives in the shifts (`differences_extend`) and the
substitution of the momenta by the derivatives of letters (`substitute_extend`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 152000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
open Graph.Defect.Intrinsic (extendIndex planePoly purePoly)
variable {n m k l h t r s : ℕ} {ι κ : Type}

/-- A holomorphic direction along the defect as a direction of the bulk, with an index `i.1` for the
letter or the edge. -/
def extendDir (r : ℕ) {α : Type} (i : α × Fin h) : α × Fin (h+r) :=
  (i.1,Fin.castAdd r i.2)

/-- For derivatives along the defect the replacement of the derivatives of paired letters by
derivatives in the shifts of the edges is the same in the bulk and on the defect. -/
theorem differences_extend (P : Jets (Letter m (Fin k)) h) :
    differences m (Fin k) (h+r) (rename (extendDir r) P) =
      rename (extendDir r) (differences m (Fin k) h P) := by
  have he : (differences m (Fin k) (h+r)).comp (rename (extendDir r)) =
      (rename (extendDir r)).comp (differences m (Fin k) h) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i|i|i,j⟩ <;> simp [differences,extendDir]
  exact DFunLike.congr_fun he P

/-- A product of derivatives `q` in the shifts of the edges and of a polynomial in the derivatives
of the letters, as a polynomial in the derivatives of the bulk. -/
theorem rename_word (q : List (Fin m × Fin h)) (P : Jets (Fin k) h) :
    rename (extendDir r) (wordJet q.get P) =
      wordJet (q.map (extendIndex r)).get (rename (extendDir r) P) := by
  rw [wordJet,wordJet,map_mul,map_prod,rename_rename,rename_rename]
  congr 1
  refine Fintype.prod_equiv (finCongr (List.length_map (f := extendIndex r) (as := q)).symm)
    _ _ fun i => ?_
  simp [extendDir,extendIndex]

variable (F : Graph (n+1) m) (ρ : Fin k → Fin (n+1)) (hc : 0 < r+s)

/-- For momenta along the defect the substitution of the momentum of a vertex by the derivatives of
its letters is the same in the bulk and on the defect. -/
theorem substitute_extend (Q : Jets (Fin (n+1)) h) :
    substitute ρ (h+r) (rename (extendIndex r) Q) =
      rename (extendDir r) (substitute ρ h Q) := by
  have he : (substitute ρ (h+r)).comp (rename (extendIndex (h := h) r)) =
      (rename (extendDir r)).comp (substitute ρ h) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    simp only [AlgHom.comp_apply,rename_X,substitute,aeval_X,jetAt,map_sum,
      apply_ite (rename _),map_zero]
    rfl
  exact DFunLike.congr_fun he Q

/-- **The polynomial of a connected graph with all vertices and edges on the defect** is that of the
theory on the defect, times the sign `(-1)^(p n)` for `n+1` vertices and the dimension `p = h+t` of
the defect. -/
theorem plane_symbol (hg : F.Connected) (q : List (Fin m × Fin h)) :
    symbol Finset.univ F Finset.univ t hc (q.map (extendIndex r)) =
      Pairing.diagonal (h+t) (n+1) • rename (extendIndex r) (bulkPoly F t q) := by
  have he : (Finset.univ : Finset (Fin m)) ⊆ F.edgeSet Finset.univ := by
    intro i _
    simp [Graph.mem_edgeList]
  have hh : (Finset.univ : Finset (Fin m)) = Finset.univ ∧
      ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q.map (extendIndex r) := ⟨rfl,q,rfl⟩
  have hi : Function.Injective (extendIndex (h := h) (n := m) r) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [extendIndex] using e
  have hq : hh.2.choose = q := List.map_injective_iff.mpr hi hh.2.choose_spec
  rw [symbol,dite_eq_left hg,dite_eq_left Finset.univ_nonempty,dite_eq_left he,
    Graph.Defect.Intrinsic.markedPoly,dite_eq_right (by simp),purePoly,dite_eq_left hh,hq,planePoly,
    smul_smul,mul_left_comm,inv_mul_cancel₀ (vertexFactor_ne h),mul_one,Pairing.diagonal,
    ← mul_assoc,square_sign]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
