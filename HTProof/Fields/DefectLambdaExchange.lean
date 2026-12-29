module

public import HTProof.Fields.DefectLambdaExterior

/-!
# The contribution of a matching after a permutation of the letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). Let the letters at the vertices be
written in another order. The contribution of a matching to a bracket of inputs with momenta changes
by the Koszul sign for the exchange of letters at the same vertex (`term_move`). The signs for the
order of the pairs and for the order of the letters which are left over cancel against the change of
the coefficient of the matching. By this property the bracket can be defined for local operators at
the vertices, and not only for words.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Koszul JetWord

variable [Ring R] [Algebra ℂ R] (G : PairingData ι (h+r) (t+s))
  (D : Finset (Fin (n+1))) (hc : 0 < r+s) (μ : Fin (n+1) → Lambda.Mom (h+r))
  (ℏ b : R) (w : Fin l → Fin (n+1)) (a : Fin l → ι)

variable {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

/-- **The contribution of a matching after a permutation `π` of the letters** changes by the Koszul
sign `withinSign` for the letters at the same vertex. The propagator is graded symmetric, a vertex
is on the defect, and there are at least two vertices. -/
theorem term_move (hG : G.fields.Compatible) (hd : D.Nonempty) (hn : 0 < n)
    (u : Reindex w w' π) (p : Matching w) (U : Jets (Fin l) (h+r)) :
    term G D hc μ ℏ b (a ∘ π.symm) (u.move p) (rename (Prod.map π id) U) =
      withinSign (oddPlaces G.odd a) w π • term G D hc μ ℏ b a p U := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [term_eq,term_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [dite_eq_left (hm.mpr hp),dite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hcard : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    rw [u.arrange_move,exterior_move G.odd D hc μ t _ _ _ hp.2 hd hp.1
      (hn.trans_le (Nat.le_of_succ_le_succ (edge_bound _ hp.1))) _ _ _ (u.move_src p) (u.move_tgt p)
      _ _ _ _ hb hr,oddPlaces_move,
      u.factor (s := oddPlaces G.odd a) p (G.fields.pair_parity a) (G.fields.transports a hG π),
      show oddPlaces G.odd (a ∘ freeLabel p) = freeOdd p (oddPlaces G.odd a) from
        G.fields.free_odd a p,← TensorProduct.smul_tmul',
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hcard],
      smul_smul,smul_smul]
    congr 1
    have ha := edgeOrder_sq (u.edges p) (h+r+(t+s))
    have ho := orientation_sq (Reindex.turned π p) (h+r+(t+s))
    have hf := letterSign_sq (freeOdd p (oddPlaces G.odd a)) (u.free p)
    generalize edgeOrder (u.edges p) (h+r+(t+s)) = x, Graph.orientation (Reindex.turned π p) (h+r+(t+s)) = y,
      letterSign (freeOdd p (oddPlaces G.odd a)) (u.free p) = z at *
    linear_combination withinSign (oddPlaces G.odd a) w π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p * (y^2*z^2*ha + z^2*ho + hf)
  · rw [dite_eq_right (mt hm.mp hp),dite_eq_right hp,smul_zero]

end HTProof.Pairing.Defect.Momentum
end
