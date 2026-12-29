module

public import HTProof.Fields.MatchingLetters
public import HTProof.Fields.ReindexWick

/-!
# A product over the letters of a matching

Layer F, for statements D8 and D22 of `SPEC.md`. For a matching of the letters every letter is the
first or the second letter of a pair, or it remains (`places_first`, `places_second`,
`places_free`). So a product over all letters is a product over the pairs times a product over the
remaining letters (`prod_letters`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

variable {n l : ℕ} {w : Fin l → Fin (n+1)} (p : Matching w)

theorem places_first (e : Fin p.val.card) : places p (ofLex (label p e)).1 = .inl e :=
  (places p).apply_symm_apply (.inl e)

theorem places_second (e : Fin p.val.card) : places p (ofLex (label p e)).2 = .inr (.inl e) :=
  (places p).apply_symm_apply (.inr (.inl e))

theorem places_free (j : Fin (unused p).card) : places p (freeLabel p j) = .inr (.inr j) :=
  (places p).apply_symm_apply (.inr (.inr j))

/-- **A product over all letters** is a product over the pairs and over the remaining letters. -/
theorem prod_letters {K : Type*} [CommMonoid K] (z : Fin l → K) :
    ∏ i, z i = (∏ e ∈ p.val, z (ofLex e).1 * z (ofLex e).2) * ∏ j, z (freeLabel p j) := by
  rw [← prod_labels p fun e => z (ofLex e).1 * z (ofLex e).2, Finset.prod_mul_distrib, mul_assoc]
  refine ((places p).symm.prod_comp z).symm.trans ?_
  exact (Fintype.prod_sum_type _).trans (congrArg _ (Fintype.prod_sum_type _))

end HTProof.Pairing
end
