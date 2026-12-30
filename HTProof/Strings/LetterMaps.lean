module

public import HTProof.Fields.GradedProduct
public import HTProof.Strings.Faithful
public import HTProof.Strings.SurfaceGenus

/-!
# Maps of letters, and the order of the letters

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. A map of letters which preserves the parities
gives a map of the algebras of cyclic words (`mapWords`).

For a permutation `π` of `k` letters `cycleProduct π` is the product of the cyclic words along the cycles of `π`. If the
letters are numbered in another way, by a bijection `ρ`, the product changes by the sign of Koszul
(`cycleProduct_renumber`). It is enough to prove this for letters which are all different. For them it follows from the
values for matrices of all sizes.

The sign for a reordered product is `ordered_move` in `Fields/GradedProduct.lean`. This lemma is about elements of an
associative algebra, so it belongs to layer A too.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Pairing (letterSign orderedProduct orderedProduct_ofFn ordered_move)
open Pairing.Operator (homogeneous_commute)
open Point (var par)
open scoped Classical

/-! ## Maps of letters -/

section Map

variable {I I' : Type} {odd : I → Bool} {odd' : I' → Bool} (f : I → I') (hf : ∀ i, odd' (f i) = odd i)

include hf in
theorem deg_map (w : List I) : deg odd' (w.map f) = deg odd w := by
  simp only [deg, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => congrArg Bool.toNat (hf i))

/-- **The map of the algebras of cyclic words** which replaces every letter `i` by `f i`. -/
def mapWords : Str odd →ₐ[ℂ] Str odd' :=
  lift odd (fun w => word odd' (w.map f))
    (fun u v => by rw [word_comm, deg_map f hf, deg_map f hf])
    (isCyclic_iff.mpr fun i u => by
      have h := isCyclic_iff.mp (word_cyclic odd') (f i) (u.map f)
      rw [deg_map f hf, show par odd' (f i) = par odd i from congrArg Bool.toNat (hf i)] at h
      rw [List.map_cons, h, List.map_append, List.map_singleton])

theorem mapWords_word (w : List I) : mapWords f hf (word odd w) = word odd' (w.map f) := lift_word _ _ _ _ _

theorem mapWords_cycleProduct {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    mapWords f hf (cycleProduct odd π w) = cycleProduct odd' π fun s => (w s).map f := by
  induction r with
  | zero => rw [cycleProduct, cycleProduct, map_one]
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, cycleProduct_fixed, map_mul, mapWords_word, ih]
      rfl
    · rw [cycleProduct_succ, cycleProduct_succ, map_smul, ih]
      have h (x : Fin r) : deg odd' (Fin.tail (fun s => (w s).map f) x) = deg odd (Fin.tail w x) :=
        deg_map f hf _
      rw [deg_map f hf, Finset.sum_congr rfl fun x _ => h x]
      congr 2
      funext x
      by_cases hx : x = e.symm u
      · subst hx
        rw [Function.update_self, Function.update_self, List.map_append]
        rfl
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
        rfl

end Map

/-! ## The order of the letters -/

/-- The number of the cycles does not depend on the names of the points. -/
theorem cycleCount_conj {k k' : ℕ} (ρ : Fin k ≃ Fin k') (π : Perm (Fin k)) :
    cycleCount (ρ.permCongr π) = cycleCount π := by
  rw [cycleCount_card, cycleCount_card]
  refine (Nat.card_congr (Quot.congr ρ fun x y => ?_)).symm
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]

variable {I : Type} (odd : I → Bool)

/-- The places of the odd letters. -/
def oddLetters {k : ℕ} (i : Fin k → I) : Finset (Fin k) := Finset.univ.filter fun s => odd (i s) = true

/-- The letters which are all different. -/
private theorem renumber_different {k k' : ℕ} (o : Fin k → Bool) (ρ : Fin k ≃ Fin k') (π : Perm (Fin k)) :
    cycleProduct o (ρ.permCongr π) (fun t => [ρ.symm t]) =
      letterSign (oddLetters o id) ρ • cycleProduct o π fun s => [s] := by
  refine eq_of_value (ħ := 1) one_ne_zero fun n => ?_
  rw [map_smul, value_cycleProduct, value_cycleProduct, one_pow, one_pow, one_smul, one_smul, cycleValue_letters,
    cycleValue_letters, Finset.smul_sum, ← (ρ.arrowCongr (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  let g (s : Fin k) : Entries o (Fin n) := var _ (s, p s, p (π s))
  have h := ordered_move (oddLetters o id) ρ g fun i j => by
    have h₁ := homogeneous_commute (Point.homogeneous_var (entryOdd o (Fin n)) (i, p i, p (π i)))
      (Point.homogeneous_var (entryOdd o (Fin n)) (j, p j, p (π j)))
    refine h₁.trans (congrArg (· • _) ?_)
    change (-1 : ℂ) ^ ((o i).toNat * (o j).toNat) = _
    simp only [oddLetters, Finset.mem_filter, Finset.mem_univ, true_and, id]
    cases o i <;> cases o j <;> simp
  rw [orderedProduct_ofFn, orderedProduct_ofFn] at h
  refine Eq.trans (congrArg (fun l : Fin k' → Entries o (Fin n) => (List.ofFn l).prod) (funext fun t => ?_)) h
  simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.coe_refl, id, g]

/-- **Renumber the letters.** The product of the cyclic words along the cycles of a permutation changes by the sign of
Koszul if the letters are written in another order. -/
theorem cycleProduct_renumber {k k' : ℕ} (i : Fin k → I) (ρ : Fin k ≃ Fin k') (π : Perm (Fin k)) :
    cycleProduct odd (ρ.permCongr π) (fun t => [i (ρ.symm t)]) =
      letterSign (oddLetters odd i) ρ • cycleProduct odd π fun s => [i s] := by
  have h := congrArg (mapWords (odd := odd ∘ i) (odd' := odd) i fun _ => rfl) (renumber_different (odd ∘ i) ρ π)
  rw [map_smul, mapWords_cycleProduct, mapWords_cycleProduct] at h
  exact h

end HTProof.Strings
end
