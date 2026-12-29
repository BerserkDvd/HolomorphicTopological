module

public import HTProof.Fields.WickSum
public import HTProof.Fields.TwoRoots
public import HTProof.Fields.MarkedParity

/-!
# The quadratic sum over all orders of the inputs

Layer F, for statement D1 of `SPEC.md`, section 5. Let `g` be a sum of different inputs. If eta is
applied to `g + θ η(g)`, the coefficient of the product of the inputs is a sum over their orders.
For a set `B` of vertices the inputs of the first bracket are taken in all orders, and so are those
of the second bracket, one of which is the output of the first one (`orderedBlock`). The sum over
`B` with the two Taylor factors `1/k!` is `polarizedSquare`.

* `orderedBlock_class`: modulo total derivatives a term does not depend on the two orders.
* `polarizedSquare_class`: so the sum is that of `WickSum.lean`, in which each term occurs once.
* `polarizedSquare_zero`: it is zero modulo total derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n l H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
  (w : Fin l → Fin (n+1)) (s : Finset (Fin l)) (η : Edge l → ℂ)
  (L : Letters d l) (P : Jets (Fin l) H)

/-- The terms for a set `B` of vertices of the first contraction, with the inputs of the first
contraction in the order `π` and those of the second one in the order `σ`. -/
noncomputable def orderedBlock (T : ℕ) (hbar : A) (B : Finset (Fin (n+1)))
    (π : Equiv.Perm (Fin B.card)) (σ : Equiv.Perm (Fin (Bᶜ.card+1))) : A :=
  ∑ a : Inside w B, ∑ b : Outside B a.val,
    if acceptsPair B H T (fun _ F => F.Laman H T) a b then
      let p := glue B ⟨a,b⟩
      let z := orderSigns p B s π σ
      hbar ^ loops B.card a.val.val.card *
        (hbar ^ loops (Bᶜ.card + 1) b.val.val.card *
          ((nestedFactor s η B a b (H+T) * z) • (freeLetters p L).realize
            (orderedDirect B (freeOwner p) π σ (graph p) T (arrange p P))))
    else 0

/-- **The quadratic sum over all orders of the inputs** of the two contractions, with the factors
`1/k!` for the numbers `k` of the inputs. -/
noncomputable def polarizedSquare (T : ℕ) (hbar : A) : A :=
  ∑ B : Finset (Fin (n+1)),
    (Nat.factorial B.card : ℂ)⁻¹ •
      ((Nat.factorial (Bᶜ.card+1) : ℂ)⁻¹ •
        ∑ π, ∑ σ, orderedBlock w s η L P T hbar B π σ)

private theorem ordered_value {z t : ℂ} {X Y : A} (hz : z*z = 1)
    (h : X - z • Y ∈ outputDerivatives d) :
    (t*z) • X - t • Y ∈ outputDerivatives d := by
  have he := (outputDerivatives d).smul_mem (t*z) h
  rwa [smul_sub, smul_smul, mul_assoc, hz, mul_one] at he

private theorem factor_orders (hd : 0 < H+T) (hw : Parity s w (H+T))
    (hp : PairParity s η (H+T)) (B : Finset (Fin (n+1))) (a : Inside w B)
    (b : Outside B a.val) (h : acceptsPair B H T (fun _ F => F.Laman H T) a b)
    (π : Equiv.Perm (Fin B.card)) (σ : Equiv.Perm (Fin (Bᶜ.card+1))) :
    nestedFactor s η B a b (H+T) * orderSigns (glue B ⟨a,b⟩) B s π σ =
      nestedFactor s η B a b (H+T) * (permSign σ (H+T) * permSign π (H+T)) := by
  let p := glue B ⟨a,b⟩
  by_cases hη : ∏ e ∈ p.val, η e = 0
  · rw [nestedFactor_eq s η B a b hw hp, wickFactor]
    simp only [p] at hη
    simp [hη]
  have ha := (accepts_cut B hd (fun _ F => F.Laman H T) p).mpr (by
    unfold p
    rw [cut_glue]
    exact h)
  obtain ⟨e,he⟩ := ha.2.1
  have hb : B.Nonempty := ⟨_,(((graph p).mem_edgeSet B e).mp he).1⟩
  rw [orderSigns_eq p B hd hw (rank_parity s η p hp hη) ha.2.2.1 hb]

/-- Modulo total derivatives the terms for `B` do not depend on the orders of the inputs. -/
theorem orderedBlock_class (hd : 0 < H+T) (hw : Parity s w (H+T))
    (hp : PairParity s η (H+T)) (hbar : A) (hh : ∀ a, d.D a hbar = 0)
    (B : Finset (Fin (n+1))) (π : Equiv.Perm (Fin B.card)) (σ : Equiv.Perm (Fin (Bᶜ.card+1))) :
    (outputDerivatives d).mkQ (orderedBlock w s η L P T hbar B π σ) =
      (outputDerivatives d).mkQ (∑ a : Inside w B, ∑ b : Outside B a.val,
        if acceptsPair B H T (fun _ F => F.Laman H T) a b then
          let p := glue B ⟨a,b⟩
          hbar ^ loops B.card a.val.val.card *
            (hbar ^ loops (Bᶜ.card + 1) b.val.val.card *
              (nestedFactor s η B a b (H+T) • (freeLetters p L).realize
                (direct B (freeOwner p) (graph p) T (arrange p P))))
        else 0) := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq _).mpr
  rw [orderedBlock, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun b _ => ?_
  split
  · rename_i hB
    let p := glue B ⟨a,b⟩
    have h := (freeLetters p L).realize_mem
      (orderedDirect_eq B (freeOwner p) π σ (graph p) T (arrange p P))
    rw [map_sub, map_smul] at h
    dsimp only
    rw [← mul_sub, ← mul_sub, factor_orders w s η hd hw hp B a b hB]
    refine mul_constant_mem (derivative_const_pow hbar hh _)
      (mul_constant_mem (derivative_const_pow hbar hh _) (ordered_value ?_ h))
    rw [mul_mul_mul_comm, permSign_sq, permSign_sq, one_mul]
  · simp

/-- The average of a function over two permutation groups is its value, if it is constant. -/
theorem average_orders {M : Type} [AddCommGroup M] [Module ℂ M] {k j : ℕ}
    (f : Equiv.Perm (Fin k) → Equiv.Perm (Fin j) → M) (x : M)
    (h : ∀ π σ, f π σ = x) :
    (Nat.factorial k : ℂ)⁻¹ • ((Nat.factorial j : ℂ)⁻¹ • ∑ π, ∑ σ, f π σ) = x := by
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_comm (Nat.factorial k : ℂ) (Nat.factorial j : ℂ)]
  have hk : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hj : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [inv_smul_smul₀ hj, inv_smul_smul₀ hk]

/-- Modulo total derivatives the sum over all orders is the sum `wickSum`, in which each pair of
contractions occurs once. -/
theorem polarizedSquare_class (hd : 0 < H+T) (hw : Parity s w (H+T))
    (hp : PairParity s η (H+T)) (hbar : A) (hh : ∀ a, d.D a hbar = 0) :
    (outputDerivatives d).mkQ (polarizedSquare w s η L P T hbar) =
      (outputDerivatives d).mkQ (wickSum w s η L P T hbar) := by
  rw [polarizedSquare, wickSum, map_sum, map_sum]
  unfold wickBlock
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [map_smul, map_sum]
  apply average_orders
  intro π σ
  simpa only [map_sum] using orderedBlock_class w s η L P hd hw hp hbar hh B π σ

/-- **The quadratic sum over all orders of the inputs is zero modulo total derivatives.** -/
theorem polarizedSquare_zero (hd : 0 < H + T) (hw : Parity s w (H+T))
    (hp : PairParity s η (H+T)) (hbar : A) (hh : ∀ a, d.D a hbar = 0) :
    (outputDerivatives d).mkQ (polarizedSquare w s η L P T hbar) = 0 := by
  rw [polarizedSquare_class w s η L P hd hw hp hbar hh]
  exact wickSum_zero w s η L P hd hw hp hbar hh

end HTProof.Pairing
