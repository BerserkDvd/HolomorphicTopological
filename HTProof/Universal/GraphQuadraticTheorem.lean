module

public import HTProof.Universal.GraphPlaneInsertion

/-!
# Quadratic identities for the universal weights

Layer U, statement U7. At each coefficient of the formal shift
variables, distribute the derivative word over the two graphs.
The inner weight is its momentum polynomial with λ + ∂ substituted
at the relative vertices. Apply this polynomial and the exterior
word to the quotient weight. The sign is given by the orders alone.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory BoxTrace

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))

/-- Sign for the convention in which the lower time generator precedes
the upper one. The last summand accounts for moving the inner time
differentials past the quotient positions and the upper mark. -/
noncomputable def quadraticSign (d : ℕ) : ℂ :=
  (-1 : ℂ) ^ (d * vertexCrossings C + ((d + 1) * crossings (G.edgeSet C) (G.edgeSet C)ᶜ +
    ((G.edgeSet C).card - 1) * (d * Cᶜ.card + 1)))

theorem quadraticSign_sq (d : ℕ) :
    G.quadraticSign C d * G.quadraticSign C d = 1 := by
  unfold quadraticSign
  rw [← mul_pow]
  simp

/-- Coefficient of the action of the induced weight on the quotient
weight. The contracted vertex is the root, so its momentum is determined
by conservation. The exterior polynomial acts through IP. -/
noncomputable def quadraticAction (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) : ℂ :=
  if he : (G.edgeSet C).Nonempty then
    let hc := G.collision_card he
    let ha := G.collision_edge_card he
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc ha
    (G.contract C).projectiveWeight T (permLam π lam ∘ S.vout)
      (S.pairPolynomial T (permLam π lam) (G.innerWordOfCard C ha q) (G.outerWord C q))
  else 0

theorem lamanPair_eq_action (hg : G.Connected) (hd : 0 < H + T)
    (hC : C ∈ G.properLamanSets H T) (hq : (G.contract C).Laman H T)
    (lam : Fin n → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    (∑ i ∈ (G.edgeSet C)ᶜ, ∑ e ∈ G.edgeSet C,
      ∫ u in cube _ 1, G.lamanPair C T lam 0 q i e u) =
        G.quadraticSign C (H + T) * G.quadraticAction C T lam q := by
  obtain ⟨_,he,hl⟩ := G.mem_properLamanSets.mp hC
  let hc := G.collision_card he
  let ha := G.collision_edge_card he
  let π := vertexOrder C hc
  let S := G.collisionSplit C hc ha
  have hin : S.inner.Laman H T := by
    rw [show S.inner = _ from G.collisionSplit_inner C hc ha]
    exact G.inducedOfCard_laman C hc ha hl
  have hout : S.outer.Connected := by
    rw [show S.outer = _ from G.collisionSplit_outer C hc ha]
    exact G.connected_contract C hg (Finset.card_pos.mp (by have := G.card_ge_two he; omega))
  let c := (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T)
  have hsign : c * (-1 : ℂ) ^ Split.pairExponent H T ((G.edgeSet C).card - 1)
      Cᶜ.card (G.edgeSet C) = G.quadraticSign C (H + T) := by
    unfold c π quadraticSign Split.pairExponent
    rw [vertexOrder_sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_mul, Nat.mul_comm (vertexCrossings C),
      ← pow_add]
  have hint := fun i (hi : i ∈ (G.edgeSet C)ᶜ) e (he' : e ∈ G.edgeSet C) =>
    G.integrableOn_lamanPair hg hd hC hq lam 0 q (Finset.mem_compl.mp hi) he'
  have hp (i e) : G.lamanPair C T lam 0 q i e = fun u =>
      c * S.planePair T (permLam π lam) 0 (G.innerWordOfCard C ha q) (G.outerWord C q) i e u := by
    funext u
    rw [lamanPair, dite_eq_left he]
  simp only [hp] at hint
  simp only [hp, quadraticAction, dite_eq_left he]
  have h := S.planePair_sum (G.collisionSplit_mem C hc ha) (permLam π lam)
    (G.innerWordOfCard C ha q) (G.outerWord C q)
    (G.collisionSplit_ein C hc ha) (G.collisionSplit_eout C hc ha) (G.collisionSplit_order C hc ha)
    (hin.connected hd (Nat.succ_pos _)) hin hout c hint
  rw [hsign, show S.outer = G.contract C from G.collisionSplit_outer C hc ha] at h
  exact h

/-- **U7**, for every coefficient of the formal shifts. The summation
condition is the Laman condition on both graphs by
`mem_maximalLamanSets_iff`. -/
theorem u7_split (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (ht : G.tau H T Finset.univ = 1) (lam : Fin n → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∑ C ∈ G.maximalLamanSets H T,
      G.quadraticSign C (H + T) * G.quadraticAction C T lam q = 0 := by
  rw [← G.quadratic_integral hg hs hd ht lam 0 q]
  refine Finset.sum_congr rfl fun C h => ?_
  obtain ⟨hp,hq⟩ := (G.mem_maximalLamanSets_iff ht).mp h
  exact (G.lamanPair_eq_action C hg hd hp hq lam q).symm

end HTProof.Graph
