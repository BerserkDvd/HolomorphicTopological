module

public import HTProof.Universal.GraphCollisionProduct

/-!
# The signed product of the two Berezin coefficients

Layer U, statement U8(d). For each surviving degree and saturated
inner slot set, the marked functional of a quotient test monomial is the
product of the inner plane-wave functional and the quotient test
functional, with the insertion sign and the inner mark.
-/

@[expose] public section

namespace HTProof.Graph

open Complex GraphDir Grassmann

variable {n m s r a b H T : ℕ}

namespace Split

variable {G : Graph (n + 1) (m + 1)} (S : G.Split s r (a + 1) b)

theorem commute_test_inner (J : Finset (PosDir (r + 1) H T)) (D : Finset (Slot (a + 1) H T)) :
    Grassmann.ext S.quotDir (posEmbed (monomial J)) * Grassmann.ext S.relDir (S.inner.slotForm D) =
      (-1 : ℂ) ^ ((H + T) * (a + 1) * J.card) • (Grassmann.ext S.relDir (S.inner.slotForm D) *
        Grassmann.ext S.quotDir (posEmbed (monomial J))) := by
  let v := fun j : PosDir (r + 1) H T => S.quotDir (Sum.inlₗ j : GraphDir (r + 1) b H T)
  let l := ((List.finRange J.card).map (J.orderEmbOfFin rfl)).map v
  have hx : Grassmann.ext S.quotDir (posEmbed (monomial J)) = (l.map θ).prod := by
    rw [monomial_eq_prod_θ J rfl, List.ofFn_eq_map, map_list_prod, map_list_prod]
    simp only [l, List.map_map, Function.comp_def, posEmbed_θ, ext_θ S.quotDir_injective]
    rfl
  let w := fun i : Slot (a + 1) H T => Grassmann.extLin S.relDir
    (if i ∈ D then timeVec i.1 else S.inner.posE i.1 i.2 : GraphDir s (a + 1) H T → ℂ)
  have hw : (slotList (a + 1) H T).length = (H + T) * (a + 1) := by
    rw [← List.toFinset_card_of_nodup slotList_nodup, slotList_toFinset]
    simp [mul_comm]
  have hl : l.length = J.card := by simp [l]
  have h := prod_mul_prod_comm (l.map fun i => Pi.single i (1 : ℂ)) ((slotList (a + 1) H T).map w)
  rw [hx, slotForm, ext_prod_map_ι]
  simp only [List.map_map, List.length_map, hl, hw, Nat.mul_comm J.card, Function.comp_def] at h
  exact h

/-- Factorization with the four signs kept visible until the order of
the original vertices has been restored. -/
theorem slot_test_product {E : Finset (Fin (m + 1))}
    (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i) (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (h : S.InBlockOrder) (hl : S.inner.Laman H T) (e : Fin (a + 1))
    (J : Finset (PosDir (r + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hsat : (H + T) * s ≤ (S.inR D)ᶜ.card) :
    S.markedFunctional e (Grassmann.ext S.quotDir (posEmbed (monomial J)) * G.lift.slotForm D) =
      (-1 : ℂ) ^ ((H + T) * (a + 1) * J.card + a * ((H + T) * (r + 1))) *
        ((-1) ^ S.slotInv H T * (-1) ^ S.timeInv e) *
        (S.inner.slotConst (coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) (S.inR D) *
          S.outer.lift.slotConst (testFunctional Finset.univ J) (S.outR D)) := by
  rw [S.marked_slotForm_split e hi ho hl D hsat, S.commute_test_inner J (S.inR D),
    smul_mul_assoc, mul_assoc (Grassmann.ext S.relDir _), ← map_mul (Grassmann.ext S.quotDir), map_smul, smul_eq_mul,
    S.marked_product hE hi ho h e, pow_add]
  simp only [Graph.slotConst, Graph.slotForm, testFunctional, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  ring

end Split

/-- The signed Berezin factorization on the canonical split of any
proper Laman set. The two factors are the ones used by `slotPoly` and
the quotient `wD`, respectively. -/
theorem signed_collision_product (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
    (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
    (hl : (G.induced C).Laman H T) (e : Fin (a + 1))
    (J : Finset (PosDir (Cᶜ.card + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hp : J.card + (H + T - 1) * (G.edgeSet C)ᶜ.card = (H + T) * (Cᶜ.card + 1))
    (hsat : (H + T) * s ≤ ((G.collisionSplit C hc he).inR D)ᶜ.card) :
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc he
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * (-1 : ℂ) ^ (S.ein e).val *
      S.markedFunctional e (Grassmann.ext S.quotDir (posEmbed (monomial J)) *
        (G.permVertices π).lift.slotForm D) =
      G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val *
        (S.inner.slotConst (coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) (S.inR D) *
          (G.contract C).lift.slotConst (testFunctional Finset.univ J) (S.outR D)) := by
  have hi : (G.collisionSplit C hc he).inner.Laman H T := by
    rw [G.collisionSplit_inner C hc he]
    exact G.inducedOfCard_laman C hc he hl
  have ht := hl.1
  rw [G.tau_induced_univ] at ht
  have hs := G.collision_order_sign C hc he ht e J.card hp
  dsimp only at hs ⊢
  rw [Split.slot_test_product _ (G.collisionSplit_mem C hc he) (G.collisionSplit_ein C hc he)
    (G.collisionSplit_eout C hc he) (G.collisionSplit_order C hc he) hi e J D hsat,
    G.collisionSplit_outer C hc he, ← hs]
  ring

end HTProof.Graph
