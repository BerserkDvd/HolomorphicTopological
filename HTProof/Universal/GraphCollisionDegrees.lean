module

public import HTProof.Universal.GraphCollisionBerezinSign

/-!
# The vanishing degrees in the signed product

Layer U, statement U8(d). The inner time count is forced on both sides,
and the quotient coefficient vanishes in every other test degree. The
signed product therefore holds for every slot set and test monomial.
-/

@[expose] public section

namespace HTProof.Graph

open Complex GraphDir Grassmann

variable {n m s r a b H T : ℕ}

theorem test_slot_degree (F : Graph (n + 1) m) (K : Finset (Fin m))
    (J : Finset (PosDir n H T)) (D : Finset (Slot m H T))
    (h : F.slotConst (testFunctional K J) D ≠ 0) :
    J.card + m * (H + T) = (H + T) * n + K.card := by
  let κ := fun _ : GraphDir n m H T => (2 : ℂ)
  have hκ : scale κ = dilate 2 := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, scale_ι, dilate_ι]
    rw [← map_smul]
    rfl
  have hpos : dilate 2 (posEmbed (m := m) (monomial J)) =
      (2 : ℂ) ^ J.card • posEmbed (monomial J) := by
    have he : (dilate (J := GraphDir n m H T) 2).comp posEmbed = posEmbed.comp (dilate 2) := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, posEmbed,
        ExteriorAlgebra.map_apply_ι, dilate_ι, map_smul]
    rw [← AlgHom.comp_apply, he, AlgHom.comp_apply, dilate_monomial, map_smul]
  have hslot : dilate 2 (F.slotForm D) = (2 : ℂ) ^ (m * (H + T)) • F.slotForm D := by
    let u := fun i : Slot m H T =>
      if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else F.posE i.1 i.2
    have hlen : (slotList m H T).length = m * (H + T) := by
      rw [← List.toFinset_card_of_nodup slotList_nodup, slotList_toFinset]
      simp
    have he := dilate_prod 2 ((slotList m H T).map u)
    rw [List.map_map, List.length_map, hlen] at he
    exact he
  have he := coeff_fibreMap_scale K κ (posEmbed (monomial J) * F.slotForm D)
  rw [hκ, map_mul (dilate _), hpos, hslot, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add] at he
  simp only [κ, Finset.prod_const, Collision.card_fibreSet] at he
  have hp : (2 : ℂ) ^ (J.card + m * (H + T)) = 2 ^ ((H + T) * n + K.card) :=
    mul_right_cancel₀ h he
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hp)

theorem top_test_degree (F : Graph (n + 1) m) (hd : 0 < H + T)
    (J : Finset (PosDir n H T)) (D : Finset (Slot m H T))
    (h : F.slotConst (testFunctional Finset.univ J) D ≠ 0) :
    J.card + (H + T - 1) * m = (H + T) * n := by
  have he := F.test_slot_degree _ _ _ h
  rw [Finset.card_univ, Fintype.card_fin, mul_comm m] at he
  rw [Nat.sub_mul, one_mul]
  have hm : m ≤ (H + T) * m := Nat.le_mul_of_pos_left _ hd
  omega

theorem plane_slot_card (F : Graph (n + 1) (m + 1)) (e : Fin (m + 1))
    (D : Finset (Slot (m + 1) H T))
    (h : F.slotConst (coeff (Finset.univ.erase e) ∘ₗ fibreMap n (m + 1) H T) D ≠ 0) :
    D.card = m := by
  have hcard (j : Fin (m + 1)) : (D.filter fun i => i.1 = j).card =
      if j ∈ Finset.univ.erase e then 1 else 0 := by
    by_contra hn
    exact h (F.slotConst_eq_zero_of_card _ D j hn)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, smul_eq_mul, mul_one]

namespace Split

variable {G : Graph (n + 1) (m + 1)} (S : G.Split s r (a + 1) b)

theorem quotDir_posEmbed (x : Grassmann (PosDir (r + 1) H T)) :
    Grassmann.ext S.quotDir (posEmbed x) =
      posEmbed (m := m + 1) (partialPull S.quotVertex x) := by
  have he : (Grassmann.ext (S.quotDir (H := H) (T := T))).comp posEmbed =
      posEmbed.comp (partialPull S.quotVertex) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change Grassmann.ext S.quotDir (posEmbed (θ j)) =
      posEmbed (m := m + 1) (partialPull S.quotVertex (θ j))
    rw [posEmbed_θ, partialPull_θ, posEmbed_θ, ext_θ S.quotDir_injective]
    rfl
  exact DFunLike.congr_fun he x

theorem marked_card (e : Fin (a + 1)) (x : Grassmann (PosDir (r + 1) H T))
    (D : Finset (Slot (m + 1) H T))
    (h : S.markedFunctional e (Grassmann.ext S.quotDir (posEmbed x) * G.lift.slotForm D) ≠ 0) :
    (S.inR D).card = a := by
  by_contra hn
  apply h
  rw [S.quotDir_posEmbed, ← monomial.sum_repr (partialPull S.quotVertex x),
    map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra hI
    exact hn (S.inR_card e I D hI))

theorem saturated_of_card (hl : S.inner.Laman H T) (D : Finset (Slot (m + 1) H T))
    (h : (S.inR D).card = a) : (H + T) * s ≤ (S.inR D)ᶜ.card := by
  rw [Finset.card_compl, h]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    S.inner.laman_slot_count hl, Nat.add_sub_cancel, le_refl]

end Split

/-- **Signed Berezin factorization for every slot set and every quotient
test monomial.** No degree or saturation hypotheses are required. -/
theorem signed_collision_product_all (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
    (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
    (hl : (G.induced C).Laman H T) (e : Fin (a + 1))
    (J : Finset (PosDir (Cᶜ.card + 1) H T)) (D : Finset (Slot (m + 1) H T))
    (hd : 0 < H + T) :
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc he
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * (-1 : ℂ) ^ (S.ein e).val *
      S.markedFunctional e (Grassmann.ext S.quotDir (posEmbed (monomial J)) *
        (G.permVertices π).lift.slotForm D) =
      G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val *
        (S.inner.slotConst (coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) (S.inR D) *
          (G.contract C).lift.slotConst (testFunctional Finset.univ J) (S.outR D)) := by
  let S := G.collisionSplit C hc he
  have hi : S.inner.Laman H T := by
    rw [show S.inner = _ from G.collisionSplit_inner C hc he]
    exact G.inducedOfCard_laman C hc he hl
  by_cases hcard : (S.inR D).card = a
  · have hsat := S.saturated_of_card hi D hcard
    by_cases hp : J.card + (H + T - 1) * (G.edgeSet C)ᶜ.card = (H + T) * (Cᶜ.card + 1)
    · exact G.signed_collision_product C hc he hl e J D hp hsat
    have hz : (G.contract C).lift.slotConst (testFunctional Finset.univ J) (S.outR D) = 0 := by
      by_contra hn
      exact hp ((G.contract C).lift.top_test_degree hd _ _ hn)
    dsimp only
    rw [Split.slot_test_product _ (G.collisionSplit_mem C hc he) (G.collisionSplit_ein C hc he)
      (G.collisionSplit_eout C hc he) (G.collisionSplit_order C hc he) hi e J D hsat,
      G.collisionSplit_outer C hc he, hz]
    simp
  · have hleft : S.markedFunctional e (Grassmann.ext S.quotDir (posEmbed (monomial J)) *
        (G.permVertices (vertexOrder C hc)).lift.slotForm D) = 0 := by
      by_contra hn
      exact hcard (S.marked_card e (monomial J) D hn)
    have hright : S.inner.slotConst (coeff (Finset.univ.erase e) ∘ₗ
        fibreMap s (a + 1) H T) (S.inR D) = 0 := by
      by_contra hn
      exact hcard (S.inner.plane_slot_card e (S.inR D) hn)
    dsimp only
    rw [hleft, hright]
    simp

end HTProof.Graph
