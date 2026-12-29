module

public import HTProof.Universal.GraphCollisionAction
public import HTProof.Universal.GraphCollisionDegrees
public import HTProof.Universal.GraphCollisionJets

/-!
# The signed coefficient on the partial diagonal

Layer U, statement U8(d). Sum the marked Berezin coefficients against
a general test and differentiate the equality while all vertices still
have independent positions. Restriction then gives the jets of the
quotient test, with the insertion sign.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Grassmann

variable {n m s r a b H T k : ℕ}

noncomputable def topSlot (F : Graph (r + 1) b) (E : Finset (Slot b H T))
    (J : Finset (PosDir (r + 1) H T)) :=
  F.lift.slotConst (testFunctional Finset.univ J) E

noncomputable def planeSlot (F : Graph (s + 1) (a + 1)) (e : Fin (a + 1))
    (A : Finset (Slot (a + 1) H T)) :=
  F.slotConst (coeff (Finset.univ.erase e) ∘ₗ fibreMap s (a + 1) H T) A

def restorePositions (π : Equiv.Perm (Fin (n + 1))) (l : List (Fin n × Fin H)) :=
  l.map fun i => (π.symm i.1.castSucc, i.2)

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

noncomputable def markedSlot (e : Fin (a + 1)) (D : Finset (Slot (m + 1) H T))
    (I : Finset (PosDir (n + 1) H T)) :=
  let π := vertexOrder C hc
  let S := G.collisionSplit C hc he
  (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * (-1 : ℂ) ^ (S.ein e).val *
    (G.permVertices π).lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D

noncomputable def factoredSlot (e : Fin (a + 1)) (D : Finset (Slot (m + 1) H T))
    (J : Finset (PosDir (Cᶜ.card + 1) H T)) :=
  let S := G.collisionSplit C hc he
  G.insertionSign C (H + T) * (-1 : ℂ) ^ e.val *
    (S.inner.planeSlot e (S.inR D) * (G.contract C).topSlot (S.outR D) J)

theorem markedSlot_apply (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hr : rootTest C (C.max' hC) f = f)
    (e : Fin (a + 1)) (D : Finset (Slot (m + 1) H T)) (x) :
    let π := vertexOrder C hc
    (∑ I, Form.coeff I (permForm π f) x * G.markedSlot C hc he e D I) =
      ∑ J, coeff J (partialPull (collapse C) (f (x ∘ π))) * G.factoredSlot C hc he e D J := by
  intro π
  let S := G.collisionSplit C hc he
  let M : Grassmann (PosDir (n + 1) H T) →ₗ[ℂ] ℂ :=
    ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * (-1 : ℂ) ^ (S.ein e).val) •
      (S.markedFunctional e ∘ₗ LinearMap.mulRight ℂ ((G.permVertices π).lift.slotForm D)
        ∘ₗ posEmbed.toLinearMap)
  have hm (J : Finset (PosDir (Cᶜ.card + 1) H T)) :
      M (partialPull S.quotVertex (monomial J)) = G.factoredSlot C hc he e D J := by
    have h := G.signed_collision_product_all C hc he hl e J D hd
    dsimp only at h
    rw [Split.quotDir_posEmbed] at h
    exact h
  calc
    _ = M (permForm π f x) := by
      conv_rhs => rw [Form.eq_sum_coeff (permForm π f) x, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    _ = _ := by
      rw [G.permForm_root C hc he hC hr]
      let g := fun y => partialPull (collapse C) (f y)
      change M (partialPull S.quotVertex (g (x ∘ π))) = _
      conv_lhs => rw [Form.eq_sum_coeff g (x ∘ π)]
      simp only [map_sum, map_smul, smul_eq_mul, hm]
      rfl

theorem markedSlot_jet (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hf : IsTestData f) (hr : rootTest C (C.max' hC) f = f)
    (e : Fin (a + 1)) (D : Finset (Slot (m + 1) H T)) (l : List (Fin n × Fin H))
    (y : Fin (Cᶜ.card + 1) → Space H T) :
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc he
    (∑ I, S.restrictTest (wirtWord l (Form.coeff I (permForm π f))) y *
      G.markedSlot C hc he e D I) =
      ∑ J, Form.coeff J (partialJet (collapse C) (restorePositions π l) f) y *
        G.factoredSlot C hc he e D J := by
  intro π S
  let u := fun I => Form.coeff I (permForm π f)
  let v := fun J y => coeff J (partialPull (collapse C) (f y))
  let c := G.markedSlot C hc he e D
  let d := G.factoredSlot C hc he e D
  have hu (I) : BoundedDerivs (u I) := ⟨(hf.permForm π).1 I, (hf.permForm π).2.1 I⟩
  have hv (J) : BoundedDerivs (v J) := bounded_pull_coeff hf _ _
  have hbd : BoundedDerivs (fun x => ∑ J, v J x * d J) := by
    refine BoundedDerivs.sum Finset.univ (fun J x => v J x * d J) fun J _ => ?_
    simp_rw [mul_comm _ (d J)]
    exact (hv _).const_mul _
  have hfun : (fun x => ∑ I, u I x * c I) = fun x => ∑ J, v J (x ∘ π) * d J :=
    funext (G.markedSlot_apply C hc he hl hd hC hr e D)
  have hp := congrFun (congrArg (wirtWord l) hfun) (y ∘ outIdx S.vert)
  have hρ : (y ∘ outIdx S.vert) ∘ π = y ∘ collapse C := by
    funext i
    exact congrArg y (collapse_vertexOrder C hc i)
  rw [wirtWord_reorder π hbd l] at hp
  dsimp only at hp
  rw [hρ, ← positionWord_castSucc, positionWord_sum_mul _ u c hu,
    positionWord_sum_mul _ v d hv] at hp
  simp only [positionWord_castSucc] at hp
  simp only [Form.coeff, coeff_partialJet hf]
  exact hp

end HTProof.Graph
