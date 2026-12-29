module

public import HTProof.Universal.GraphCollisionOrder
public import HTProof.Universal.GraphCollisionPairing
public import HTProof.Universal.GraphSplitSymbol

/-!
# Restoring the original vertex labels in the mixed momentum substitution

Layer U, statement U8(d). The current in a split inner edge uses the
position derivative plus the signed exterior incidence derivatives.
Renumbering these variables back to the original graph gives the insertion
polynomial at an arbitrary vertex set.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory MvPolynomial

variable {n m s r a b H T k : ℕ}

namespace Split

variable {G : Graph (n + 1) m} (S : G.Split s r a b)

noncomputable def netSymbol (i : Fin s × Fin H) : MvPolynomial (Letters n b H) ℂ :=
  X (Sum.inl (S.vin i.1,i.2)) + ∑ j : Fin b,
    MvPolynomial.C (G.incidence (S.eout j) (S.vin i.1) : ℂ) * X (Sum.inr (j,i.2))

theorem edgePoly_netSymbol (B : Fin a → Fin s → ℂ) (q : Fin k → Fin a × Fin H) :
    aeval S.netSymbol (edgePoly B q) =
      ∏ i, S.letterSymbol B (S.ein (q i).1,(q i).2) := by
  simp only [edgePoly, map_prod, map_sum, map_mul, aeval_C, aeval_X, letterSymbol,
    edge_ein, Sum.elim_inl, netSymbol]
  rfl

def restore (π : Equiv.Perm (Fin (n + 1))) : Letters n b H → Letters (n + 1) b H :=
  Sum.map (Prod.map (fun v => π.symm v.castSucc) id) id

end Split

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))

noncomputable def innerWordOfCard {A : ℕ} (he : (G.edgeSet C).card = A)
    (q : Fin k → Fin (m + 1) × Fin H) :=
  (G.innerWord C q).map (Prod.map (Fin.cast he) id)

noncomputable def momentumOfCard {N : ℕ} (hc : C.card = N) (i : Fin N × Fin H) :=
  G.momentumOperator C (Fin.cast hc.symm i.1, i.2)

theorem insertionPoly_of_card {N A : ℕ} (hc : C.card = N) (he : (G.edgeSet C).card = A)
    (T : ℕ) (q : Fin k → Fin (m + 1) × Fin H) :
    G.insertionPoly C T q = (G.inducedOfCard C hc he).substituteI T (G.innerWordOfCard C he q)
      (G.momentumOfCard C hc) := by
  subst N A
  have h : G.innerWordOfCard C rfl q = G.innerWord C q := by
    unfold innerWordOfCard
    change List.map id _ = _
    rw [List.map_id]
  rw [h]
  rfl

variable (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)

theorem vertexOrder_vin (i : Fin s) :
    vertexOrder C hc (innerVertex C (Fin.cast hc.symm i.castSucc)) =
      ((G.collisionSplit C hc he).vin i).castSucc := by
  have hcast {N : ℕ} (h : C.card = N) (j : Fin N) :
      innerVertex C (Fin.cast h.symm j) = C.orderIsoOfFin h j := by subst N; rfl
  rw [hcast hc]
  let v := C.orderIsoOfFin hc i.castSucc
  change orderVertex C hc v = _
  rw [orderVertex, dite_eq_left v.prop]
  have hh : (C.orderIsoOfFin hc).symm ⟨v.val,v.prop⟩ = i.castSucc :=
    (C.orderIsoOfFin hc).symm_apply_apply _
  rw [hh, Fin.lastCases_castSucc]
  rfl

theorem rename_netSymbol (i : Fin s × Fin H) :
    rename (Split.restore (vertexOrder C hc)) ((G.collisionSplit C hc he).netSymbol i) =
      G.momentumOfCard C hc (i.1.castSucc,i.2) := by
  let S := G.collisionSplit C hc he
  let π := vertexOrder C hc
  let v := (innerVertex C (Fin.cast hc.symm i.1.castSucc)).val
  have hv : π v = (S.vin i.1).castSucc := G.vertexOrder_vin C hc he i.1
  have hv' : π.symm (S.vin i.1).castSucc = v := π.symm_apply_eq.mpr hv.symm
  change rename (Split.restore π) (S.netSymbol i) = _
  simp only [Split.netSymbol, map_add, map_sum, map_mul, rename_X, rename_C, Split.restore,
    Sum.map_inl, Sum.map_inr, Prod.map_apply, id, hv']
  unfold momentumOfCard momentumOperator
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : (G.permVertices π).incidence (S.eout j) (S.vin i.1) =
      (if G.src (G.outerEdge C j) = v then (1 : ℝ) else 0) -
      (if G.tgt (G.outerEdge C j) = v then 1 else 0) := by
    have hu (w : Fin (n + 1)) : (if π w = (S.vin i.1).castSucc then (1 : ℝ) else 0) =
        (if w = v then 1 else 0) := if_congr (π.eq_symm_apply.symm.trans
          (by rw [hv'])) rfl rfl
    exact congrArg₂ (· - ·) (hu (G.src (G.outerEdge C j))) (hu (G.tgt (G.outerEdge C j)))
  rw [hi]
  simp only [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    map_sub, apply_ite MvPolynomial.C, map_one, map_zero, sub_mul, ite_mul, one_mul, zero_mul]
  rfl

theorem insertionPoly_eq_net (T : ℕ) (q : Fin k → Fin (m + 1) × Fin H) :
    let S := G.collisionSplit C hc he
    G.insertionPoly C T q = rename (Split.restore (vertexOrder C hc))
      (aeval S.netSymbol (S.inner.momentumPoly T (G.innerWordOfCard C he q).get)) := by
  dsimp only
  rw [G.insertionPoly_of_card C hc he, ← G.collisionSplit_inner C hc he, substituteI]
  let F := (rename (R := ℂ) (Split.restore (b := (G.edgeSet C)ᶜ.card) (H := H)
    (vertexOrder C hc))).comp (aeval (G.collisionSplit C hc he).netSymbol)
  have hf : F = aeval (fun i : Fin s × Fin H => G.momentumOfCard C hc (i.1.castSucc,i.2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [F, AlgHom.comp_apply, aeval_X, G.rename_netSymbol C hc he]
  exact (DFunLike.congr_fun hf _).symm

/-- Pair a functional on the original insertion variables with an
inner momentum polynomial in split coordinates. -/
noncomputable def insertionPairing
    (φ : Module.Dual ℂ (MvPolynomial (G.InsertionVar C H) ℂ)) :
    Module.Dual ℂ (MvPolynomial (Fin s × Fin H) ℂ) :=
  (φ.comp (rename (Split.restore (vertexOrder C hc))).toLinearMap).comp
    (aeval (G.collisionSplit C hc he).netSymbol).toLinearMap

theorem integral_insertionPoly (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (q : Fin k → Fin (m + 1) × Fin H)
    (φ : Module.Dual ℂ (MvPolynomial (G.InsertionVar C H) ℂ)) :
    let S := G.collisionSplit C hc he
    let F := S.inner.pairedFace T (G.innerWordOfCard C he q).get (G.insertionPairing C hc he φ)
    (∀ e, IntegrableOn (F e) (timeCube a)) ∧
      (∑ e, ∫ p in timeCube a, F e p) = φ (G.insertionPoly C T q) := by
  have hi : (G.collisionSplit C hc he).inner.Laman H T := by
    rw [G.collisionSplit_inner C hc he]
    exact G.inducedOfCard_laman C hc he hl
  dsimp only
  rw [G.insertionPoly_eq_net C hc he]
  exact (G.collisionSplit C hc he).inner.integral_pairedFace (hi.connected hd (Nat.succ_pos _))
    hi _ (G.insertionPairing C hc he φ)

namespace Split

variable {F : Graph (n + 1) m} (S : F.Split s r (a + 1) b)

/-- The full sum of inner slot coefficients paired with a functional
on the variables of the split graph. No exterior integration is involved. -/
noncomputable def netFace (T : ℕ) (q : Fin k → Fin (a + 1) × Fin H)
    (ψ : Module.Dual ℂ (MvPolynomial (Letters n b H) ℂ))
    (e : Fin (a + 1)) (u : Fin a → ℝ) : ℂ :=
  let t := faceTimes e u
  let B := Classical.epsilon (S.inner.IsResponse t)
  (-1 : ℂ) ^ e.val * ∑ D : Finset (Slot (a + 1) H T),
    (-1 : ℂ) ^ k * (S.inner.slotConst (Grassmann.coeff (Finset.univ.erase e) ∘ₗ
      fibreMap s (a + 1) H T) D * slotWeight D t) *
      S.inner.sMoment H (realPart D) t *
      ψ (∏ i, S.letterSymbol B (S.ein (slotWord D q i).1, (slotWord D q i).2))

theorem netFace_eq (T : ℕ) (q : Fin k → Fin (a + 1) × Fin H)
    (ψ : Module.Dual ℂ (MvPolynomial (Letters n b H) ℂ)) :
    S.netFace T q ψ = S.inner.pairedFace T q (ψ.comp (aeval S.netSymbol).toLinearMap) := by
  funext e u
  simp only [netFace, pairedFace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, slotPoly,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_mul (aeval _), aeval_C, S.edgePoly_netSymbol, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem integral_netFace (hl : S.inner.Laman H T) (hd : 0 < H + T)
    (q : Fin k → Fin (a + 1) × Fin H) (ψ : Module.Dual ℂ (MvPolynomial (Letters n b H) ℂ)) :
    (∀ e, IntegrableOn (S.netFace T q ψ e) (timeCube a)) ∧
      (∑ e, ∫ p in timeCube a, S.netFace T q ψ e p) =
        ψ (aeval S.netSymbol (S.inner.momentumPoly T q)) := by
  rw [S.netFace_eq]
  exact S.inner.integral_pairedFace (hl.connected hd (Nat.succ_pos _)) hl _
    (ψ.comp (aeval S.netSymbol).toLinearMap)

end Split

end HTProof.Graph
