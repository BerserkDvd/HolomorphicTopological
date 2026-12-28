module

public import HTProof.Universal.GraphCollisionEvaluation

/-!
# Statement U8(d): the lower faces give insertions of Laman subgraphs

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.u8d`: for a connected graph with an edge, test data `a` and fixed `L > 0`, the sum of the
integrals over the lower faces `t_e = ε` of the box has a limit as `ε → 0`, for each coefficient
in the shifts. The limit is the signed sum, over the sets `S` of vertices with `Γ[S]` Laman, of
the insertions of `I_{Γ[S]}` in the amplitude of `Γ(S)`. `Graph.ward_insertion` combines this
with U8(c).

In Wang–Williams, arXiv:2407.08667v3, this corresponds to Propositions 3.21 and 3.22. For `T = 0`
it corresponds to Theorem 6 and Proposition 11 of Wang, arXiv:2401.08113.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology

variable {n m s a H T k : ℕ}

section Face

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))
  (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem collisionCoeff_group
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1))
    (u : Fin (a + 1) → ℝ) (t : Fin (G.edgeSet C)ᶜ.card → ℝ) (B : Fin (a + 1) → Fin s → ℂ) :
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc he
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) *
      ((-1 : ℂ) ^ (S.ein e).val * S.collisionCoeff (permForm π f) q e u t B) =
      ∑ A : Finset (Slot (a + 1) H T),
        (-1 : ℂ) ^ k * slotWeight A u * S.inner.sMoment H (realPart A) u *
          G.exteriorJet C hc he f (G.outerWord C q) e A t
            (S.innerSymbols B A (G.innerWordOfCard C he q).get) := by
  intro π S
  rw [Split.collisionCoeff, Finset.sum_comm, ← Equiv.sum_comp (S.slotPair H T).symm,
    Fintype.sum_prod_type]
  simp only [exteriorJet_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun E _ =>
    Finset.sum_congr rfl fun I _ => ?_
  let D := (S.slotPair H T).symm (A,E)
  have h₁ : S.inR D = A := S.inR_pair A E
  have h₂ : S.outR D = E := S.outR_pair A E
  rw [G.split_collision_symbols C hc he B D q, S.slotWeight_merge D u t,
    S.inR_realPart, h₁, h₂]
  dsimp only [markedSlot, π, S]
  ring

theorem faceIdentity (hg : G.Connected) (hl : (G.induced C).Laman H T) (hd : 0 < H + T)
    (hC : C.Nonempty) (hf : IsTestData f) (hr : rootTest C (C.max' hC) f = f)
    (q : Fin k → Fin (m + 1) × Fin H) : G.FaceIdentity C hc he f q := by
  intro τ hτ e p _
  let S := G.collisionSplit C hc he
  let u := faceTimes e p
  let B := Classical.epsilon (S.inner.IsResponse u)
  let t := fun i => τ (G.outerEdge C i)
  have ht : S.exteriorTimes (G.collisionSplit_mem C hc he) τ = t := rfl
  have hk : (-1 : ℂ) ^ k =
      (-1 : ℂ) ^ (G.innerWordOfCard C he q).length * (-1 : ℂ) ^ (G.outerWord C q).length := by
    rw [← pow_add, innerWordOfCard, List.length_map, G.splitWord_length]
  rw [ht, Split.limitFace, G.collisionCoeff_group C hc he, insertionFace, Split.netFace]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  let P := S.innerSymbols B A (G.innerWordOfCard C he q).get
  have h := G.exteriorJet_eval C hc he hg hl hd hC hf hr q e A τ hτ P
  rw [hk]
  calc
    _ = (-1 : ℂ) ^ (G.innerWordOfCard C he q).length * slotWeight A u *
        S.inner.sMoment H (realPart A) u *
        ((-1 : ℂ) ^ (G.outerWord C q).length * G.exteriorJet C hc he f (G.outerWord C q) e A t P) :=
      by ac_rfl
    _ = _ := by
      rw [h]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, planeSlot, P, Split.innerSymbols,
        u, B, S]
      ring

end Face

/-- **U8(d).** At fixed positive scale, the lower boundary is the signed sum of
the local Laman operations inserted in the quotient amplitudes. The whole
graph contributes the diagonal term when it is Laman. -/
theorem u8d (G : Graph (n + 1) (m + 1))
    {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
    (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD f q ε L e ε) (𝓝[>] 0)
      (𝓝 (G.wholeTerm f q + ∑ C ∈ G.properLamanSets H T,
        (G.contract C).insertionAmplitude (G.insertion C hf q (G.insertionSign C (H + T))) L)) := by
  refine G.u8d_of_faceIdentity hg hd hf q ?_ hL
  intro C hc _ hC b hb hr _
  exact G.faceIdentity C _ _ hg (G.mem_properLamanSets.mp hc).2.2 hd hC hb hr q

/-- U8(c,d) together, with the lower cutoff removed. This gives the
positive-scale identity before summation over pairings. -/
theorem ward_insertion (G : Graph (n + 1) (m + 1))
    {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
    (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    (∑ e, G.upperFace f q L e) -
        (-1 : ℂ) ^ ((H + T) * (n + 1)) * G.WL (Form.d (posFrame (n + 1) H T) f) q L =
      G.wholeTerm f q + ∑ C ∈ G.properLamanSets H T,
        (G.contract C).insertionAmplitude (G.insertion C hf q (G.insertionSign C (H + T))) L :=
  tendsto_nhds_unique (G.tendsto_lowerFaces hg hd hf q hL) (G.u8d hg hd hf q hL)

end HTProof.Graph
