module

public import HTProof.Universal.GraphCollisionOrder
public import HTProof.Universal.GraphCollisionPerm
public import HTProof.Universal.GraphSplitTrace

/-!
# The mixed moment formula for an arbitrary proper collision

Layer U, statement U8(d). The fixed exterior trace is determined without
a limit, on every proper Laman set. Matching it with the quotient insertion
is now an equality of two explicit expressions.
-/

@[expose] public section

namespace HTProof.Graph

open Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))
  {C : Finset (Fin (n + 1))}
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem collision_card (he : (G.edgeSet C).Nonempty) :
    C.card = C.card - 1 + 1 := by
  have := G.card_ge_two he
  omega

theorem collision_edge_card (he : (G.edgeSet C).Nonempty) :
    (G.edgeSet C).card = (G.edgeSet C).card - 1 + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.mpr he)).symm

/-- Sum of the integrated mixed symbols, with the sign of the vertex
permutation which puts the relative vertices first and the root last. -/
noncomputable def collisionTrace
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (C : Finset (Fin (n + 1))) :
    Density (G.edgeSet C) :=
  fun τ => if he : (G.edgeSet C).Nonempty then
    let hc := G.collision_card he
    let ha := G.collision_edge_card he
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc ha
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) *
      S.splitTrace (permForm π f) q (S.exteriorTimes (G.collisionSplit_mem C hc ha) τ)
  else 0

theorem tendsto_fixedExterior (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) (hC : C ∈ G.properLamanSets H T)
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) (hτ : ∀ j, 0 < τ j) :
    Tendsto (G.fixedExterior f q (G.edgeSet C) τ) (𝓝[>] 0)
      (𝓝 (G.collisionTrace f q C τ)) := by
  obtain ⟨_, he, hl⟩ := G.mem_properLamanSets.mp hC
  rw [collisionTrace, dite_eq_left he]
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
  have ht := S.tendsto_fixedExterior (G.collisionSplit_mem C hc ha) (hg.permVertices π) hd
    (hf.permForm π) hin hout q τ hτ
  let z := (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T)
  have hz : z * z = 1 := by
    unfold z
    rw [← mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  refine (ht.const_mul z).congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  rw [G.fixedExterior_permVertices π f q hL hτ, ← mul_assoc, hz, one_mul]

theorem fixedExteriorInsertion_iff_collisionTrace (hg : G.Connected) (hd : 0 < H + T)
    (hf : IsTestData f) (q : Fin k → Fin (m + 1) × Fin H) (hC : C ∈ G.properLamanSets H T) :
    G.FixedExteriorInsertion hf q C ↔ ∀ τ : ↥((G.edgeSet C)ᶜ) → ℝ, (∀ i, 0 < τ i) →
      G.collisionTrace f q C τ =
        G.quotientDensity C (G.insertion C hf q (G.insertionSign C (H + T))) τ := by
  constructor
  · exact fun h τ hτ => tendsto_nhds_unique (G.tendsto_fixedExterior hg hd hf q hC τ hτ) (h τ hτ)
  · intro h τ hτ
    rw [← h τ hτ]
    exact G.tendsto_fixedExterior hg hd hf q hC τ hτ

/-- To identify the limit with the insertion sum, an equality of
integrated symbols on nonzero tests supported at the odd root suffices. -/
theorem u8d_of_collisionTrace (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H)
    (h : ∀ C ∈ G.properLamanSets H T, (G.contract C).Sparse H T →
      ∀ hC : C.Nonempty, ∀ b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T),
        ∀ hb : IsTestData b, rootTest C (C.max' hC) b = b → b ≠ 0 →
          ∀ τ : ↥((G.edgeSet C)ᶜ) → ℝ, (∀ i, 0 < τ i) →
            G.collisionTrace b q C τ =
              G.quotientDensity C (G.insertion C hb q (G.insertionSign C (H + T))) τ)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD f q ε L e ε) (𝓝[>] 0)
      (𝓝 (G.wholeTerm f q + ∑ C ∈ G.properLamanSets H T,
        (G.contract C).insertionAmplitude (G.insertion C hf q (G.insertionSign C (H + T))) L)) :=
  G.u8d_of_root_tests hg hd hf q (fun C hc hs hC b hb hr hn =>
    (G.fixedExteriorInsertion_iff_collisionTrace hg hd hb q hc).mpr (h C hc hs hC b hb hr hn)) hL

end HTProof.Graph
