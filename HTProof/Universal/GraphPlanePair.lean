module

public import HTProof.Universal.GraphCornerLimit
public import HTProof.Universal.GraphPlaneCorner
public import HTProof.Universal.GraphPlaneFactor

/-!
# Explicit corner limits for a Laman pair

Layer U, statement U7. Move the root into the shrinking subgraph,
split the derivative word and evaluate the product of the two
plane-wave coefficients with the induced order and orientation.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Grassmann BoxTrace Filter Topology Function

variable {n m M s a b r H T k : ℕ}

noncomputable def responseAt (G : Graph (n + 1) M) (t : Fin M → ℝ) : Fin M → Fin n → ℂ :=
  Classical.epsilon (G.IsResponse t)

theorem responseAt_spec (G : Graph (n + 1) M) (hg : G.Connected)
    {t : Fin M → ℝ} (ht : ∀ e, 0 < t e) : G.IsResponse t (G.responseAt t) :=
  Classical.epsilon_spec (G.exists_response hg ht)

namespace Split

variable {F : Graph (n + 1) (m + 1)} (S : F.Split s r a b)

/-- Signed product with both marks and the original ordering of the times. -/
noncomputable def planePair (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (l : List (Fin a × Fin H)) (w : List (Fin b × Fin H))
    (i e : Fin (m + 1)) (u : Fin m → ℝ) : ℂ :=
  let K := cornerSet i e
  let v := cornerTimes i e u ∘ S.ein
  let t := cornerTimes i e u ∘ S.eout
  let D := S.outer.responseAt t
  cornerCoeff i e (monomial K) * ((-1 : ℂ) ^ S.slotInv H T * S.koszul H T K *
    (coeff (S.inK K) (S.inner.omegaD T (S.effectiveMomentum D lam) (z ∘ S.ein) l.get v) *
     coeff (S.outK K) (S.outer.omegaD T (lam ∘ S.vout) (z ∘ S.eout) w.get t)))

theorem tendsto_planePair (hg : F.Connected) (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    {E : Finset (Fin (m + 1))} (hE : ∀ j, j ∈ E ↔ ∃ l, S.ein l = j)
    (T : ℕ) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    {q : Fin k → Fin (m + 1) × Fin H} {l : List (Fin a × Fin H)}
    {w : List (Fin b × Fin H)} (hq : S.PartitionsWord q l w)
    {i e : Fin (m + 1)} (hi' : i ∉ E) (he : e ∈ E)
    {u : Fin m → ℝ} (hu : u ∈ cube _ 1) :
    Tendsto (fun L => ray (face ((F.omegaD T lam z q).onSide i 1)) (mask E) e L u)
      (𝓝[>] 0) (𝓝 (S.planePair T lam z l w i e u)) := by
  let v := cornerTimes i e u ∘ S.ein
  let t := cornerTimes i e u ∘ S.eout
  have hv : ∀ j, 0 < v j := fun j => cornerTimes_pos hu _ _ _
  have ht : ∀ j, 0 < t j := fun j => cornerTimes_pos hu _ _ _
  have h := S.tendsto_omegaD_factor hg hin hout hi ho hv ht
    (S.outer.responseAt_spec hout ht) T (cornerSet i e) lam z hq
  have hne : i ≠ e := fun h => hi' (h.symm ▸ he)
  refine (h.const_mul (cornerCoeff i e (monomial (cornerSet i e)))).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  dsimp only
  rw [ray, inner_jacobian (⟨e,he⟩ : ↥E) hL, Complex.real_smul, Complex.ofReal_pow,
    S.card_inK_corner hE hi' he]
  change _ = _ * cornerCoeff i e (F.omegaD T lam z q (update
    (e.insertNth L (rescale (mask E ∘ e.succAbove) L u)) i 1))
  rw [S.cornerTimes_merge hE hi' he, cornerCoeff_eq hne (F.omegaD _ _ _ _ _),
    mul_left_comm]

end Split

variable (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))

theorem partitions_collision_word (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
    (q : Fin k → Fin (m + 1) × Fin H) :
    (G.collisionSplit C hc he).PartitionsWord q (G.innerWordOfCard C he q) (G.outerWord C q) := by
  intro x
  rw [innerWordOfCard, List.map_map, ← G.splitWord_prod C q x]
  congr 2

noncomputable def lamanPair (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (i e : Fin (m + 1)) (u : Fin m → ℝ) : ℂ :=
  if he : (G.edgeSet C).Nonempty then
    let hc := G.collision_card he
    let ha := G.collision_edge_card he
    let π := vertexOrder C hc
    let S := G.collisionSplit C hc ha
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) *
      S.planePair T (permLam π lam) z (G.innerWordOfCard C ha q) (G.outerWord C q) i e u
  else 0


theorem corner_ray_permVertices (T : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (E : Finset (Fin (m + 1))) (i e : Fin (m + 1))
    {u : Fin m → ℝ} (hu : u ∈ cube _ 1) {L : ℝ} (hL : 0 < L) :
    ray (face (((G.permVertices π).omegaD T (permLam π lam) z q).onSide i 1)) (mask E) e L u =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) *
        ray (face ((G.omegaD T lam z q).onSide i 1)) (mask E) e L u := by
  let v := rescale (mask E ∘ e.succAbove) L u
  have hv (j) : 0 < v j := mul_pos (factor_pos _ hL j) (hu j (Set.mem_univ _)).1
  have ht (j) : 0 < update (e.insertNth (α := fun _ => ℝ) L v) i 1 j := by
    obtain rfl | h := eq_or_ne j i
    · simp
    rw [update_of_ne h]
    exact insertNth_pos _ hL hv _
  simp only [ray, face, Form.onSide, Pi.mul_apply, Complex.real_smul]
  unfold v at ht
  rw [Graph.omegaD_permVertices_all T z q ht π G lam, mul_smul_comm, mul_smul_comm,
    map_smul, smul_eq_mul, mul_left_comm]

theorem cornerLimits_lamanPair (hg : G.Connected) (hd : 0 < H + T)
    (hC : C ∈ G.properLamanSets H T) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    G.CornerLimits T lam z q (G.edgeSet C) (G.lamanPair C T lam z q) := by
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
  intro i hi e he' u hu
  have h := S.tendsto_planePair (hg.permVertices π) (hin.connected hd (Nat.succ_pos _))
    hout (G.collisionSplit_ein C hc ha) (G.collisionSplit_eout C hc ha)
    (G.collisionSplit_mem C hc ha) T (permLam π lam) z (G.partitions_collision_word C hc ha q)
    (Finset.mem_compl.mp hi) he' hu
  let d := (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T)
  have hsign : d * d = 1 := by
    unfold d
    rw [← mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [lamanPair, dite_eq_left he]
  refine (h.const_mul d).congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  dsimp only
  rw [G.corner_ray_permVertices T π lam z q _ _ _ hu hL, ← mul_assoc, hsign, one_mul]

end HTProof.Graph
