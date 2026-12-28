module

public import HTProof.Analysis.BoxSlices
public import HTProof.Universal.GraphInsertionTrace

/-!
# The proper collision at fixed exterior times

Layer U, statement U8(d). The only remaining limit can be taken with
every exterior time held fixed. The inner ratios run through a unit box,
and their face sum may be taken before passing to the limit.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ} {S : Finset (Fin (m + 1))}
  {a : Form (Fin n → Space H T) (PosDir n H T)} (G : Graph n (m + 1))

/-- On the face marked by e, its time equals r, the remaining inner times
are r times the ratios u, and the exterior times are τ. -/
noncomputable def collisionTimes (e : ↥S) (r : ℝ) (τ : ↥(Sᶜ) → ℝ)
    (u : ↥(S.erase e.val) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if h : i ∈ S then
    if hi : i = e.val then r else r * u ⟨i, Finset.mem_erase.mpr ⟨hi, h⟩⟩
  else τ ⟨i, Finset.mem_compl.mpr h⟩

theorem collisionTimes_eq (e : ↥S) (r : ℝ) (τ : ↥(Sᶜ) → ℝ) (u : ↥(S.erase e.val) → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) e.val r
      (rescale (mask S ∘ e.val.succAbove) r (joinTimes e (τ,u))) = collisionTimes e r τ u := by
  funext i
  by_cases hi : i = e.val
  · simp [hi, collisionTimes, e.prop]
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
  by_cases h : e.val.succAbove j ∈ S <;>
    simp [collisionTimes, hi, h, rescale, factor, mask, joinTimes_apply, splitIndex]

theorem inner_jacobian (e : ↥S) {r : ℝ} (hr : 0 < r) :
    (∏ j, factor (mask S ∘ e.val.succAbove) r j) = r ^ (S.card - 1) := by
  have hf (i) : factor (mask S) r i = if i ∈ S then r else 1 := by
    by_cases h : i ∈ S <;> simp [factor, mask, h]
  have hp : ∏ i, factor (mask S) r i = r ^ S.card := by
    simp only [hf, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const]
  have hs : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨e.val,e.prop⟩)
  rw [Fin.prod_univ_succAbove _ e.val, hf, ite_eq_left e.prop] at hp
  apply mul_left_cancel₀ hr.ne'
  rw [← pow_succ', hs]
  exact hp

noncomputable def fixedExterior (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) (S : Finset (Fin (m + 1))) (τ : ↥(Sᶜ) → ℝ) (r : ℝ) : ℂ :=
  ∑ e : ↥S, ∫ u in cube (↥(S.erase e.val)) 1,
    (r : ℂ) ^ (S.card - 1) * Grassmann.coeff Finset.univ
      (Grassmann.θ e.val * G.wD a q (collisionTimes e r τ u))

theorem slicedInner_eq (q : Fin k → Fin (m + 1) × Fin H) (τ : ↥(Sᶜ) → ℝ) {r : ℝ} (hr : 0 < r) :
    slicedInner (face (G.wD a q)) S r τ = G.fixedExterior a q S τ r := by
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold slicedFace
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [ray, inner_jacobian e hr, Complex.real_smul, Complex.ofReal_pow, face, collisionTimes_eq]

theorem tendsto_inner_of_fixedExterior (hg : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) {x y : Fin (m + 1) → ℝ}
    (hv : Valid L x y) (hx : zeros x = S) (d : Density S)
    (ht : ∀ τ : ↥(Sᶜ) → ℝ, (∀ i, 0 < τ i) →
      Tendsto (G.fixedExterior a q S τ) (𝓝[>] 0) (𝓝 (d τ))) :
    Tendsto (inner (face (G.wD a q)) x y) (𝓝[>] 0) (𝓝 (mass S d x y)) := by
  refine tendsto_inner_of_slices _ hL hx ?_ d ?_
  · intro e
    obtain ⟨B, hi, hb⟩ := G.ray_bound hg hd ha q hL hv e.val
    refine ⟨B, hi, fun r hr hrL => ⟨?_, hb r hr hrL⟩⟩
    have hm : MeasurableSet (ratios x y e.val) := measurableSet_region _ _
    refine hi.mono' (ContinuousOn.aestronglyMeasurable ?_ hm)
      ((ae_restrict_iff' hm).mpr (.of_forall (hb r hr hrL)))
    exact ((G.continuousOn_face hg ha q e.val hr).comp
      (continuous_rescale (x ∘ e.val.succAbove) r).continuousOn
      (fun _ hu => rescale_mem hv hr hrL hu)).const_smul (∏ i, factor (x ∘ e.val.succAbove) r i)
  · intro τ hτ
    have hp (i) : 0 < τ i := (hv _).1.trans_lt (hτ i (Set.mem_univ _)).1
    exact (ht τ hp).congr' (eventually_nhdsWithin_of_forall fun r hr =>
      (G.slicedInner_eq (a := a) q τ hr).symm)

variable (F : Graph (n + 1) (m + 1))
  {b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The pointwise identity. Both sides are independent of L and
no integration over exterior times occurs here. -/
def FixedExteriorInsertion (ha : IsTestData b) (q : Fin k → Fin (m + 1) × Fin H)
    (C : Finset (Fin (n + 1))) : Prop :=
  ∀ τ : ↥((F.edgeSet C)ᶜ) → ℝ, (∀ i, 0 < τ i) →
    Tendsto (F.fixedExterior b q (F.edgeSet C) τ) (𝓝[>] 0)
      (𝓝 (F.quotientDensity C (F.insertion C ha q (F.insertionSign C (H + T))) τ))

/-- **U8(d) from a calculation at fixed positive exterior times.**
Only the sparse quotients of proper Laman sets require such a calculation. -/
theorem u8d_of_fixedExterior (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H)
    (ht : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T →
      F.FixedExteriorInsertion ha q C) (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD b q ε L e ε) (𝓝[>] 0)
      (𝓝 (F.wholeTerm b q + ∑ C ∈ F.properLamanSets H T,
        (F.contract C).insertionAmplitude (F.insertion C ha q (F.insertionSign C (H + T))) L)) := by
  apply F.u8d_of_insertionTrace hg hd ha q hL
  intro C hc hq x y hv hx
  exact F.tendsto_inner_of_fixedExterior hg hd ha q hL hv hx _ (ht C hc hq)

end HTProof.Graph
