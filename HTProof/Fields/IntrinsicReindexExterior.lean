module

public import HTProof.Fields.IntrinsicReversal
public import HTProof.Fields.IntrinsicVolumeExchange

/-!
# The amplitude with its sign for edges with other numbers and directions

Layer F, for statement D8 of `SPEC.md`, section 7. Let the edges in a set `S` be reversed, let all
edges be renumbered by `e`, and let the letters which are not paired be renumbered by `τ`. The
amplitude of a graph at the scale `L`, as a function of the derivatives of all letters and times the
sign of the graph, changes by three signs (`reindex_exterior`). They are the sign `suspendedOrder`
of `e`, the sign `reversal` of the reversed edges, and the sign of the permutation of the odd
letters by `τ`. For edges which keep their directions this is `exterior_move` in
`IntrinsicVolumeExchange.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000
open MvPolynomial Graph Graph.Defect TensorProduct Marked HTProof.Pairing.Defect.Intrinsic.Momentum
variable {n m k l h t r s m' k' : ℕ}
section
variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (ρ : Fin k → Fin n) (a : TestForm k (h+r) (t+s)) (L : ℝ)
  (S : Finset (Fin m))

/-- The amplitude with the sign of the graph for one test form, after the reversal of the edges in
`S` and a renumbering `e` of all edges. -/
theorem edgeValue_reindex (ha : IsTestData a) (F : Finset (Fin m)) (e : Equiv.Perm (Fin m))
    (he : ∀ i, e i ∈ F ↔ i ∈ E) (had : E ⊆ G.edgeSet D) (U : EdgeJets m (Fin k) (h+r)) :
    (suspendedOrder E e h t r s * sign D F 0 h t r s) *
      edgeValue D ((G.orient S).permEdges e.symm) F ρ a L (transportEdges e S k (h+r) U) =
    reversal E S h t r s * (sign D E 0 h t r s * edgeValue D G E ρ a L U) := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,mul_add,h,h',map_add,mul_add,mul_add]
  | monomial p c =>
    have hu : monomial p (1 : ℂ) = wordJet (shiftWord p).get (variablesOf (freeWord p)) := by
      rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,transport_word,map_smul,edgeValue_wordJet D _ _ _ _ L ha,
      edgeValue_wordJet D _ _ _ _ L ha]
    simp only [smul_eq_mul]
    rw [mul_left_comm _ c,mul_left_comm _ (reflectWord S _),
      oriented_volume D (G.orient S) E F e he _ _ (reversal_allowed D G E S had) L 0,
      volume_reverse D G E S _ _ had L]
    linear_combination c * reversal E S h t r s * sign D E 0 h t r s *
      Graph.Defect.Intrinsic.graphValue D G E (shiftWord p).get (partialJet ρ (freeWord p) a) L *
        reflectWord_sq S (shiftWord p).get

end

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (G : Graph (n+1) m)
  (E : Finset (Fin m)) (L : ℝ) (hk : 0 < k) (had : E ⊆ G.edgeSet D)
  (S : Finset (Fin m)) (F : Graph (n+1) m') (K : Finset (Fin m')) (e : Fin m ≃ Fin m')
  (hs : ∀ i, F.src (e i) = (G.orient S).src i) (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
  (heq : ∀ i, e i ∈ K ↔ i ∈ E)
include hk had hs ht heq

/-- The amplitude with the sign of the graph for test fields, after the reversal of the edges in `S`
and a renumbering of all edges. -/
theorem reindex_edges (U : Jets (Letter m (Fin k)) (h+r)) :
    (suspendedOrder E e h t r s * sign D K 0 h t r s) •
      exteriorValue φ a ρ D F K L
        (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
          (rename (Prod.map (swapEnds S) id) U)) =
    reversal E S h t r s • (sign D E 0 h t r s • exteriorValue φ a ρ D G E L U) := by
  have he : m = m' := by simpa using Fintype.card_congr e
  subst m'
  have hf : F = (G.orient S).permEdges e.symm := by
    have h₁ : F.src = (G.orient S).src ∘ e.symm := funext fun i => by
      simpa using hs (e.symm i)
    have h₂ : F.tgt = (G.orient S).tgt ∘ e.symm := funext fun i => by
      simpa using ht (e.symm i)
    cases F
    simp only at h₁ h₂
    subst_vars
    rfl
  subst F
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evaluateEdges_apply,
    transport_differences,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,smul_smul,mul_assoc (reversal _ _ _ _ _ _),edgeValue_reindex _ _ _ _ _ _ S
    (φ.separated_regular a hk j) _ _ heq had]

/-- **The amplitude with the sign of the graph after the reversal of the edges in `S` and a
renumbering of the edges and of the remaining letters.** `F` is the graph which results, and `K` is
the set of its defect edges. -/
theorem reindex_exterior
    (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    (suspendedOrder E e h t r s * sign D K 0 h t r s) •
      exteriorValue φ b ρ₂ D F K L (rename (Prod.map (moveSlots e τ) id)
        (rename (Prod.map (swapEnds S) id) U)) =
    (letterSign (oddPlaces odd a) τ * reversal E S h t r s) • (sign D E 0 h t r s • exteriorValue φ a ρ D G E L U) := by
  rw [mul_smul (letterSign _ _),← reindex_edges φ a ρ D G E L hk had S F K e hs ht heq,smul_comm (letterSign _ _),
    ← exterior_free φ a ρ D F K L hk τ b ρ₂ hb hr]
  conv_rhs => arg 2; arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin (h+r) → Fin (h+r)) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
