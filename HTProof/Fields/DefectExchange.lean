module

public import HTProof.Fields.DefectAmplitude
public import HTProof.Fields.DefectEdgeMove

/-!
# The amplitude after a permutation of the letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). If the letters are listed in
another order, the pairs of a matching are listed in another order too, and some of the edges are
reversed. The signs for this change of the graph and for the order of the letters which are left
over combine with the change of the Koszul sign of the matching. What remains is the Koszul sign
`withinSign` for the exchange of letters at the same vertex (`amplitude_move`). Here the propagator
has to be graded symmetric (`Compatible`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}



section
variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} {m' k' : ℕ}
  (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
  (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (L : Λ)

/-- The integral of a graph with letters at its vertices changes by a sign if the edges are permuted
and those in `S` are reversed. -/
theorem exterior_edges (hk : 0 < k) (hd : 0 < h+r+(t+s)) (S : Finset (Fin m))
    (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ a ρ D F L
      (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
        (rename (Prod.map (swapEnds S) id) U)) =
    (edgeOrder e (h+r+(t+s)) * Graph.orientation S (h+r+(t+s))) • exteriorValue φ a ρ D G L U := by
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
  rw [edgeValue_transport _ _ _ _ _ _ _ (φ.separated_regular a hk j) hd,mul_smul]

variable (hk : 0 < k)
include hk

/-- The integral of a graph after a permutation `τ` of the free letters changes by the Koszul sign
of the odd letters. -/
theorem evaluateEdges_free (τ : Equiv.Perm (Fin k)) (U : EdgeJets m (Fin k) (h+r)) :
    evaluateEdges φ (a ∘ τ.symm) (ρ ∘ τ.symm) D G L (freeMove τ m (h+r) U) =
      letterSign (oddPlaces odd a) τ • evaluateEdges φ a ρ D G L U := by
  rw [evaluateEdges_apply,evaluateEdges_apply,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl,
    edgeValue_free _ _ _ _ _ (φ.separated_regular a hk j)
      (φ.separated_regular _ hk _) _ (φ.separated_move a j τ)]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [φ.coefficient_move a j τ hn,smul_smul,smul_smul,
      (show ∀ x y z : ℂ, x*x = 1 → (x*y)*(x*z) = z*y by
        intro x y z hx
        linear_combination y*z*hx) _ _ _ (letterSign_sq _ _)]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [φ.separated_zero a j i hi,edgeValue_zero,zero_smul,smul_zero,mul_zero,zero_smul]

/-- The integral of a graph, as a function of the derivatives of all letters, changes by the Koszul
sign of the odd letters if the free letters are permuted by `τ`. -/
theorem exterior_free (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b ρ₂ D G L (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      letterSign (oddPlaces odd a) τ • exteriorValue φ a ρ D G L U := by
  have he : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  have h₁ : b = a ∘ τ.symm := funext fun i => by simpa using hb (τ.symm i)
  have h₂ : ρ₂ = ρ ∘ τ.symm := funext fun i => by simpa using hr (τ.symm i)
  rw [h₁,h₂]
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    freeMove_differences,evaluateEdges_free φ a ρ D G L hk]

/-- The integral of a graph changes by the product of the two signs of `exterior_edges` and
`exterior_free`, if the order of the edges, their directions and the order of the free letters are
changed. -/
theorem exterior_move (hd : 0 < h+r+(t+s)) (S : Finset (Fin m))
    (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b ρ₂ D F L (rename (Prod.map (moveSlots e τ) id)
        (rename (Prod.map (swapEnds S) id) U)) =
      (letterSign (oddPlaces odd a) τ * (edgeOrder e (h+r+(t+s)) * Graph.orientation S (h+r+(t+s)))) •
        exteriorValue φ a ρ D G L U := by
  rw [mul_smul,← exterior_edges φ a ρ D G L hk hd S F e hs ht,
    ← exterior_free φ a ρ D F L hk τ b ρ₂ hb hr]
  conv_rhs => arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin (h+r) → Fin (h+r)) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end


open Koszul Operator JetWord

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J) (ℏ : R)
  (L : Λ) (D : Finset (Fin (n+1))) (b : R) (a : Fin l → ι)

/-- The contribution of one matching after a permutation `π` of the letters changes by the Koszul
sign for the letters at the same vertex. -/
theorem matchingAmplitude_move (hG : G.fields.Compatible) (hd : 0 < h+r+(t+s))
    (u : Reindex w w' π) (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matchingAmplitude G φ ℏ L D b (a ∘ π.symm) (u.move p) (rename (Prod.map π id) U) =
      withinSign (oddPlaces G.odd a) w π • matchingAmplitude G φ ℏ L D b a p U := by
  have hm : (graph (u.move p)).Connected ∧ 0 < (unused (u.move p)).card ↔
      (graph p).Connected ∧ 0 < (unused p).card := by rw [u.move_connected,u.move_unused]
  rw [matchingAmplitude_eq,matchingAmplitude_eq]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · rw [ite_eq_left (hm.mpr hp),ite_eq_left hp]
    have hb (i) : ((a ∘ π.symm) ∘ freeLabel (u.move p)) (u.free p i) = (a ∘ freeLabel p) i := by
      simp [u.free_apply]
    have hr (i) : freeOwner (u.move p) (u.free p i) = freeOwner p i := by
      simp [freeOwner,u.free_apply,u.owner]
    have hc : (u.move p).val.card = p.val.card := by simp [Reindex.move]
    rw [u.arrange_move,exterior_move φ _ _ D _ _ hp.2 hd _ _ _ (u.move_src p) (u.move_tgt p)
      _ _ _ hb hr,oddPlaces_move,
      u.factor (s := oddPlaces G.odd a) p (G.fields.pair_parity a) (G.fields.transports a hG π),
      show oddPlaces G.odd (a ∘ freeLabel p) = freeOdd p (oddPlaces G.odd a) from
        G.fields.free_odd a p,← TensorProduct.smul_tmul',
      show loops (n+1) (u.move p).val.card = loops (n+1) p.val.card by rw [hc],
      smul_smul,smul_smul]
    congr 1
    have ha := edgeOrder_sq (u.edges p) (h+r+(t+s))
    have ho := orientation_sq (Reindex.turned π p) (h+r+(t+s))
    have hf := letterSign_sq (freeOdd p (oddPlaces G.odd a)) (u.free p)
    generalize edgeOrder (u.edges p) (h+r+(t+s)) = x, Graph.orientation (Reindex.turned π p) (h+r+(t+s)) = y,
      letterSign (freeOdd p (oddPlaces G.odd a)) (u.free p) = z at *
    linear_combination withinSign (oddPlaces G.odd a) w π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p * (y^2*z^2*ha + z^2*ho + hf)
  · rw [ite_eq_right (mt hm.mp hp),ite_eq_right hp,smul_zero]

/-- **The amplitude after a permutation `π` of the letters** changes by the Koszul sign `withinSign`
for the letters at the same vertex. The letter `π i` is at the vertex at which the letter `i`
was. -/
theorem amplitude_move (hG : G.fields.Compatible) (hd : 0 < h+r+(t+s))
    (u : Reindex w w' π) (U : Jets (Fin l) (h+r)) :
    amplitude G φ ℏ L D b w' (a ∘ π.symm) (rename (Prod.map π id) U) =
      withinSign (oddPlaces G.odd a) w π • amplitude G φ ℏ L D b w a U := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,← Equiv.sum_comp u.equiv,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => matchingAmplitude_move G φ ℏ L D b a hG hd u p U

end HTProof.Pairing.Marked
end
