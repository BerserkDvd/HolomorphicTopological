module

public import HTProof.Fields.FreeAmplitude
public import HTProof.Fields.TestSigns
public import HTProof.Fields.ExteriorSymmetry

/-!
# The sign of a permutation of the surviving fields

Layer F, for F1 and D3. The differential signs from the reordered
form and its Grassmann coefficient cancel. The zero component
case needs no parity hypothesis on the component.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open Graph MvPolynomial
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} {H T n m m' k k' : ℕ}
  (φ : TestField odd H T σ J) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
  (G : Graph (n+1) m) (L : ℝ) (hk : 0 < k)

include hk

theorem evaluateEdges_free (τ : Equiv.Perm (Fin k)) (U : EdgeJets m (Fin k) H) :
    φ.evaluateEdges (a ∘ τ.symm) (ρ ∘ τ.symm) G L (freeMove τ m H U) =
      letterSign (oddPlaces odd a) τ • φ.evaluateEdges a ρ G L U := by
  rw [evaluateEdges_apply,evaluateEdges_apply,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl,
    edgeValue_free _ _ _ _ (φ.separated_regular a hk j)
      (φ.separated_regular _ hk _) _ (φ.separated_move a j τ)]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [φ.coefficient_move a j τ hn,smul_smul,smul_smul,
      (show ∀ x y z : ℂ, x*x = 1 → (x*y)*(x*z) = z*y by
        intro x y z hx
        linear_combination y*z*hx) _ _ _ (letterSign_sq _ _)]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [φ.separated_zero a j i hi,edgeValue_zero,zero_smul,smul_zero,mul_zero,zero_smul]

theorem exterior_free (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (r : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, r (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue b r G L (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      letterSign (oddPlaces odd a) τ • φ.exteriorValue a ρ G L U := by
  have he : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  have h₁ : b = a ∘ τ.symm := funext fun i => by simpa using hb (τ.symm i)
  have h₂ : r = ρ ∘ τ.symm := funext fun i => by simpa using hr (τ.symm i)
  rw [h₁,h₂]
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    freeMove_differences,φ.evaluateEdges_free a ρ G L hk]

theorem exterior_move (hd : 0 < H+T) (S : Finset (Fin m))
    (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (r : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, r (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue b r F L (rename (Prod.map (moveSlots e τ) id)
        (rename (Prod.map (swapEnds S) id) U)) =
      (letterSign (oddPlaces odd a) τ * (edgeOrder e (H+T) * orientation S (H+T))) •
        φ.exteriorValue a ρ G L U := by
  rw [mul_smul,← φ.exterior_edges a ρ G L hk hd S F e hs ht,
    ← φ.exterior_free a ρ F L hk τ b r hb hr]
  conv_rhs => arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin H → Fin H) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end HTProof.Pairing.TestField
end
