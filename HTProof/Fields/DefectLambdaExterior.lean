module

public import HTProof.Fields.DefectLambdaEdges

/-!
# The output of a graph after a change of all orders

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). The output of a graph for inputs
with momenta is an interaction on the defect (`exterior`). It changes by a sign if the edges are
permuted and some of them are reversed (`exterior_edges`), and by the Koszul sign if the letters
which are left over are permuted (`exterior_free`). The two changes together are `exterior_move`.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Koszul JetWord
variable {m' k' : ℕ} (odd : ι → Bool) (D : Finset (Fin (n+1))) (hc : 0 < r+s)
  (μ : Fin (n+1) → Lambda.Mom (h+r)) (t : ℕ)
  (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) m)
  (hk : 0 < k) (hd : D.Nonempty) (hg : G.Connected) (hm : 0 < m)

include hd hg hm in
/-- The output changes by a sign if the edges are renumbered by `e` and those in `S` are
reversed. -/
theorem exterior_edges (S : Finset (Fin m)) (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exterior odd D hc μ t a ρ F hk
      (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
        (rename (Prod.map (swapEnds S) id) U)) =
    (edgeOrder e (h+r+(t+s)) * Graph.orientation S (h+r+(t+s))) •
      exterior odd D hc μ t a ρ G hk U := by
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
  have he := pack_mem odd a hk t (tangent μ)
    (transport D G hc hd hg hm e S ρ μ t (differences m (Fin k) (h+r) U))
  simp only [exterior,LinearMap.comp_apply,act,AlgHom.toLinearMap_apply,transport_differences]
  apply sub_eq_zero.mp
  rw [← map_smul,← map_sub,← map_smul,← map_sub,Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr he

/-- The output changes by the Koszul sign of the odd letters if the letters which are left over are
renumbered by `τ`. -/
theorem exterior_free (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hk' : 0 < k') (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exterior odd D hc μ t b ρ₂ G hk' (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      letterSign (oddPlaces odd a) τ • exterior odd D hc μ t a ρ G hk U := by
  have he : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  have h₁ : b = a ∘ τ.symm := funext fun i => by simpa using hb (τ.symm i)
  have h₂ : ρ₂ = ρ ∘ τ.symm := funext fun i => by simpa using hr (τ.symm i)
  rw [h₁,h₂]
  simp only [exterior,LinearMap.comp_apply,act_free,pack_move,map_smul]

include hd hg hm in
/-- **The output changes by the product of the signs of `exterior_edges` and `exterior_free`**, if
the order of the edges, their directions and the order of the letters which are left over are
changed. -/
theorem exterior_move (S : Finset (Fin m))
    (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1)) (hk' : 0 < k')
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exterior odd D hc μ t b ρ₂ F hk' (rename (Prod.map (moveSlots e τ) id)
        (rename (Prod.map (swapEnds S) id) U)) =
      (letterSign (oddPlaces odd a) τ * (edgeOrder e (h+r+(t+s)) * Graph.orientation S (h+r+(t+s)))) •
        exterior odd D hc μ t a ρ G hk U := by
  rw [mul_smul,← exterior_edges odd D hc μ t a ρ G hk hd hg hm S F e hs ht,
    ← exterior_free odd D hc μ t a ρ F hk τ b ρ₂ hk' hb hr]
  conv_rhs => arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin (h+r) → Fin (h+r)) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end HTProof.Pairing.Defect.Momentum
end
