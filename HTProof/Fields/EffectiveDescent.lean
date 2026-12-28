module

public import HTProof.Fields.AmplitudeRule
public import HTProof.Fields.BracketDescent
public import HTProof.Fields.EffectiveVariation

/-!
# Independence of the finite presentation at positive scale

Layer D, D2. Apply the linear extension in a different slot of
the connected sum at each step. The parameter crossing cancels
the two signs in the permutation of the connected amplitude.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct Function IntegralSum
open scoped Classical

variable {ι J σ R α β γ : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {k H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R) (L : ℝ)
  (hG : G.fields.Compatible) (hd : 0 < H+T) (hL : 0 < L)

include hG hd in
theorem tupleValue_permute (x : Fin (k+2) → JetWord ι H) (t : Fin (k+2) → ℕ)
    (r : Fin (k+2) → R) (π : Equiv.Perm (Fin (k+2)))
    (hp : TotalParity (degree G.odd ∘ x) t (H+T)) (hr : SuperCommutes t r) :
    G.tupleValue φ h L (x ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm) = G.tupleValue φ h L x t r := by
  rw [tupleValue,tupleValue,collect_permute _ _ _ π hp hr,map_smul,
    G.connectedAmplitude_permute φ h L _ hG hd,Function.comp_assoc]

theorem connectedOrder_value [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (d : ℕ) :
    value (TestIntegral.effective L) (G.connectedOrder φ h X v c d) =
      (Nat.factorial (d+2) : ℂ)⁻¹ •
        ∑ e : Fin (d+2) → β, G.tupleValue φ h L (X ∘ e) (v ∘ e) (c ∘ e) := by
  simp only [connectedOrder,map_smul,map_sum,tupleValue,connectedAmplitude,LinearMap.sum_apply,
    G.graphAmplitude_eq]

include hG hd hL

section

variable (X : α → JetWord ι H) (v : α → ℕ) (c : α → R)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))

include hp hr

theorem amplitude_slot (x : Fin (k+2) → α) (i : Fin (k+2)) :
    ∃ A : In G.odd H ⊗[ℂ] R →ₗ[ℂ] Response σ R, ∀ a,
      G.tupleValue φ h L (X ∘ update x i a) (v ∘ update x i a) (c ∘ update x i a) =
        A (G.wordClass (X a) ⊗ₜ[ℂ] c a) := by
  let π := Equiv.swap i (Fin.last (k+1))
  let y := Fin.init (x ∘ π.symm)
  refine ⟨G.amplitudeLast φ h L (X ∘ y) (v ∘ y) (c ∘ y) hG hd hL,fun a => ?_⟩
  rw [← G.tupleValue_permute φ h L hG hd (X ∘ update x i a) (v ∘ update x i a)
    (c ∘ update x i a) π (fun j => hp (update x i a j))
    (fun j k => hr (update x i a j) (update x i a k))]
  simp only [Function.comp_assoc,π,swap_last_update,final_comp]
  exact (G.amplitudeLast_word φ h L hG hd hL _ _ _ _ (v a) _).symm

theorem effective_reindex [Fintype β] [Fintype γ] (g : β → α) (f : γ → α)
    (he : G.present (X ∘ g) (c ∘ g) = G.present (X ∘ f) (c ∘ f)) (b : ℕ) :
    G.effectiveW φ h (X ∘ g) (v ∘ g) (c ∘ g) b L =
      G.effectiveW φ h (X ∘ f) (v ∘ f) (c ∘ f) b L := by
  rw [effectiveW_split,effectiveW_split,← G.interaction_present,← G.interaction_present,he]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [connectedOrder_value,connectedOrder_value]
  congr 1
  exact sum_tuples_eq (fun i => G.wordClass (X i) ⊗ₜ[ℂ] c i) g f he
    (fun x : Fin (k+2) → α => G.tupleValue φ h L (X ∘ x) (v ∘ x) (c ∘ x))
    (G.amplitude_slot φ h L hG hd hL X v c hp hr)

end

theorem effectiveW_congr [Fintype β] [Fintype γ] (P : Parameters R)
    (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (Y : γ → JetWord ι H)
    (u : γ → ℕ) (r : γ → R)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (hq : ∀ i, (-1 : ℂ)^(degree G.odd (Y i) + u i) = (-1 : ℂ)^(H+T))
    (hc : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
    (hr : ∀ i, P.parity (r i) = (-1 : ℂ)^u i • r i)
    (he : G.present X c = G.present Y r) (b : ℕ) :
    G.effectiveW φ h X v c b L = G.effectiveW φ h Y u r b L := by
  have ha (i : β ⊕ γ) : eigen P.parity (Sum.elim v u i) (Sum.elim c r i) := by
    cases i with
    | inl i => exact hc i
    | inr j => exact hr j
  exact G.effective_reindex φ h L hG hd hL (Sum.elim X Y) (Sum.elim v u) (Sum.elim c r)
    (by rintro (i|j); exact hp i; exact hq j) (fun i j => P.graded (ha i) (ha j))
    Sum.inl Sum.inr he b

end HTProof.Pairing.Operator.PairingData
end
