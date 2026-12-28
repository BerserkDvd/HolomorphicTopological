module

public import HTProof.Fields.OperatorAlgebra

/-!
# Products of jets

Layer F, F2. Every local operator is a linear combination of products of jets.
The empty product represents the identity.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open scoped Classical

variable {ι : Type} {H : ℕ} (odd : ι → Bool)

def jetProduct (L : List (Jet ι H)) : Alg odd H :=
  (L.map (fun a => jet odd a.1 a.2)).prod

theorem jetProduct_induction (P : Alg odd H → Prop) (hL : ∀ L, P (jetProduct odd L))
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (x : Alg odd H) : P x := by
  let Q := fun y : Alg odd H => ∀ L : List (Jet ι H), P (jetProduct odd L * y)
  have h1 : Q 1 := fun L => by rw [mul_one]; exact hL L
  have step : ∀ a y, Q y → Q (a*y) := by
    intro a
    induction a using induction odd with
    | c z =>
      intro y hy L
      rw [← Algebra.smul_def,mul_smul_comm]
      exact hs z _ (hy L)
    | j i p =>
      intro y hy L
      have h : jetProduct odd (L ++ [(i,p)]) = jetProduct odd L * jet odd i p := by
        simp [jetProduct]
      rw [← mul_assoc,← h]
      exact hy _
    | mul a b h₁ h₂ =>
      intro y hy
      rw [mul_assoc]
      exact h₁ _ (h₂ _ hy)
    | add a b h₁ h₂ =>
      intro y hy L
      rw [add_mul,mul_add]
      exact ha _ _ (h₁ _ hy L) (h₂ _ hy L)
  simpa [jetProduct] using step x 1 h1 []

end HTProof.Pairing.Operator
end
