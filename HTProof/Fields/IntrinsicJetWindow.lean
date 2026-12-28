module

public import HTProof.Fields.IntrinsicLambdaInput
public import HTProof.Fields.LambdaReads
public import HTProof.Fields.DeformationJetData
public import HTProof.Fields.DefectLastRule

/-!
# One varying word in the intrinsic mixed collision

Keep the owner of the varying letters fixed. The window contains the
whole word at this vertex, including its normal jets. At zero momentum
the allowed total derivatives vanish in the local defect quotient.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Graph Graph.Defect Koszul TensorProduct Lambda
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R) (D : Finset (Fin (n+1)))

def symbol (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  if hd : D.Nonempty ∧ Dᶜ.Nonempty then
    ((Momentum.atZero G.odd A (n+1) r).rTensor R).comp
      (Momentum.wick D hd.1 hd.2 hc G A χ ℏ 1 0 a w)
  else 0

theorem symbol_total (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ)
    (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) (U : Jets (Fin l) (h+r)) :
    symbol G A χ hc ℏ D w a (atInput w v j * U) = 0 := by
  rw [symbol]
  split
  · rename_i hd
    rw [LinearMap.comp_apply,Momentum.input_derivative _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv]
    simp
  · rfl

def value (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) :=
  symbol G A χ hc ℏ D (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))

variable (u : Fin k → Fin (n+1)) (v : Fin (n+1)) (w : Fin m → Fin (n+1))
  (a : Fin k → ι ⊕ κ) (c : Fin m → ι ⊕ κ)
  (x : Fin k → Single (h+r)) (z : Fin m → Single (h+r))
  (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v)

def window (y : Fin l → ι ⊕ κ) :=
  (symbol G A χ hc ℏ D (owners u v w l) (join a y c)).comp
    (fill (tensorJets x) (tensorJets z) l)

include hu hw in
theorem window_total (y : Fin l → ι ⊕ κ) (j : Fin (h+r))
    (hv : Allowed D h r (v,j)) (U : Jets (Fin l) (h+r)) :
    window G A χ hc ℏ D u v w a c x z y (total j * U) = 0 := by
  have he := fill_total (tensorJets x) (tensorJets z) hu hw 0 j U
  simp only [Lambda.shifted,Pi.zero_apply,map_zero,add_zero] at he
  rw [window,LinearMap.comp_apply,he,symbol_total _ _ _ _ _ _ _ _ _ _ hv]

/-- The dependence on the parity of the new word can be arbitrary. -/
def bulkAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (hv : v ∉ D) (f : ℕ → ℂ) :
    JetAction ι (h+r) (Local G.odd A r ⊗[ℂ] R) where
  act := fun y => f (oddPlaces G.odd y).card •
    window G A χ hc ℏ D u v w a c x z (Sum.inl ∘ y)
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,window_total _ _ _ _ _ _ _ _ _ _ _ _ _ hu hw _ _
      (fun h => (hv h).elim),smul_zero]

def defectAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (f : ℕ → ℂ) :
    JetAction (Label ι κ r) h (Local G.odd A r ⊗[ℂ] R) where
  act := fun y => f (oddPlaces (theory G.odd A r).odd y).card •
    (window G A χ hc ℏ D u v w a c x z (Prod.fst ∘ asJet ∘ y)).comp
      (Marked.liftJets h (asJet ∘ y))
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,LinearMap.comp_apply,Marked.lift_total,
      window_total _ _ _ _ _ _ _ _ _ _ _ _ _ hu hw _ _ (fun _ => j.isLt),smul_zero]

end HTProof.Pairing.Defect.Intrinsic.WordSum
end
