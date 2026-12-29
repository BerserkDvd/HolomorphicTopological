module

public import HTProof.Fields.DefectLastRule
public import HTProof.Fields.DeformationJetData
public import HTProof.Fields.IntrinsicLambdaInput
public import HTProof.Fields.LambdaReads

/-!
# Functions of the words at the vertices which respect the relations of interactions

Layer F, for statement D8 of `SPEC.md`, section 7. A `JetKernel G A n M` is a linear function of the
letters at `n+1` vertices with values in a module `M`, for every set of vertices on the defect. It
is zero on total derivatives at a vertex, in the directions along the defect if the vertex is on the
defect. The condition `JetKernel.Exchanges` says that it is multiplied by the Koszul sign if two
neighbouring letters at the same vertex are exchanged. Examples are the sums over the matchings in
the vector field (`WordSum.letters`) and in the effective action (`Volume.kernel`), for the graphs
with vertices in the bulk and on the defect.

`window` is the function of the letters at one vertex `v`, with the others fixed, and `bulkAction`
and `defectAction` are this function on the words of the bulk and on the words on the defect. If
`Exchanges` holds, both respect the exchange of letters (`bulk_exchange`, `defect_exchange`). So
they are defined on interactions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Koszul TensorProduct Lambda Graph Graph.Defect

/-- **A linear function of the letters at `n+1` vertices which is zero on total derivatives.** `D` is
the set of the vertices on the defect, the letters `a` are at the vertices `w`, and the argument is
a polynomial in their derivatives. The total derivatives are those at one vertex, in the directions
which are allowed there. -/
structure JetKernel {ι κ : Type} {h t r s : ℕ}
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (n : ℕ)
    (M : Type) [AddCommGroup M] [Module ℂ M] where
  /-- The function of the letters. -/
  symbol : ∀ (_D : Finset (Fin (n+1))) {l : ℕ},
    (Fin l → Fin (n+1)) → (Fin l → ι ⊕ κ) → Jets (Fin l) (h+r) →ₗ[ℂ] M
  /-- It is zero on total derivatives. -/
  total_zero : ∀ (D : Finset (Fin (n+1))) {l : ℕ} (w : Fin l → Fin (n+1))
    (a : Fin l → ι ⊕ κ) (v : Fin (n+1)) (j : Fin (h+r)), Allowed D h r (v,j) →
    ∀ U, symbol D w a (atInput w v j * U) = 0

namespace WordSum

variable {ι κ : Type} {l h t r s : ℕ}

/-- An exchange of two letters does not change the number of odd letters. -/
theorem swap_card {τ : Type} (odd : τ → Bool) (y : Fin l → τ) (i j : Fin l) :
    (oddPlaces odd (y ∘ Equiv.swap i j)).card = (oddPlaces odd y).card := by
  simpa only [Equiv.symm_swap,Finset.card_map] using
    congrArg Finset.card (oddPlaces_move odd y (Equiv.swap i j))

/-- A letter on the defect has the parity of its field. -/
theorem asJet_odd (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (b : Label ι κ r) :
    Sum.elim G.odd A.odd (asJet b).1 = (theory G.odd A r).odd b := by
  rcases b with ⟨i,p⟩|i <;> rfl

end WordSum

namespace JetKernel
open Operator JetWord Koszul TensorProduct Lambda Function
variable {ι κ M : Type} [AddCommGroup M] [Module ℂ M] {n m k l h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (K : JetKernel G A n M)

/-- **The condition for exchanging letters**: the function is multiplied by the Koszul sign if two
neighbouring letters `i` and `j` at the same vertex are exchanged. -/
def Exchanges : Prop :=
  ∀ (D : Finset (Fin (n+1))) {l : ℕ} (w : Fin l → Fin (n+1)), Monotone w →
    ∀ (a : Fin l → ι ⊕ κ) (y : Fin l → Single (h+r)) (i j : Fin l),
      i.val + 1 = j.val → w i = w j →
      K.symbol D w (a ∘ Equiv.swap i j) (tensorJets (y ∘ Equiv.swap i j)) =
        exchange (Sum.elim G.odd A.odd) (a i) (a j) • K.symbol D w a (tensorJets y)

variable (D : Finset (Fin (n+1)))
/-- The value for the words `x` at the vertices. -/
def value (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) :=
  K.symbol D (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))

variable (u : Fin k → Fin (n+1)) (v : Fin (n+1)) (w : Fin m → Fin (n+1))
  (a : Fin k → ι ⊕ κ) (c : Fin m → ι ⊕ κ)
  (x : Fin k → Single (h+r)) (z : Fin m → Single (h+r))
  (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v)

/-- The function of the letters `y` at the vertex `v`. The other letters are fixed. The letters `a`
with the derivatives `x` come before those at `v`, and the letters `c` with the derivatives `z`
after them. -/
def window (y : Fin l → ι ⊕ κ) :=
  (K.symbol D (owners u v w l) (join a y c)).comp
    (fill (tensorJets x) (tensorJets z) l)

include hu hw in
/-- The sum of the derivatives of all letters at `v` gives zero, in the directions which are allowed
at `v`. -/
theorem window_total (y : Fin l → ι ⊕ κ) (j : Fin (h+r))
    (hv : Allowed D h r (v,j)) (U : Jets (Fin l) (h+r)) :
    window K D u v w a c x z y (total j * U) = 0 := by
  have he := fill_total (tensorJets x) (tensorJets z) hu hw 0 j U
  simp only [Lambda.shifted,Pi.zero_apply,map_zero,add_zero] at he
  rw [window,LinearMap.comp_apply,he,K.total_zero _ _ _ _ _ hv]

/-- The value as a function of a word of the bulk at the vertex `v`, which is not on the defect. The
factor `f` depends on the number of the odd letters in the word. -/
def bulkAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (hv : v ∉ D) (f : ℕ → ℂ) :
    JetAction ι (h+r) M where
  act := fun y => f (oddPlaces G.odd y).card •
    window K D u v w a c x z (Sum.inl ∘ y)
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,window_total _ _ _ _ _ _ _ _ _ hu hw _ _
      (fun h => (hv h).elim),smul_zero]

/-- The value as a function of a word on the defect at the vertex `v`. The normal derivatives of a
letter are part of its label. The factor `f` depends on the number of the odd letters in the
word. -/
def defectAction (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (f : ℕ → ℂ) :
    JetAction (Label ι κ r) h M where
  act := fun y => f (oddPlaces (theory G.odd A r).odd y).card •
    (window K D u v w a c x z (Prod.fst ∘ asJet ∘ y)).comp
      (Marked.liftJets h (asJet ∘ y))
  total_zero := by
    intro l y j U
    rw [LinearMap.smul_apply,LinearMap.comp_apply,Marked.lift_total,
      window_total _ _ _ _ _ _ _ _ _ hu hw _ _ (fun _ => j.isLt),smul_zero]

variable (hmono : ∀ l, Monotone (owners u v w l)) (he : K.Exchanges)

include hmono he in
/-- The exchange of two neighbouring letters of the word at `v` gives their Koszul sign. -/
theorem window_swap (y : Fin l → ι ⊕ κ) (Y : Fin l → Single (h+r))
    (i j : Fin l) (hij : i.val+1 = j.val) :
    window K D u v w a c x z (y ∘ Equiv.swap i j) (tensorJets (Y ∘ Equiv.swap i j)) =
      exchange (Sum.elim G.odd A.odd) (y i) (y j) •
        window K D u v w a c x z y (tensorJets Y) := by
  simp only [window,LinearMap.comp_apply,fill_tensor,join_swap]
  rw [he D _ (hmono _) _ _ _ _ (by simp [Lambda.pos,hij,Nat.add_assoc])
    (by simp [owners,join_pos]),join_pos,join_pos]

include hmono he in
/-- As a function of a word of the bulk at `v` the value respects the exchange of letters. -/
theorem bulk_exchange (hv : v ∉ D) (f : ℕ → ℂ) :
    (bulkAction K D u v w a c x z hu hw hv f).Exchanges G.odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,bulkAction,LinearMap.smul_apply,WordSum.swap_card]
  rw [smul_comm (exchange _ _ _)]
  exact congrArg (f (oddPlaces G.odd y).card • ·)
    (window_swap K D u v w a c x z hmono he (Sum.inl ∘ y) Y i j hij)

include hmono he in
/-- As a function of a word on the defect at `v` the value respects the exchange of letters. -/
theorem defect_exchange (f : ℕ → ℂ) :
    (defectAction K D u v w a c x z hu hw f).Exchanges (theory G.odd A r).odd := by
  rintro ⟨l,hl,y,Y⟩ i j hij
  simp only [JetAction.eval,defectAction,LinearMap.smul_apply,WordSum.swap_card,
    LinearMap.comp_apply,Marked.lift_tensor]
  rw [smul_comm (exchange _ _ _)]
  have H := window_swap K D u v w a c x z hmono he (Prod.fst ∘ asJet ∘ y)
    (fun p => MvPolynomial.rename (Fin.castAdd r) (Y p) * Marked.normalMonomial h (asJet (y p)))
    i j hij
  have eq (b d : Label ι κ r) : exchange (Sum.elim G.odd A.odd) (asJet b).1 (asJet d).1 =
      exchange (theory G.odd A r).odd b d := by
    simp only [Operator.exchange,WordSum.asJet_odd G A]
  rw [show exchange _ ((Prod.fst ∘ asJet ∘ y) i) ((Prod.fst ∘ asJet ∘ y) j) =
    _ from eq (y i) (y j)] at H
  exact congrArg (f (oddPlaces (theory G.odd A r).odd y).card • ·) H

end JetKernel

end HTProof.Pairing.Defect.Intrinsic
end
