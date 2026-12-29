module

public import HTProof.Fields.Interactions
public import HTProof.Fields.LambdaContraction
public import HTProof.Fields.SlotTransport
public import HTProof.Fields.WickWeights

/-!
# The contribution of a matching to a bracket with momenta

Layer F, for statements F1 and F2 of `SPEC.md`, section 4, for inputs with momenta. Every input
`O_v` of the bracket has a holomorphic momentum `μ v`.

* `term` is the contribution of one matching of the letters: the contraction with the integral of
  its graph at these momenta, times the Wick factor and the power of the loop parameter.
* `act_extend`, `act_along`: the contraction does not depend on the names of the letters and edges,
  and unpaired letters can be added at the last vertex.
* `Classes odd ν` is the space of the operators without constants modulo the images of the
  `∂_a + ν_a`. For `ν = 0` these are the operators modulo total
  derivatives (`opTotals_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {H T n l : ℕ}
variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

/-- The derivative `∂_a + ν_a` with the momentum `ν`. -/
def deriv (d : Derivatives H A) (ν : Mom H) (a : Fin H) : A →ₗ[ℂ] A :=
  d.D a + ν a • LinearMap.id

variable {w : Fin l → Fin (n+1)} (p : Matching w) (μ : Fin (n+1) → Mom H)

/-- The contraction of the letters of the matching `p` with the momenta `μ`, for a polynomial in the
derivatives of all letters. -/
def wickJet (T : ℕ) : Jets (Fin l) H →ₗ[ℂ] Jets (Fin (unused p).card) H where
  toFun P := act (graph p) T (freeOwner p) μ (arrange p P)
  map_add' P Q := by rw [map_add,act_add]
  map_smul' c P := by rw [map_smul,act_smul,RingHom.id_apply]

variable (s : Finset (Fin l)) (η : Edge l → ℂ) (L : Letters d l) (hbar : A)

/-- **The contribution of the matching `p`** to a bracket with the momenta `μ`: the contraction,
applied to the unpaired letters, times the Wick factor, the sign `diagonal` and `ħ^b` for the number
`b` of loops. The set `s` contains the odd letters, and `η` is the pairing. -/
def term (T : ℕ) : Jets (Fin l) H →ₗ[ℂ] A :=
  (LinearMap.mulLeft ℂ (hbar ^ loops (n+1) p.val.card)).comp
    ((diagonal (H+T) (n+1) * wickFactor s η p) • ((freeLetters p L).realize.comp (wickJet p μ T)))

/-- The contribution `term` of a matching at the polynomial `P`, written out. -/
theorem term_apply (P : Jets (Fin l) H) :
    term p μ s η L hbar T P =
      hbar ^ loops (n+1) p.val.card * ((diagonal (H+T) (n+1) * wickFactor s η p) •
        (freeLetters p L).realize (act (graph p) T (freeOwner p) μ (arrange p P))) := rfl

end HTProof.Pairing.Lambda

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι κ : Type} {H T n m m' : ℕ}

/-- The contraction for a graph with new names of its edges, and with more unpaired letters at the
last vertex. The derivatives of these letters do not enter. -/
theorem act_extend (μ : Fin (n+1) → Mom H) [Fintype ι] [Fintype κ] (F : Graph (n+1) m) (G : Graph (n+1) m')
    (r : ι → Fin (n+1)) (s : κ → Fin (n+1)) (e : m = m') (f : ι ↪ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = F.src i) (ht : ∀ i, G.tgt (Fin.cast e i) = F.tgt i)
    (hf : ∀ i, s (f i) = r i) (hoff : ∀ i, i ∉ Set.range f → s i = Fin.last n)
    (T : ℕ) (P : Jets (Letter m ι) H) :
    act G T s μ (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (act F T r μ P) := by
  subst m'
  have h : G = F := by
    have h₁ : G.src = F.src := funext hs
    have h₂ : G.tgt = F.tgt := funext ht
    cases G
    simp only at h₁ h₂
    subst_vars
    rfl
  subst G
  cases m with
  | zero => simp [act,applyI]
  | succ m =>
    by_cases hg : F.Connected ∧ F.Laman H T
    · apply MvPolynomial.funext
      intro x
      have hr (v : Fin n) : remainder s x v.castSucc =
          remainder r (x ∘ Prod.map f id) v.castSucc := by
        funext a
        unfold remainder
        symm
        refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
        · intro i hi
          rw [hoff _ hi,ite_eq_right (Fin.castSucc_lt_last v).ne.symm]
        · intro i
          rw [hf]
          rfl
      have hp : substitute _ x (rename (Prod.map (along rfl f) id) P) =
          substitute _ (x ∘ Prod.map f id) P := by
        induction P using MvPolynomial.induction_on with
        | C c => simp [substitute]
        | add P Q h h' => rw [map_add, map_add, map_add, h, h']
        | mul_X P i h =>
          rw [map_mul, map_mul, map_mul, h]
          rcases i with ⟨e|e|i,a⟩ <;> simp [substitute, along]
      rw [eval_rename, eval_act _ _ _ hg.1 hg.2, eval_act _ _ _ hg.1 hg.2, hp]
      simp only [sources,hr]
    · simp [act,applyI,hg]

/-- The contraction is compatible with new names of the letters and of the edges. -/
theorem act_along (μ : Fin (n+1) → Mom H) [Fintype ι] [Fintype κ] (F : Graph (n+1) m) (G : Graph (n+1) m')
    (r : ι → Fin (n+1)) (s : κ → Fin (n+1)) (e : m = m') (f : ι ≃ κ)
    (hs : ∀ i, G.src (Fin.cast e i) = F.src i) (ht : ∀ i, G.tgt (Fin.cast e i) = F.tgt i)
    (hf : ∀ i, s (f i) = r i) (T : ℕ) (P : Jets (Letter m ι) H) :
    act G T s μ (rename (Prod.map (along e f) id) P) =
      rename (Prod.map f id) (act F T r μ P) :=
  act_extend μ F G r s e f.toEmbedding hs ht hf
    (fun i hi => (hi (f.surjective i)).elim) T P

end HTProof.Pairing.Lambda

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι : Type} {H : ℕ}

open Operator

/-- The derivative `∂_a + ν_a` on the operators without constants. -/
def opD (odd : ι → Bool) (ν : Mom H) (a : Fin H) : Op odd H →ₗ[ℂ] Op odd H :=
  partialOp odd a + ν a • LinearMap.id

/-- The sum of the images of the derivatives `∂_a + ν_a`. -/
def opTotals (odd : ι → Bool) (ν : Mom H) : Submodule ℂ (Op odd H) :=
  ⨆ a, LinearMap.range (opD odd ν a)

/-- **The operators without constants modulo the images of the `∂_a + ν_a`**: the classes of
`O e^(ν·x)` modulo total derivatives. -/
abbrev Classes (odd : ι → Bool) (ν : Mom H) := Op odd H ⧸ opTotals odd ν

end HTProof.Pairing.Lambda

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι : Type} {H : ℕ}

open Operator

/-- For the momentum zero the space `opTotals` consists of the total derivatives. -/
theorem opTotals_zero (odd : ι → Bool) : opTotals odd (0 : Mom H) = totalsOp odd H := by
  simp [opTotals,opD,totalsOp]

end HTProof.Pairing.Lambda

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι : Type} {H : ℕ}

open Operator Koszul

/-- The identity between the spaces of classes for two equal momenta. -/
def changeMom (odd : ι → Bool) {ν ν' : Mom H} (e : ν = ν') :
    Classes odd ν →ₗ[ℂ] Classes odd ν' :=
  (opTotals odd ν).mapQ (opTotals odd ν') LinearMap.id (by subst ν'; exact le_rfl)

end HTProof.Pairing.Lambda

end
