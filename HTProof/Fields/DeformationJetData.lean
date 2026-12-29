module

public import HTProof.Analysis.TupleSums
public import HTProof.Fields.SymbolRule
public import HTProof.Fields.PresentedCoupling
public import Mathlib.Algebra.DirectSum.Module

/-!
# Sums over the words of a coupling, before letters are exchanged

Layer F, for statement D8 of `SPEC.md`, section 7. A presentation of a coupling is a finite sum of
words with coefficients. Its data (`Presentation.jetData`) contain for every list of labels of the
letters a polynomial in the derivatives of the letters, modulo total derivatives, with coefficients
in the parameters. The order of the letters is kept.

A `JetAction` is a linear function of words which is zero on total derivatives.

* `JetAction.sum_eq`: the sum of its values over the words of a presentation, with the coefficients,
  depends only on the data of the presentation.
* `JetAction.sum_eq_of_exchange`: if the function has the sign of the parities under the exchange of
  two neighbouring letters (`JetAction.Exchanges`), this sum depends only on the coupling.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator TensorProduct
open scoped Classical DirectSum

variable {ι R M N : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {H T d : ℕ} {P : Parameters R} {G : PairingData ι H T} {x : G.SpaceAt P d}

/-- For every length `k` and every list of `k` labels, a polynomial in the derivatives of the
letters modulo total derivatives, with coefficients in `R`. -/
abbrev JetData (ι R : Type) [Ring R] [Algebra ℂ R] (H : ℕ) :=
  ⨁ k : ℕ, (Fin k → ι) →₀ (JetClass k H ⊗[ℂ] R)

/-- The data of one word `w` with the coefficient `c`. -/
def recordJet (w : JetWord ι H) (c : R) : JetData ι R H :=
  DirectSum.lof ℂ ℕ (fun k => (Fin k → ι) →₀ (JetClass k H ⊗[ℂ] R)) w.len
    (Finsupp.single w.label (jetClass _ _ (tensorJets w.jet) ⊗ₜ[ℂ] c))

/-- **The data of a presentation**, the sum of the data of its words. -/
def Presentation.jetData (B : Presentation G P d x) : JetData ι R H :=
  ∑ i, recordJet (B.word i) (B.coeff i)

/-- **A linear function of words which is zero on total derivatives.** No symmetry under the
exchange of letters is assumed. -/
structure JetAction (ι : Type) (H : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] where
  /-- The value at a list of labels and a polynomial in the derivatives of the letters. -/
  act : ∀ {k : ℕ}, (Fin k → ι) → Jets (Fin k) H →ₗ[ℂ] M
  /-- The value at a total derivative is zero. -/
  total_zero : ∀ {k : ℕ} (a : Fin k → ι) (j : Fin H) (U : Jets (Fin k) H),
    act a (total j * U) = 0

namespace JetAction

variable (F : JetAction ι H M) (K : M →ₗ[ℂ] R →ₗ[ℂ] N)

/-- The value at a word. -/
def eval (w : JetWord ι H) : M := F.act w.label (tensorJets w.jet)

/-- The values as a linear map on the polynomials in the derivatives modulo total derivatives. -/
def onClass {k : ℕ} (a : Fin k → ι) : JetClass k H →ₗ[ℂ] M :=
  ((totals (Fin k) H).restrictScalars ℂ).liftQ (F.act a) (by
    intro U h
    suffices ∀ V, F.act a (U * V) = 0 by
      rw [LinearMap.mem_ker]
      simpa only [mul_one] using this 1
    change U ∈ Submodule.span (Jets (Fin k) H) (Set.range total) at h
    induction h using Submodule.span_induction with
    | mem U h =>
      obtain ⟨j,rfl⟩ := h
      exact F.total_zero a j
    | zero => simp
    | add U V _ _ hu hv =>
      intro W
      rw [add_mul,map_add,hu,hv,zero_add]
    | smul b U _ hu =>
      intro V
      rw [smul_eq_mul,mul_comm b U,mul_assoc]
      exact hu _)

/-- The sum of the values at the data, where `K` multiplies the values with the coefficients. -/
def read : JetData ι R H →ₗ[ℂ] N :=
  DirectSum.toModule ℂ ℕ N (fun _ => Finsupp.lsum ℂ
    (fun a => TensorProduct.lift (K.comp (F.onClass a))))

/-- The value at the data of one word is the value at the word, multiplied with the coefficient. -/
theorem read_record (w : JetWord ι H) (c : R) :
    F.read K (recordJet w c) = K (F.eval w) c := by
  rw [recordJet,read,DirectSum.toModule_lof,Finsupp.lsum_single,TensorProduct.lift.tmul]
  rfl

/-- **The sum over the words depends only on the data of the presentation.** -/
theorem sum_eq {B B' : Presentation G P d x} (hb : B.jetData = B'.jetData) :
    ∑ i, K (F.eval (B.word i)) (B.coeff i) =
    ∑ i, K (F.eval (B'.word i)) (B'.coeff i) := by
  simpa only [Presentation.jetData,map_sum,read_record] using congrArg (F.read K) hb

/-- The values have the sign of the parities under the exchange of two neighbouring letters with
their derivatives. -/
def Exchanges (odd : ι → Bool) : Prop :=
  ∀ (w : JetWord ι H) (i j : Fin w.len), i.val + 1 = j.val →
    F.eval ⟨w.len,w.pos,w.label ∘ Equiv.swap i j,w.jet ∘ Equiv.swap i j⟩ =
      exchange odd (w.label i) (w.label j) • F.eval w

/-- A function with the property `Exchanges` as a `SymbolRule`. So it is defined on the
interactions. -/
def signed (hs : F.Exchanges G.odd) : SymbolRule G.odd H M where
  act := F.act
  total_zero := F.total_zero
  swap := fun {k} a u i j hij =>
    hs ⟨k,Nat.zero_lt_of_lt i.isLt,a,u⟩ i j hij

/-- **The sum over the words depends only on the coupling**, if the function has the sign of the
parities under the exchange of neighbouring letters. -/
theorem sum_eq_of_exchange (hs : F.Exchanges G.odd) (B B' : Presentation G P d x) :
    ∑ i, K (F.eval (B.word i)) (B.coeff i) =
    ∑ i, K (F.eval (B'.word i)) (B'.coeff i) := by
  let L := TensorProduct.lift (K.comp (PairingData.descend (G := G) (F.signed hs)))
  have he (w : JetWord ι H) (c : R) : L (G.wordClass w ⊗ₜ[ℂ] c) = K (F.eval w) c := by
    unfold L
    rw [TensorProduct.lift.tmul,LinearMap.comp_apply,PairingData.descend_word]
    rfl
  unfold PairingData.wordClass at he
  simpa only [PairingData.present,map_sum,he] using
    congrArg L (B.presents.trans B'.presents.symm)

end JetAction
end HTProof.Pairing.Defect
end
