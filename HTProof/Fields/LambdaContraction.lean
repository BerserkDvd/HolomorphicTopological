module

public import HTProof.Fields.QuadraticComposition
public import HTProof.Fields.SpectatorJets

/-!
# The contraction along a graph with momenta at the vertices

Layer F, for statements F1 and F2 of `SPEC.md`, section 4, for inputs with momenta. The contraction
of the letters along a graph `F`, with a momentum `μ v` at every vertex, is `act F T r μ`. Here `r`
assigns the unpaired letters to the vertices.

* `eval_act`: for a connected Laman graph the value of `act F T r μ`, with numbers in place of the
  derivatives, is the integral `I_F` at the momenta `λ_v + μ_v`, where `λ_v` is the sum of the
  derivatives of the unpaired letters at `v`. For all other graphs `act F T r μ` is zero.
* `act_zero`: for zero momenta it is the contraction `applyI`.
* `act_substitution`: derivatives of the unpaired letters can be substituted before or after the
  contraction. For additional letters with fixed momenta this is `act_specialize`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι κ σ : Type} {H T n m k l : ℕ}

variable [Fintype ι]

/-- **The contraction along the graph `F` with the momentum `μ v` at the vertex `v`.** The unpaired
letter `i` is at the vertex `r i`, and `P` is a polynomial in the derivatives of the letters. The
contraction is zero if `F` is not a connected Laman graph. -/
def act (F : Graph n m) (T : ℕ) (r : ι → Fin n) (μ : Fin n → Mom H)
    (P : Jets (Letter m ι) H) : Jets ι H :=
  aeval (images μ) (applyI F T (Sum.elim r id) (includeFree m (Fin n) P))

/-- The contraction is additive in the polynomial. -/
theorem act_add (F : Graph n m) (r : ι → Fin n) (μ : Fin n → Mom H)
    (P Q : Jets (Letter m ι) H) :
    act F T r μ (P + Q) = act F T r μ P + act F T r μ Q := by
  rw [act,act,act,map_add,applyI_add,map_add]

/-- The contraction of `c P`, for a number `c`, is `c` times that of `P`. -/
theorem act_smul (F : Graph n m) (r : ι → Fin n) (μ : Fin n → Mom H)
    (P : Jets (Letter m ι) H) (c : ℂ) :
    act F T r μ (c • P) = c • act F T r μ P := by
  cases n <;> cases m <;> simp only [act,applyI,map_smul,map_zero,smul_zero]
  split <;> simp [map_smul]

variable (F : Graph (n+1) m) (r : ι → Fin (n+1)) (μ : Fin (n+1) → Mom H)

/-- **The value of the contraction** along a connected Laman graph `F` is the integral for this
graph at the momenta which are the sums of the derivatives of the unpaired letters at each vertex
and of its momentum. -/
theorem eval_act (hg : F.Connected) (hl : F.Laman H T)
    (P : Jets (Letter m ι) H) (x : ι × Fin H → ℂ) :
    eval x (act F T r μ P) =
      F.projectiveWeight T (fun v => sources r x v + μ v.castSucc) (substitute m x P) := by
  rw [act,eval_aeval,eval_applyI _ hg hl,← substitute_under,under_includeFree]
  congr 1
  funext v a
  change remainder (Sum.elim r id) (fun j => eval x (images μ j)) v.castSucc a =
    remainder r x v.castSucc a + μ v.castSucc a
  rw [← eval_jetAt,← eval_jetAt,← eval_aeval,images_vertex,map_add,eval_C]

/-- For zero momenta this is the contraction `applyI`. -/
theorem act_zero (P : Jets (Letter m ι) H) :
    act F T r (0 : Fin (n+1) → Mom H) P = applyI F T r P := by
  by_cases hf : F.Connected ∧ F.Laman H T
  · apply MvPolynomial.funext
    intro x
    rw [eval_act _ _ _ hf.1 hf.2,eval_applyI _ hf.1 hf.2]
    simp
  · cases m <;> simp [act,applyI,hf]

variable [Fintype κ]

/-- **The derivatives of the unpaired letters can be substituted before or after the contraction**,
if the substitution changes the derivative at every vertex but the last one by its momentum. -/
theorem act_substitution (r' : κ → Fin (n+1)) (f : κ × Fin H → Jets ι H)
    (h : ∀ v : Fin n, ∀ a, aeval f (jetAt r' v.castSucc a) =
      jetAt r v.castSucc a + MvPolynomial.C (μ v.castSucc a))
    (P : Jets (Letter m κ) H) :
    aeval f (applyI F T r' P) = act F T r μ (aeval (under m f) P) := by
  by_cases hf : F.Connected ∧ F.Laman H T
  · apply MvPolynomial.funext
    intro x
    rw [eval_aeval,eval_applyI _ hf.1 hf.2,eval_act _ _ _ hf.1 hf.2,substitute_under]
    congr 1
    funext v a
    unfold sources
    rw [Pi.add_apply,← eval_jetAt,← eval_jetAt,← eval_aeval,h,map_add,eval_C]
  · cases m <;> simp [act,applyI,hf]

/-- The contraction with an additional letter at every vertex, whose derivatives are then replaced
by the momenta, is the contraction with momenta. -/
theorem act_specialize (P : Jets (Letter m (ι ⊕ Fin (n+1))) H) :
    aeval (images μ) (applyI F T (Sum.elim r id) P) =
      act F T r μ (aeval (under m (images μ)) P) :=
  act_substitution F r μ _ _ (fun v a => images_vertex r μ v.castSucc a) P

end HTProof.Pairing.Lambda
end
