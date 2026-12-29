module

public import HTProof.Fields.ConnectedNatural
public import HTProof.Fields.DefectNatural
public import HTProof.Fields.IntrinsicWickExistence
public import HTProof.Fields.WordFamilySums

/-!
# The effective action and the vector field under a change of parameters

Layer D, for statement D8 of `SPEC.md`, section 7 (its part D1, that the vector field squares to
zero). A morphism `f` of parameter algebras from `P` to `Q` (`Quantum.Change`) is a homomorphism of
algebras which commutes with the parities, maps `ħ` to `ħ` and maps the ideal of `P` into the ideal
of `Q`. It maps the couplings over `P` to couplings over `Q` (`Quantum.transport`). For a bulk
theory with a linear defect, with the signs of Wick's theorem as in `IntrinsicWickExistence.lean`,
this file proves that

* the effective action of the transported couplings at a scale `L > 0` is the image of the effective
  action (`coupledAction_natural`);
* both components of the vector field at the transported couplings are the images of the components
  at the couplings (`bulkEta_natural`, `defectEta_natural`).

No equation on the couplings is assumed, and no sign or factor enters.

The proof compares the sums over graphs. Let a coupling be presented by words in the letters with
coefficients in the parameter algebra. The transported coupling is presented by the same words with
the images of the coefficients (`Presentation.transport`). In the term of a matching the parameter
algebra occurs only in one factor. It is `ħ^b`, where `b` is the number of loops, times the product
of the coefficients in the order of the vertices, with the sign for moving them to the right of the
words. The morphism maps this factor to the one of the transported couplings. The integral, the sign
and the numerical factor of the graph are the same. So the sums agree term by term, for every
function on the graphs in place of the integrals (`weightedExpansion_natural`, `Finite.pureSum_map`,
`Finite.mixedSum_map`). This holds for all families of words, with coefficients which need not be
small, and for all homomorphisms of the algebras of coefficients (`Finite.action_map`,
`Finite.anomaly_map`, `Finite.eta_map`). It is used also for statement D12.

The sums run over the graphs with fewer than `n` vertices, where the `n`-th power of the ideal is
zero. They do not depend on `n`, so one can take the same `n` for `P` and `Q`. In the vector field
the graphs with one kind of vertices have the loop parameter `loopSign` times `ħ`. The argument is
the same for them, because a homomorphism is linear over `ℂ` (`eta_withLoop_natural`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData Koszul
open Quantum (Change transport)
open scoped Classical

section General

variable {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {P : Parameters R}
  {Q : Parameters S}

/-- The presentation of the transported coupling by the same words and the images of the
coefficients. -/
abbrev Defect.Presentation.transport {ν : Type} {H T d : ℕ} {F : PairingData ν H T}
    {x : F.SpaceAt P d} (X : Defect.Presentation F P d x) (f : Change P Q) :
    Defect.Presentation F Q d (F.mapCoupling P Q f.alg f.ideal f.graded x) :=
  X.map f.alg f.ideal f.graded

namespace Operator.PairingData

variable {ν σ J β : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype β] {H T : ℕ}
  (F : PairingData ν H T) (φ : TestField F.odd H T σ J)

/-- The connected expansion with a weight for each number of edges commutes with homomorphisms of
the algebra of coefficients, for every function `I` on the graphs. -/
theorem weightedExpansion_natural (I : TestIntegral H T → ℂ) (u : R →ₐ[ℂ] S) (a : R)
    (X : β → JetWord ν H) (v : β → ℕ) (c : β → R) (s : ℕ → ℂ) (b : ℕ) :
    u.toLinearMap.lTensor _ (IntegralSum.value I (F.weightedExpansion φ a X v c s b)) =
      IntegralSum.value I (F.weightedExpansion φ (u a) X v (u ∘ c) s b) := by
  simp only [weightedExpansion, map_add, map_sum, map_smul, TestField.vertexTerm,
    TestField.vertexWord, IntegralSum.value_single, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, Function.comp_apply, F.connectedTerm_natural φ I u]
  rfl

variable (hF : F.fields.Compatible) (hd : 0 < H+T) (f : Change P Q) (x : F.SpaceAt P (H+T))

/-- Eta commutes with morphisms of parameter algebras, also if the loop parameters of both are
multiplied by the same number. -/
theorem eta_withLoop_natural (z : ℂ) :
    f.alg.toLinearMap.lTensor _ (F.eta hd hF (P.withLoop z) x).val =
      (F.eta hd hF (Q.withLoop z) (transport F f x : F.SpaceAt Q (H+T))).val :=
  congrArg Subtype.val (F.eta_natural hd hF (P.withLoop z) (Q.withLoop z) f.alg f.ideal f.graded
    ((map_smul f.alg z P.hbar).trans (congrArg (z • ·) f.hbar)) x)

end Operator.PairingData

end General

namespace Defect.Intrinsic

open Graph.Defect.Intrinsic (Diagram Series)

variable {ι κ σ J R S : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  [Ring S] [Algebra ℂ S] {h t r s : ℕ} {P : Parameters R} {Q : Parameters S}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

section Mixed

variable {k n m : ℕ} (I : Diagram h t r s → ℂ)

/-- The term of a graph depends on the parameter algebra only through its coefficient. -/
theorem edgeWord_natural (u : R →ₐ[ℂ] S) {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (q : List (Fin m × Fin (h+r)))
    (l : List (Fin k × Fin (h+r))) :
    u.toLinearMap.lTensor _ (Series.eval I (edgeWord φ D hd hu a w b B hg hk E he q l)) =
      Series.eval I (edgeWord φ D hd hu a w (u b) B hg hk E he q l) := by
  cases m with
  | zero => simp [edgeWord]
  | succ m => simp [edgeWord, Series.eval]

/-- The term of a matching depends on the parameter algebra only through its coefficient. -/
theorem term_natural (u : R →ₐ[ℂ] S) (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (a : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (v : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    u.toLinearMap.lTensor _ (Series.eval I (term D hd hu G A φ χ a x v c p)) =
      Series.eval I (term D hd hu G A φ χ (u a) x v (u ∘ c) p) := by
  unfold term
  split
  · simp only [polynomial, map_smul, map_sum, edgeWord_natural, map_mul, map_pow, collect_map]
  · simp only [map_zero]

/-- The contribution of a matching to the vector field depends on the parameter algebra only through
its coefficient. -/
theorem etaTerm_natural (u : R →ₐ[ℂ] S) (D : Finset (Fin (n+1))) (hd : D.Nonempty)
    (hu : Dᶜ.Nonempty) (hc : 0 < r+s) (χ : Orientation) (a : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (v : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) :
    u.toLinearMap.lTensor _ (etaTerm D hd hu hc G A χ a x v c p) =
      etaTerm D hd hu hc G A χ (u a) x v (u ∘ c) p := by
  unfold etaTerm
  split
  · dsimp only
    rw [map_smul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_mul, map_pow, collect_map]
  · rw [map_zero]

end Mixed

namespace Finite

variable {n : ℕ} (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (u : R →ₐ[ℂ] S)

omit [Ring S] [Algebra ℂ S] [Ring R] [Algebra ℂ R] in
/-- The images of the coefficients of a tuple of words. -/
theorem map_coeff (u : R → S) (e : Fin n → b.Index ⊕ y.Index) :
    u ∘ Sum.elim b.coeff y.coeff ∘ e = Sum.elim (b.map u).coeff (y.map u).coeff ∘ e :=
  congrArg (· ∘ e) (Sum.comp_elim u b.coeff y.coeff)

/-- The term of a tuple of words commutes with homomorphisms of the coefficients, for every function
`I` on the graphs. -/
theorem mixedTuple_map (χ : Orientation) (I : Diagram h t r s → ℂ)
    (e : Fin (n+1) → b.Index ⊕ y.Index) :
    u.toLinearMap.lTensor _ (Series.eval I (mixedTuple φ ψ ℏ b y χ e)) =
      Series.eval I (mixedTuple φ ψ (u ℏ) (b.map u) (y.map u) χ e) := by
  simp only [mixedTuple, apply_dite (Series.eval I), apply_dite (u.toLinearMap.lTensor _), map_sum,
    map_zero, term_natural, map_coeff]
  rfl

/-- The contribution of a tuple of words to the vector field commutes with homomorphisms of the
coefficients. -/
theorem etaTuple_map (χ : Orientation) (hc : 0 < r+s) (e : Fin (n+1) → b.Index ⊕ y.Index) :
    u.toLinearMap.lTensor _ (etaTuple (G := G) (A := A) ℏ b y χ hc e) =
      etaTuple (G := G) (A := A) (u ℏ) (b.map u) (y.map u) χ hc e := by
  simp only [etaTuple, apply_dite (u.toLinearMap.lTensor _), map_sum, map_zero, etaTerm_natural,
    map_coeff]
  rfl

/-- The sum over the graphs with one kind of vertices commutes with homomorphisms of the
coefficients, for every function `I` on the graphs. -/
theorem pureSum_map (I : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (w : ℕ → ℕ → ℂ) (N : ℕ) :
    u.toLinearMap.lTensor _ (pureSum φ ψ ℏ b y I w N) =
      pureSum φ ψ (u ℏ) (b.map u) (y.map u) I w N := by
  simp only [pureSum, map_add, weightedExpansion_natural]
  rfl

/-- The sum over the graphs with both kinds of vertices commutes with homomorphisms of the
coefficients, for every function `I` on the graphs. -/
theorem mixedSum_map (χ : Orientation) (I : Diagram h t r s → ℂ) (N : ℕ) :
    u.toLinearMap.lTensor _ (Series.eval I (mixedSum φ ψ ℏ b y χ N)) =
      Series.eval I (mixedSum φ ψ (u ℏ) (b.map u) (y.map u) χ N) := by
  simp only [mixedSum, mixedOrder, map_sum, map_smul, mixedTuple_map]
  rfl

/-- **The action commutes with homomorphisms of the coefficients.** -/
theorem action_map (N : ℕ) (L : ℝ) : u.toLinearMap.lTensor _ (action φ ψ ℏ b y N L) =
    action φ ψ (u ℏ) (b.map u) (y.map u) N L := by
  rw [action, map_add, pureSum_map]
  exact congrArg _ (mixedSum_map φ ψ ℏ b y u _ _ N)

/-- **The anomaly commutes with homomorphisms of the coefficients.** -/
theorem anomaly_map (N : ℕ) (L : ℝ) : u.toLinearMap.lTensor _ (anomaly φ ψ ℏ b y N L) =
    anomaly φ ψ (u ℏ) (b.map u) (y.map u) N L := by
  rw [anomaly, map_add, pureSum_map]
  exact congrArg _ (mixedSum_map φ ψ ℏ b y u _ _ N)

/-- **The vector field commutes with homomorphisms of the coefficients.** -/
theorem eta_map (hd : 0 < h+t) (hc : 0 < r+s) (N : ℕ) :
    u.toLinearMap.lTensor _ (eta (G := G) (A := A) ℏ b y hd hc N) =
      eta (G := G) (A := A) (u ℏ) (b.map u) (y.map u) hd hc N := by
  simp only [eta, map_add, map_sum, map_smul, finiteEta_map, etaTuple_map]
  rfl

end Finite

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (f : Change P Q)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)

/-- **The effective action commutes with morphisms of parameter algebras.** -/
theorem coupledAction_natural {L : ℝ} (hL : 0 < L) :
    f.alg.toLinearMap.lTensor _ (coupledAction hG hA hd hc φ ψ g δ L) =
      coupledAction (P := Q) hG hA hd hc φ ψ (transport G f g)
        (transport (theory G.odd A r) f δ) L := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  have h1 := Finite.action_map φ ψ P.hbar (.ofPresentation B) (.ofPresentation Y) f.alg
    (max P.bound Q.bound) L
  rw [f.hbar, Finite.action_presentation φ ψ B Y hG hA hd hc (le_max_left _ _) hL] at h1
  rw [coupledAction_eq hG hA hd hc B Y φ ψ hL, h1]
  exact (Finite.action_presentation φ ψ (B.transport f) (Y.transport f) hG hA hd hc
    (le_max_right _ _) hL).trans
      (coupledAction_eq hG hA hd hc (B.transport f) (Y.transport f) φ ψ hL).symm

/-- **The first component of the vector field commutes with morphisms of parameter algebras.** -/
theorem bulkEta_natural : f.alg.toLinearMap.lTensor _ (bulkEta hG (dim_pos hc) g).val =
    (bulkEta hG (dim_pos hc) (transport G f g)).val :=
  G.eta_withLoop_natural hG (dim_pos hc) f g _

/-- **The second component of the vector field commutes with morphisms of parameter algebras.** -/
theorem defectEta_natural : f.alg.toLinearMap.lTensor _ (defectEta hA hd hc g δ).val =
    (defectEta (P := Q) hA hd hc (transport G f g) (transport (theory G.odd A r) f δ)).val := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  have h1 := Finite.eta_map (G := G) (A := A) P.hbar (.ofPresentation B) (.ofPresentation Y) f.alg
    hd hc (max P.bound Q.bound)
  rw [f.hbar, Finite.eta_presentation B Y hA hd hc (le_max_left _ _)] at h1
  rw [defectEta_eq hA hd hc B Y, h1]
  exact (Finite.eta_presentation (B.transport f) (Y.transport f) hA hd hc (le_max_right _ _)).trans
    (congrArg Subtype.val (defectEta_eq hA hd hc (B.transport f) (Y.transport f)).symm)

end Defect.Intrinsic
end HTProof.Pairing
end
