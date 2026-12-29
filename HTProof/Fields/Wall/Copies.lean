module

public import HTProof.Fields.IntrinsicScaled
public import HTProof.Fields.Wall.GraphSums
public import HTProof.Universal.Wall.StepAdditivity

/-!
# Sums over graphs for copies of words

Layer F, for statement D13 of `SPEC.md`. Let every word of the family `b'` be a copy of a word of
the family `b`, with its coefficient multiplied by a complex number (`Family.IsCopy`). The value of
a graph may depend on the words at its vertices. Suppose that the value for a tuple `e` of words of
`b` is the sum of the values for all tuples `e'` of copies of the words of `e`, times the numbers
which belong to the copies in `e'`. Then the sums over graphs for `b'` and for `b` agree
(`graphSum_copy`, `mixedSum_copy`). This is the linearity of these sums in the coefficients.

So a factor which a word gives to the value of every graph can be moved to its coefficient, and a
word whose step function is a linear combination of step functions can be replaced by several copies
with these step functions (`IsSplitting`, `IsSplitting.combination`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {n : ℕ}

/-! ### Complex factors of the coefficients -/

theorem TestField.edgePolynomial_smul {odd : ι → Bool} {H T k m : ℕ} (φ : TestField odd H T σ J)
    (a : Fin k → ι) (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (z : ℂ) (r : R) (hk : 0 < k)
    (hg : B.Connected) (P : EdgeJets m (Fin k) H) :
    φ.edgePolynomial a w B (z • r) hk hg P = z • φ.edgePolynomial a w B r hk hg P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, map_add, hp, hq, smul_add]
  | monomial p c =>
    rw [edgePolynomial_monomial, edgePolynomial_monomial, smul_comm z]
    refine congrArg _ ?_
    cases m with
    | zero => exact (smul_zero _).symm
    | succ m => simp only [edgeWord, tmul_smul, Finset.smul_sum, Finsupp.smul_single]

/-- The sum over the connected matchings for the words `x` with the coefficients `c`, whose parities
are `u`. For one word it is the vertex without edges. -/
def wordTuple {H T : ℕ} (F : PairingData ι H T) (φ : TestField F.odd H T σ J) (ℏ : R)
    (w : ℕ → ℂ) : {n : ℕ} → (Fin (n+1) → JetWord ι H) → (Fin (n+1) → ℕ) → (Fin (n+1) → R) →
      Expansion H T σ R
  | 0, x, _, c => w 0 • φ.vertexTerm (c 0) (x 0)
  | _+1, x, u, c => ∑ p, w p.val.card • F.connectedTerm φ ℏ x u c p

theorem wordTuple_smul {H T : ℕ} (F : PairingData ι H T) (φ : TestField F.odd H T σ J) (ℏ : R)
    (w : ℕ → ℂ) (x : Fin (n+1) → JetWord ι H) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (z : Fin (n+1) → ℂ) : wordTuple F φ ℏ w x u (fun v => z v • c v) =
      (∏ v, z v) • wordTuple F φ ℏ w x u c := by
  cases n with
  | zero =>
    have h1 (z : ℂ) (r : R) (x : JetWord ι H) : φ.vertexTerm (z • r) x = z • φ.vertexTerm r x := by
      simp only [TestField.vertexTerm, TestField.vertexWord, tmul_smul, Finset.smul_sum,
        Finsupp.smul_single, smul_comm z]
    rw [wordTuple, wordTuple, h1, smul_comm, Fin.prod_univ_one]
  | succ n =>
    simp only [wordTuple, Finset.smul_sum, smul_comm (∏ v, z v)]
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    unfold connectedTerm
    split
    · rw [matchWeight, collect_smul, mul_smul_comm, φ.edgePolynomial_smul, smul_comm]
      rfl
    · rw [smul_zero]

namespace Defect.Intrinsic

/-- The sum over the connected matchings for the words `x` at vertices of both kinds, where the
vertices in `D` are on the defect. -/
def markedTuple {h t r s : ℕ} (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s))
    (A : PairingData κ h t) (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
    (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) : Mixed h t r s σ R :=
  if hd : D.Nonempty ∧ Dᶜ.Nonempty then ∑ p, term D hd.1 hd.2 G A F χ ℏ x u c p else 0

theorem markedTuple_smul {h t r s : ℕ} (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s))
    (A : PairingData κ h t) (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
    (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) (z : Fin (n+1) → ℂ) : markedTuple D G A F χ ℏ x u (fun v => z v • c v) =
      (∏ v, z v) • markedTuple D G A F χ ℏ x u c := by
  unfold markedTuple
  split
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold term
    split
    · dsimp only
      rw [collect_smul, mul_smul_comm, polynomial_smul, smul_comm]
    · rw [smul_zero]
  · rw [smul_zero]

end Defect.Intrinsic

/-! ### Copies -/

/-- **Copies of words.** The word `k` of the family `b'` is the word `π k` of the family `b`, and
its coefficient is multiplied by the number `z k`. -/
structure Family.IsCopy {ν : Type} {H : ℕ} (b' b : Family ν H R) (π : b'.Index → b.Index)
    (z : b'.Index → ℂ) : Prop where
  word : ∀ k, b'.word k = b.word (π k)
  parity : ∀ k, b'.parity k = b.parity (π k)
  coeff : ∀ k, b'.coeff k = z k • b.coeff (π k)

theorem Family.IsCopy.refl {ν : Type} {H : ℕ} (b : Family ν H R) : b.IsCopy b id fun _ => 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => (one_smul ℂ _).symm⟩

namespace Defect.Intrinsic.Wall

/-- The term of a tuple of words of a family. -/
theorem tupleSum_eq {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J)
    (ℏ : R) (w : ℕ → ℂ) (b : Family ν H R) (e : Fin (n+1) → b.Index) : tupleSum F φ ℏ b w e =
      wordTuple F φ ℏ w (b.word ∘ e) (b.parity ∘ e) (b.coeff ∘ e) := by
  cases n <;> rfl

/-- The term of a tuple of copies is the term of the tuple of the originals, times the numbers of
the copies. -/
theorem tupleSum_copy {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J)
    (ℏ : R) (w : ℕ → ℂ) {b' b : Family ν H R} {π : b'.Index → b.Index} {z : b'.Index → ℂ}
    (hb : b'.IsCopy b π z) (e : Fin (n+1) → b'.Index) :
    tupleSum F φ ℏ b' w e = (∏ v, z (e v)) • tupleSum F φ ℏ b w (π ∘ e) := by
  rw [tupleSum_eq, tupleSum_eq, ← wordTuple_smul,
    show b'.word ∘ e = b.word ∘ π ∘ e from funext fun v => hb.word _,
    show b'.parity ∘ e = b.parity ∘ π ∘ e from funext fun v => hb.parity _,
    show b'.coeff ∘ e = fun v => z (e v) • (b.coeff ∘ π ∘ e) v from funext fun v => hb.coeff _]

variable {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

theorem mixedTuple_marked (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (χ : Orientation)
    (e : Fin (n+1) → b.Index ⊕ y.Index) : Finite.mixedTuple φ ψ ℏ b y χ e =
      markedTuple (marked e) G A (ambientTest G A φ ψ) χ ℏ
        (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
        (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) := rfl

/-- The same for vertices of both kinds. -/
theorem mixedTuple_copy (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (ℏ : R) (χ : Orientation) {b' b : Family ι (h+r) R} {y' y : Family (Label ι κ r) h R}
    {π : b'.Index → b.Index} {z : b'.Index → ℂ} {ρ : y'.Index → y.Index} {z' : y'.Index → ℂ}
    (hb : b'.IsCopy b π z) (hy : y'.IsCopy y ρ z') (e : Fin (n+1) → b'.Index ⊕ y'.Index) :
    Finite.mixedTuple φ ψ ℏ b' y' χ e =
      (∏ v, Sum.elim z z' (e v)) • Finite.mixedTuple φ ψ ℏ b y χ (Sum.map π ρ ∘ e) := by
  have h1 : marked (Sum.map π ρ ∘ e) = marked e := by
    ext v
    simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    cases e v <;> rfl
  have h2 {M : Type} {f' : b'.Index → M} {f : b.Index → M} {g' : y'.Index → M} {g : y.Index → M}
      (hf : ∀ k, f' k = f (π k)) (hg : ∀ k, g' k = g (ρ k)) :
      Sum.elim f' g' ∘ e = Sum.elim f g ∘ Sum.map π ρ ∘ e := funext fun v => by
    simp only [Function.comp_apply]
    cases e v
    exacts [hf _, hg _]
  have h3 : Sum.elim b'.coeff y'.coeff ∘ e = fun v =>
      Sum.elim z z' (e v) • (Sum.elim b.coeff y.coeff ∘ Sum.map π ρ ∘ e) v := funext fun v => by
    simp only [Function.comp_apply]
    cases e v
    exacts [hb.coeff _, hy.coeff _]
  rw [mixedTuple_marked, mixedTuple_marked, h1, h3, markedTuple_smul]
  exact congrArg _ (congrArg₂ (fun x u => markedTuple _ G A _ χ ℏ x u _)
    (h2 (fun k => congrArg (bulkWord κ) (hb.word k)) fun k => congrArg defectWord (hy.word k))
    (h2 hb.parity hy.parity))

/-! ### Sums over the tuples -/

section Sums

variable {K K' : Type} [Fintype K] [Fintype K'] {π : K' → K} {z : K' → ℂ}

/-- The factor of the tuple `e'` of copies in the sum for the tuple `e` of the originals. -/
def copyFactor (π : K' → K) (z : K' → ℂ) (e : Fin n → K) (e' : Fin n → K') : ℂ :=
  if π ∘ e' = e then ∏ v, z (e' v) else 0

/-- If every word has one copy, the sum over the tuples of copies has one term. -/
theorem sum_copyFactor (z : K → ℂ) (e : Fin n → K) (f : (Fin n → K) → ℂ) :
    ∑ e', copyFactor id z e e' * f e' = (∏ v, z (e v)) * f e := by
  refine (Fintype.sum_eq_single e fun e' he => ?_).trans ?_
  · rw [copyFactor, Function.id_comp, ite_eq_right he, zero_mul]
  · rw [copyFactor, Function.id_comp, ite_eq_left rfl]

/-- A sum over the tuples of copies, sorted by the tuples of the originals, for finite sums `x e` of
graphs from the sets `S e`, which are evaluated with the functions `I e` and `I' e'`. -/
theorem sum_copies {D M : Type} [AddCommGroup M] [Module ℂ M] {x' : (Fin n → K') → D →₀ M}
    {x : (Fin n → K) → D →₀ M} (hx' : ∀ e', x' e' = (∏ v, z (e' v)) • x (π ∘ e'))
    {S : (Fin n → K) → Set D} (hx : ∀ e, x e ∈ Finsupp.supported M ℂ (S e))
    {I' : (Fin n → K') → D → ℂ} {I : (Fin n → K) → D → ℂ}
    (hI : ∀ e, ∀ d ∈ S e, I e d = ∑ e', copyFactor π z e e' * I' e' d) :
    ∑ e', Finsupp.lsum ℂ (fun d => I' e' d • (LinearMap.id : M →ₗ[ℂ] M)) (x' e') =
      ∑ e, Finsupp.lsum ℂ (fun d => I e d • (LinearMap.id : M →ₗ[ℂ] M)) (x e) := by
  have h1 (e) : Finsupp.lsum ℂ (fun d => I e d • (LinearMap.id : M →ₗ[ℂ] M)) (x e) =
      ∑ e', copyFactor π z e e' •
        Finsupp.lsum ℂ (fun d => I' e' d • (LinearMap.id : M →ₗ[ℂ] M)) (x e) := by
    refine (sum_supported (hx e) (hI e)).trans ?_
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e' _ => (Finset.smul_sum).symm
  simp only [hx', map_smul, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  refine Eq.trans ?_ (Fintype.sum_eq_single (π ∘ e') fun e he => ?_).symm
  · rw [copyFactor, ite_eq_left rfl]
  · rw [copyFactor, ite_eq_right he.symm, zero_smul]

/-- **The sum over the graphs of a theory for copies of the words.** -/
theorem graphSum_copy {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J)
    (ℏ : R) (w : ℕ → ℂ) {b' b : Family ν H R} {π : b'.Index → b.Index} {z : b'.Index → ℂ}
    (hb : b'.IsCopy b π z) {I : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ}
    {I' : ∀ n : ℕ, (Fin n → b'.Index) → TestIntegral H T → ℂ}
    (hI : ∀ n (e : Fin (n+1) → b.Index) d, d.size = n+1 →
      I (n+1) e d = ∑ e', copyFactor π z e e' * I' (n+1) e' d) (N : ℕ) :
    graphSum F φ ℏ b' I' w N = graphSum F φ ℏ b I w N := by
  rw [graphSum_eq, graphSum_eq]
  exact Finset.sum_congr rfl fun n _ => congrArg _
    (sum_copies (tupleSum_copy F φ ℏ w hb) (tupleSum_supported F φ ℏ b w) (hI n))

/-- **The sum over the graphs with vertices of both kinds for copies of the words.** -/
theorem mixedSum_copy {h t : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R) (χ : Orientation)
    {b' b : Family ι (h+0) R} {y' y : Family (Label ι κ 0) h R} {π : b'.Index → b.Index}
    {z : b'.Index → ℂ} {ρ : y'.Index → y.Index} {z' : y'.Index → ℂ} (hb : b'.IsCopy b π z)
    (hy : y'.IsCopy y ρ z') {I : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ}
    {I' : ∀ n : ℕ, (Fin n → b'.Index ⊕ y'.Index) → Diagram h t 0 1 → ℂ}
    (hI : ∀ n (e : Fin (n+1) → b.Index ⊕ y.Index) d, d.n = n+1 →
      I (n+1) e d = ∑ e', copyFactor (Sum.map π ρ) (Sum.elim z z') e e' * I' (n+1) e' d) (N : ℕ) :
    mixedSum φ ψ ℏ b' y' I' χ N = mixedSum φ ψ ℏ b y I χ N := by
  rw [mixedSum_eq, mixedSum_eq]
  exact Finset.sum_congr rfl fun n _ => congrArg _ (sum_copies (mixedTuple_copy φ ψ ℏ χ hb hy)
    (mixedTuple_supported φ ψ ℏ b y χ) fun e d hd => hI n e d (congrArg Sigma.fst hd))

/-! ### Step functions of the copies -/

/-- The step functions of the vertices for a tuple of indices. -/
def tupleSteps (J : K → Bool → ℂ) (e : Fin n → K) : Steps :=
  fun v => if hv : v < n then J (e ⟨v, hv⟩) else fun _ => 1

omit [Fintype K] in
theorem tupleSteps_product (J : K → Bool → ℂ) (e : Fin n → K) (r : Fin n → Bool) :
    (tupleSteps J e).product r = ∏ v, J (e v) (r v) :=
  Finset.prod_congr rfl fun v _ => by rw [tupleSteps, dite_eq_left v.isLt]

/-- **The step functions of the copies of `a`, times their numbers `z`, add up to the step function
of `a`.** -/
def IsSplitting (π : K' → K) (z : K' → ℂ) (J' : K' → Bool → ℂ) (J : K → Bool → ℂ) : Prop :=
  ∀ a r, J a r = ∑ k, if π k = a then z k * J' k r else 0

theorem IsSplitting.id (z : K → ℂ) (J : K → Bool → ℂ) :
    IsSplitting id z J fun k r => z k * J k r := fun a r => by simp

omit [Fintype K] in
theorem IsSplitting.sum {L L' : Type} [Fintype L] [Fintype L'] {ρ : L' → L} {z' : L' → ℂ}
    {J' : K' → Bool → ℂ} {J : K → Bool → ℂ} {Q' : L' → Bool → ℂ} {Q : L → Bool → ℂ}
    (h1 : IsSplitting π z J' J) (h2 : IsSplitting ρ z' Q' Q) :
    IsSplitting (Sum.map π ρ) (Sum.elim z z') (Sum.elim J' Q') (Sum.elim J Q) := by
  rintro (a | a) r <;> rw [Fintype.sum_sum_type]
  · simpa using h1 a r
  · simpa using h2 a r

omit [Fintype K] in
/-- For a tuple of indices the products of the step functions are linear combinations too. -/
theorem IsSplitting.combination {J' : K' → Bool → ℂ} {J : K → Bool → ℂ}
    (hJ : IsSplitting π z J' J) (e : Fin n → K) :
    IsCombination n (copyFactor π z e) (tupleSteps J') (tupleSteps J e) := by
  intro r
  rw [tupleSteps_product]
  simp only [hJ (e _), Finset.prod_univ_sum, Fintype.piFinset_univ, tupleSteps_product, copyFactor,
    Finset.prod_ite_zero, Finset.prod_mul_distrib, ite_mul, zero_mul, Finset.mem_univ, true_imp_iff,
    funext_iff, Function.comp_apply]

end Sums

end Defect.Intrinsic.Wall
end HTProof.Pairing
end
