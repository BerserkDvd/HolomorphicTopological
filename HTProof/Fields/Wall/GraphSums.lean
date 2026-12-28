module

public import HTProof.Fields.FiniteCouplingBound
public import HTProof.Fields.Wall.Sums
public import HTProof.Universal.Wall.Quantities

/-!
# Sums over graphs as sums over tuples of words

Layer F, for statement D13 of `SPEC.md`. The sums over graphs of `Sums.lean`, `graphSum` for the
graphs of a theory and `mixedSum` for the graphs with vertices of both kinds, are sums over the
number `n+1` of vertices and over the tuples `e` of the words at the vertices, with the factor
`1/(n+1)!` (`graphSum_eq`, `mixedSum_eq`). The value of a graph may depend on the tuple `e`. In the
term of the tuple `e` occur only graphs with `n+1` vertices, and for vertices of both kinds the
vertices on the wall are those with a word on the wall (`tupleSum_supported`,
`mixedTuple_supported`).

If the values of these graphs converge, so do the sums (`graphSum_limit`, `mixedSum_limit`). Under
the hypotheses of statement D12 on the coefficients the sums do not depend on the bound `N` for the
number of vertices, if it is large enough (`sums_stable`). For this the values of the graphs with a
bulk edge between two vertices on the wall have to be zero.
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- The number of the vertices of a graph with vertices of both kinds, and the set of those on the
defect. -/
def Graph.Defect.Intrinsic.Diagram.sites {h t r s : ℕ} (d : Diagram h t r s) :
    Σ n, Finset (Fin n) := ⟨d.n, d.D⟩

namespace Pairing

open Operator TensorProduct Koszul Operator.PairingData Filter Topology
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]

/-! ### The graphs which occur -/

/-- A sum of graphs depends only on the values of the graphs which occur. -/
theorem sum_supported {D M : Type} [AddCommGroup M] [Module ℂ M] {S : Set D} {x : D →₀ M}
    (hx : x ∈ Finsupp.supported M ℂ S) {f f' : D → ℂ} (h : ∀ d ∈ S, f d = f' d) :
    ∑ d ∈ x.support, f d • x d = ∑ d ∈ x.support, f' d • x d :=
  Finset.sum_congr rfl fun d hd => by rw [h d (hx hd)]

section Supported

variable {n k m : ℕ}

theorem TestField.edgePolynomial_supported {odd : ι → Bool} {H T : ℕ} (φ : TestField odd H T σ J)
    (a : Fin k → ι) (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (r : R) (hk : 0 < k)
    (hg : B.Connected) (P : EdgeJets m (Fin k) H) : φ.edgePolynomial a w B r hk hg P ∈
      Finsupp.supported _ ℂ {d : TestIntegral H T | d.size = n+1} := by
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [edgePolynomial_monomial]
  refine Submodule.smul_mem _ _ ?_
  cases m with
  | zero => exact zero_mem _
  | succ m => exact Submodule.sum_mem _ fun _ _ => Finsupp.single_mem_supported ℂ _ rfl

theorem Defect.Intrinsic.term_supported {h t r s : ℕ} (D : Finset (Fin (n+1))) (hd : D.Nonempty)
    (hu : Dᶜ.Nonempty) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) : term D hd hu G A F χ ℏ x u c p ∈
      Finsupp.supported _ ℂ {d : Diagram h t r s | d.sites = ⟨n+1, D⟩} := by
  have key {m k : ℕ} (a : Fin k → ι ⊕ κ) (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m)
      (hg : B.Connected) (hk : 0 < k) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
      (P : EdgeJets m (Fin k) (h+r)) : polynomial F D hd hu a w b B hg hk E he P ∈
        Finsupp.supported _ ℂ {d : Diagram h t r s | d.sites = ⟨n+1, D⟩} := by
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
    cases m with
    | zero => exact zero_mem _
    | succ m => exact Submodule.sum_mem _ fun _ _ => Finsupp.single_mem_supported ℂ _ rfl
  unfold term
  split
  exacts [Submodule.smul_mem _ _ (key _ _ _ _ _ _ _ _ _), zero_mem _]

end Supported

namespace Defect.Intrinsic.Wall

section Pure

variable {ν : Type} {H T : ℕ} (F : PairingData ν H T) (φ : TestField F.odd H T σ J) (ℏ : R)
  (b : Family ν H R) (w : ℕ → ℂ)

/-- In the term of a tuple of `n+1` words occur only graphs with `n+1` vertices. -/
theorem tupleSum_supported {n : ℕ} (e : Fin (n+1) → b.Index) : tupleSum F φ ℏ b w e ∈
    Finsupp.supported _ ℂ {d : TestIntegral H T | d.size = n+1} := by
  cases n with
  | zero => exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun _ _ => Finsupp.single_mem_supported ℂ _ rfl))
  | succ n =>
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    unfold connectedTerm
    split
    exacts [Submodule.smul_mem _ _ (φ.edgePolynomial_supported _ _ _ _ _ _ _), zero_mem _]

/-- **The sum over the connected graphs of a theory** as a sum over tuples of words. -/
theorem graphSum_eq (I : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ) (N : ℕ) :
    graphSum F φ ℏ b I w N =
      ∑ n ∈ Finset.range (N-2+1), (Nat.factorial (n+1) : ℂ)⁻¹ • ∑ e : Fin (n+1) → b.Index,
        IntegralSum.value (I (n+1) e) (tupleSum F φ ℏ b w e) := by
  rw [Finset.sum_range_succ', graphSum]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) b.Index).symm]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- If the value of a graph does not depend on the words, this is the value of the sum over graphs
`weightedExpansion`. -/
theorem graphSum_const (I : TestIntegral H T → ℂ) (N : ℕ) : graphSum F φ ℏ b (fun _ _ => I) w N =
    IntegralSum.value I (F.weightedExpansion φ ℏ b.word b.parity b.coeff w N) := by
  rw [weightedExpansion, map_add, map_smul, map_sum, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul, map_sum]

/-- **The limit of a sum over graphs**, if the value of every graph converges. -/
theorem graphSum_limit (N : ℕ) {X : Type} {l : Filter X}
    {I : X → ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ}
    {I₀ : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ}
    (hI : ∀ n e d, Tendsto (fun x => I x n e d) l (𝓝 (I₀ n e d))) {W : Type} [AddCommGroup W]
    [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (p : Response σ R →ₗ[ℂ] W) :
    Tendsto (fun x => p (graphSum F φ ℏ b (I x) w N)) l (𝓝 (p (graphSum F φ ℏ b I₀ w N))) := by
  simp only [graphSum_eq, map_smul p, map_sum p]
  exact tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun e _ =>
    IntegralSum.limit _ p (hI _ _)).const_smul _

/-- The sum over the graphs of a theory does not depend on the bound `N` for the number of vertices,
if it is large enough and every word has a small coefficient or only unpaired letters. -/
theorem graphSum_stable {P : Parameters R}
    (hb : ∀ i, b.coeff i ∈ P.ideal ∨ ∀ j, Unpaired F ((b.word i).label j))
    (I : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral H T → ℂ) {N N' : ℕ} (hN : P.bound ≤ N)
    (hN' : N ≤ N') : graphSum F φ ℏ b I w N' = graphSum F φ ℏ b I w N := by
  refine congrArg (_ + ·) (Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hN' 2))
    fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero, smul_zero]
  refine fun e _ => (congrArg _ (Finset.sum_eq_zero fun p _ => ?_)).trans (map_zero _)
  rcases Family.small_or_unpaired F b hb e with hc | ⟨i, hi⟩
  · rw [F.connectedTerm_cutoff φ ℏ _ _ _ P.nil hc (by omega), smul_zero]
  · rw [F.connectedTerm_unpaired hi _ _ ℏ φ (Nat.succ_pos k), smul_zero]

end Pure

section Mixed

variable {h t : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
  (b : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) (χ : Orientation) (N : ℕ)

/-- If all words are of the same kind, there is no graph with vertices of both kinds. -/
theorem mixedTuple_zero {n : ℕ} {e : Fin (n+1) → b.Index ⊕ y.Index}
    (he : (∀ v, (e v).isRight) ∨ ∀ v, (e v).isLeft) : Finite.mixedTuple φ ψ ℏ b y χ e = 0 := by
  refine dite_eq_right fun ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ => ?_
  rcases he with he | he
  · exact Finset.mem_compl.mp hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he w⟩)
  · exact Sum.not_isRight.mpr (he v) (Finset.mem_filter.mp hv).2

/-- In the term of a tuple of words the vertices on the wall are those with a word on the wall. -/
theorem mixedTuple_supported {n : ℕ} (e : Fin (n+1) → b.Index ⊕ y.Index) :
    Finite.mixedTuple φ ψ ℏ b y χ e ∈
      Finsupp.supported _ ℂ {d : Diagram h t 0 1 | d.sites = ⟨n+1, marked e⟩} := by
  unfold Finite.mixedTuple
  split
  exacts [Submodule.sum_mem _ fun _ _ => term_supported _ _ _ _ _ _ _ _ _ _ _ _, zero_mem _]

/-- **The sum over the graphs with vertices of both kinds** as a sum over tuples of words. One word
does not contribute, because one vertex is not of both kinds. -/
theorem mixedSum_eq (I : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ) :
    mixedSum φ ψ ℏ b y I χ N = ∑ n ∈ Finset.range (N-2+1), (Nat.factorial (n+1) : ℂ)⁻¹ •
      ∑ e : Fin (n+1) → b.Index ⊕ y.Index,
        Series.eval (I (n+1) e) (Finite.mixedTuple φ ψ ℏ b y χ e) := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero (s := Finset.univ), smul_zero, add_zero]
  · rfl
  refine fun e _ => (congrArg _ (mixedTuple_zero φ ψ ℏ b y χ ?_)).trans (map_zero _)
  rcases h1 : e 0 with i | i
  · exact .inr fun v => by rw [Subsingleton.elim (α := Fin 1) v 0, h1]; rfl
  · exact .inl fun v => by rw [Subsingleton.elim (α := Fin 1) v 0, h1]; rfl

/-- If the value of a graph does not depend on the words, this is the value of the sum over graphs
`Finite.mixedSum`. -/
theorem mixedSum_const (I : Diagram h t 0 1 → ℂ) :
    mixedSum φ ψ ℏ b y (fun _ _ => I) χ N = Series.eval I (Finite.mixedSum φ ψ ℏ b y χ N) := by
  simp only [mixedSum, Finite.mixedSum, Finite.mixedOrder, map_smul, map_sum]

/-- **The limit of a sum over graphs with vertices of both kinds**, if the values of the graphs
which occur converge. -/
theorem mixedSum_limit {X : Type} {l : Filter X}
    {I : X → ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ}
    {I₀ : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ}
    (hI : ∀ n (e : Fin (n+1) → b.Index ⊕ y.Index) d, d.sites = ⟨n+1, marked e⟩ →
      Tendsto (fun x => I x (n+1) e d) l (𝓝 (I₀ (n+1) e d))) {W : Type} [AddCommGroup W]
    [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (p : Response σ R →ₗ[ℂ] W) :
    Tendsto (fun x => p (mixedSum φ ψ ℏ b y (I x) χ N)) l
      (𝓝 (p (mixedSum φ ψ ℏ b y I₀ χ N))) := by
  have he (f : Diagram h t 0 1 → ℂ) (x : Series h t 0 1 (Response σ R)) :
      Series.eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [mixedSum, he, map_smul p, map_sum p]
  exact tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun e _ => tendsto_finsetSum _
    fun d hd => (hI _ e d (mixedTuple_supported φ ψ ℏ b y χ e hd)).smul
      tendsto_const_nhds).const_smul _

/-- **The sums over graphs do not depend on the bound `N`** for the number of vertices, if it is
large enough and the values are zero for the graphs with a bulk edge between two vertices on the
wall. -/
theorem sums_stable {b y} {P : Parameters R} (hb : b.Small P) (hy : SmallOnDefect P y) {N N' : ℕ}
    (hN : Finite.vertexBound P b ≤ N) (hN' : N ≤ N')
    (I₁ : ∀ n : ℕ, (Fin n → b.Index) → TestIntegral (h+0) (t+1) → ℂ)
    (I₂ : ∀ n : ℕ, (Fin n → y.Index) → TestIntegral h t → ℂ)
    {I₃ : ∀ n : ℕ, (Fin n → b.Index ⊕ y.Index) → Diagram h t 0 1 → ℂ}
    (hI : ∀ n e d, d.E ≠ d.G.edgeSet d.D → I₃ n e d = 0) (w₁ w₂ : ℕ → ℂ) :
    graphSum G φ ℏ b I₁ w₁ N' + graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y I₂ w₂ N' +
        mixedSum φ ψ ℏ b y I₃ χ N' =
      graphSum G φ ℏ b I₁ w₁ N + graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y I₂ w₂ N +
        mixedSum φ ψ ℏ b y I₃ χ N := by
  rw [graphSum_stable G φ ℏ b w₁ (P := P) (fun i => .inl (hb i)) I₁ (Finite.bound_le.trans hN) hN',
    graphSum_stable (theory G.odd A 0) (test G.odd A φ ψ) ℏ y w₂ (P := P)
      (Finite.unpaired_of_small hy) I₂ (Finite.bound_le.trans hN) hN']
  refine congrArg (_ + ·) (Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hN' 2))
    fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero, smul_zero]
  exact fun e _ => Finite.eval_mixedTuple φ ψ ℏ χ hb hy e (by omega) (hI _ e)

end Mixed

end Defect.Intrinsic.Wall
end Pairing
end HTProof
end
