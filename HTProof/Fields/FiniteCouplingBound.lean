module

public import HTProof.Fields.FiniteCoupling
public import HTProof.Fields.IdealRules
public import HTProof.Fields.PinnedCouplings
public import HTProof.Fields.UnpairedWords
public import HTProof.Fields.VertexCount
public import HTProof.Fields.WordFamilySums

/-!
# The sums over graphs are finite

Layer F, for statement D12 of `SPEC.md`, section 7. Let the words of the bulk theory have
coefficients in the nilpotent ideal of the parameters, and let every word on the defect have a
coefficient in the ideal or only letters of the bulk fields. Then the action, the anomaly and the
vector field do not depend on the bound `N` for the number of vertices, if `N` is at least
`Finite.vertexBound` (`Finite.action_stable`, `Finite.anomaly_stable`, `Finite.eta_stable`). The
vector field on the coupling of the defect has coefficients in the ideal (`Finite.eta_mem`).

For the proof consider a graph with bulk and defect vertices. If it has a bulk edge between two
defect vertices, it gives zero, because the propagator of the bulk fields between two points of the
defect is zero (`Diagram.value_zero`, `outputSymbol_zero`). In all other graphs the number of
vertices with a coefficient in the ideal is bounded from below (`card_le_small`). So the product of
the coefficients is zero if there are many vertices (`collect_zero`). In a graph with defect
vertices only, the letters of the bulk fields are unpaired (`unpaired_bulk`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Graph Operator.PairingData
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s n : ℕ} {P : Parameters R}

section Term

variable {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
  {x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} (u : Fin (n+1) → ℕ) {c : Fin (n+1) → R}
  (p : Matching (JetWord.owner x)) {M : ℕ}
  (hc : ∀ v, c v ∈ P.ideal ∨ v ∈ D ∧ ∀ j, ((x v).label j).isLeft) (hM : ∀ v ∉ D, (x v).len ≤ M)
  (hn : P.bound * (1+M) ≤ n+1)

/-- A graph with a bulk edge between two defect vertices has the value zero, if `f` is zero on all
diagrams of this kind. -/
theorem eval_polynomial_zero {k m : ℕ} (w : Fin k → Fin (n+1)) (B : Graph (n+1) m)
    (hg : B.Connected) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (Q : EdgeJets m (Fin k) (h+r))
    {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι) (b : R) (hk : 0 < k)
    {f : Diagram h t r s → ℂ} (hf : ∀ d, d.E ≠ d.G.edgeSet d.D → f d = 0) (hE : E ≠ B.edgeSet D) :
    Series.eval f (polynomial φ D hd hu a w b B hg hk E he Q) = 0 := by
  rw [polynomial, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  cases m with
  | zero => exact (congrArg _ (map_zero _)).trans (smul_zero _)
  | succ m =>
    rw [edgeWord, map_sum, Finset.sum_eq_zero, smul_zero]
    intro j _
    rw [Series.eval, Finsupp.lsum_single, hf _ hE, zero_smul, LinearMap.zero_apply]

include hu hc hM hn

/-- **The product of the coefficients is zero** for a connected mixed graph with at least
`P.bound * (1+M)` vertices, if all its edges between two defect vertices are edges of the defect.
Here every coefficient is in the ideal of the parameters, or its word is on the defect and contains
only letters of the bulk. The words at the bulk vertices have at most `M` letters. -/
theorem collect_zero (hg : (graph p).Connected)
    (hp : colors D (JetWord.owner x) (JetWord.labels x) p = (graph p).edgeSet D)
    (f : Fin (n+1) → ℕ) : collect f u c Finset.univ = 0 := by
  have h1 := card_le_small p hg hu hp (S := Finset.univ.filter fun v => c v ∈ P.ideal)
    (fun v hv => (hc v).resolve_left fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hM
  exact Ideal.mem_bot.mp (P.nil ▸ collect_mem_pow f u c
    (Nat.le_of_mul_le_mul_right (hn.trans h1) (by omega)))

/-- **A mixed graph with many vertices has the value zero**, if the words and the coefficients are
as in `collect_zero` and `f` is zero on all diagrams with a bulk edge between two defect vertices.
-/
theorem eval_term_zero {f : Diagram h t r s → ℂ} (hf : ∀ d, d.E ≠ d.G.edgeSet d.D → f d = 0) :
    Series.eval f (term D hd hu G A F χ ℏ x u c p) = 0 := by
  unfold term
  split
  · rename_i hp
    dsimp only
    by_cases h1 : colors D (JetWord.owner x) (JetWord.labels x) p = (graph p).edgeSet D
    · simp only [collect_zero hu u p hc hM hn hp.1 h1, mul_zero, polynomial, edgeWord_zero,
        smul_zero, Finset.sum_const_zero, map_zero]
    · rw [map_smul, eval_polynomial_zero _ _ _ _ _ _ _ _ _ _ _ _ hf h1, smul_zero]
  · exact map_zero _

/-- **A mixed graph with many vertices does not contribute to the vector field**, if the words and
the coefficients are as in `collect_zero`. -/
theorem etaTerm_zero (hr : 0 < r+s) : etaTerm D hd hu hr G A χ ℏ x u c p = 0 := by
  unfold etaTerm
  split
  · rename_i hp
    dsimp only
    by_cases h1 : colors D (JetWord.owner x) (JetWord.labels x) p = (graph p).edgeSet D
    · rw [collect_zero hu u p hc hM hn hp.1 h1, mul_zero, tmul_zero, smul_zero]
    · rw [outputSymbol_zero hr _ _ _ _ _ _ _ _ _ fun hl => h1 hl.2.1, map_zero, zero_tmul,
        smul_zero]
  · rfl

end Term

namespace Finite

/-- **A number of vertices beyond which no graph contributes.** If a graph with at least two
vertices contributes, fewer than `P.bound` of its vertices have small coefficients. The other
vertices have only letters of the bulk fields, and each of them is joined to a letter at one of the
bulk vertices. -/
def vertexBound (P : Parameters R) (b : Family ι (h+r) R) : ℕ :=
  P.bound * (1 + Finset.univ.sup fun i => (b.word i).len) + 2

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R} (χ : Orientation)

/-- The bound `vertexBound` is at least the exponent for which the power of the ideal is zero. -/
theorem bound_le : P.bound ≤ vertexBound P b :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ 2)

/-- Every word on the defect has a small coefficient or only letters which are unpaired in the
theory on the defect. -/
theorem unpaired_of_small (hy : SmallOnDefect P y) (i : y.Index) :
    y.coeff i ∈ P.ideal ∨ ∀ j, Unpaired (theory G.odd A r) ((y.word i).label j) :=
  (hy i).imp_right fun hj j => by
    obtain ⟨c, hc⟩ := Sum.isLeft_iff.mp (hj j)
    exact hc ▸ unpaired_bulk c

section Tuple

variable (hb : b.Small P) (hy : SmallOnDefect P y)

include hb hy

/-- Every word of a tuple has a small coefficient, or it is a word on the defect with only bulk
letters. -/
theorem tuple_small (e : Fin n → b.Index ⊕ y.Index) (v : Fin n) :
    (Sum.elim b.coeff y.coeff ∘ e) v ∈ P.ideal ∨ v ∈ marked e ∧
      ∀ j, (((Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e) v).label j).isLeft := by
  simp only [Function.comp_apply, marked, Finset.mem_filter, Finset.mem_univ, true_and]
  cases e v with
  | inl i => exact .inl (hb i)
  | inr i =>
    refine (hy i).imp_right fun hj => ⟨rfl, fun j => ?_⟩
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (hj j)
    change (asJet ((y.word i).label j)).1.isLeft
    rw [ha]
    rfl

/-- The product of the coefficients of a tuple with a bulk vertex is small. -/
theorem tuple_collect (e : Fin n → b.Index ⊕ y.Index) (hu : (marked e)ᶜ.Nonempty) (f : Fin n → ℕ) :
    collect f (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) Finset.univ ∈
      P.ideal := by
  obtain ⟨v, hv⟩ := hu
  rw [← Submodule.pow_one P.ideal]
  exact collect_mem_pow _ _ _ (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (tuple_small hb hy e v).resolve_right fun h => Finset.mem_compl.mp hv h.1⟩⟩)

omit [Ring R] [Algebra ℂ R] hb hy in
/-- A word of the bulk in a tuple is not longer than the longest word of the family. -/
theorem tuple_len (e : Fin n → b.Index ⊕ y.Index) (v : Fin n) (hv : v ∉ marked e) :
    ((Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e) v).len ≤
      Finset.univ.sup fun i => (b.word i).len := by
  simp only [Function.comp_apply, marked, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  cases h : e v with
  | inl i => exact Finset.le_sup (f := fun i => (b.word i).len) (Finset.mem_univ i)
  | inr i => exact (hv (h ▸ rfl)).elim

variable (e : Fin (n+1) → b.Index ⊕ y.Index) (hn : vertexBound P b ≤ n+1)

include hn

/-- A tuple with many entries has the value zero in the action and in the anomaly. -/
theorem eval_mixedTuple {f : Diagram h t r s → ℂ} (hf : ∀ d, d.E ≠ d.G.edgeSet d.D → f d = 0) :
    Series.eval f (mixedTuple φ ψ ℏ b y χ e) = 0 := by
  unfold mixedTuple
  split
  · rw [map_sum]
    exact Finset.sum_eq_zero fun p _ => eval_term_zero _ _ G A _ χ ℏ _ p (tuple_small hb hy e)
      (tuple_len e) (le_of_add_le_left hn) hf
  · exact map_zero _

/-- **A tuple with many entries does not contribute to the vector field.** -/
theorem etaTuple_eq_zero (hc : 0 < r+s) : etaTuple (G := G) (A := A) ℏ b y χ hc e = 0 := by
  unfold etaTuple
  split
  · exact Finset.sum_eq_zero fun p _ => etaTerm_zero _ _ G A χ ℏ _ p (tuple_small hb hy e)
      (tuple_len e) (le_of_add_le_left hn) hc
  · rfl

end Tuple

section Stable

variable (hb : b.Small P) (hy : SmallOnDefect P y) {N N' : ℕ} (hN : vertexBound P b ≤ N)
  (hN' : N ≤ N')

include hb hy hN hN'

/-- The sum over the graphs with vertices of one kind does not depend on the bound `N` for the
number of vertices. -/
theorem pureSum_stable (I : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (w : ℕ → ℕ → ℂ) :
    pureSum φ ψ ℏ b y I w N' = pureSum φ ψ ℏ b y I w N := by
  unfold pureSum
  rw [Family.weightedExpansion_stable G b ℏ (fun i => .inl (hb i)) φ _ (bound_le.trans hN) hN',
    Family.weightedExpansion_stable (theory G.odd A r) y ℏ (unpaired_of_small hy)
      (test G.odd A φ ψ) _ (bound_le.trans hN) hN']

/-- The value of the sum over the graphs with vertices of both kinds does not depend on the bound
`N`, for every `f` which is zero on the graphs with a bulk edge between two defect vertices. -/
theorem mixedSum_stable {f : Diagram h t r s → ℂ} (hf : ∀ d, d.E ≠ d.G.edgeSet d.D → f d = 0) :
    Series.eval f (mixedSum φ ψ ℏ b y χ N') = Series.eval f (mixedSum φ ψ ℏ b y χ N) := by
  simp only [mixedSum, mixedOrder, map_sum, map_smul]
  refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hN' 2)) fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero, smul_zero]
  exact fun e _ => eval_mixedTuple φ ψ ℏ χ hb hy e (by omega) hf

/-- **The action does not depend on the bound `N`** for the number of vertices, if it is large
enough. -/
theorem action_stable (hc : 0 < r+s) (L : ℝ) :
    action φ ψ ℏ b y N' L = action φ ψ ℏ b y N L :=
  congrArg₂ (· + ·) (pureSum_stable φ ψ ℏ hb hy hN hN' _ _) (mixedSum_stable φ ψ ℏ _ hb hy hN hN'
    fun d hd => d.value_zero (mt (d.species hc) hd) d.a L)

/-- The anomaly does not depend on the bound `N` for the number of vertices, if it is large
enough. -/
theorem anomaly_stable (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    anomaly φ ψ ℏ b y N' L = anomaly φ ψ ℏ b y N L :=
  congrArg₂ (· + ·) (pureSum_stable φ ψ ℏ hb hy hN hN' _ _) (mixedSum_stable φ ψ ℏ _ hb hy hN hN'
    fun d hd => d.anomaly_zero (mt (d.species hc) hd) hL)

/-- **The vector field does not depend on the bound `N`** for the number of vertices, if it is large
enough. -/
theorem eta_stable (hd : 0 < h+t) (hc : 0 < r+s) :
    eta (G := G) (A := A) ℏ b y hd hc N' = eta (G := G) (A := A) ℏ b y hd hc N := by
  refine congrArg₂ (· + (-1 : ℂ)^(h+t) • ·) (Family.finiteEta_stable (theory G.odd A r) y _
    (unpaired_of_small hy) hd (bound_le.trans hN) hN') (Finset.sum_subset
      (Finset.range_mono (Nat.sub_le_sub_right hN' 2)) fun k _ hk => ?_).symm
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero, smul_zero]
  exact fun e _ => etaTuple_eq_zero ℏ _ hb hy e (by omega) hc

end Stable

/-- **The vector field has small coefficients**, and the opposite total parity. Every graph with
vertices of both kinds has a bulk vertex, whose coefficient is in the ideal. In the theory on the
defect a word of bulk letters does not contribute. -/
theorem eta_mem (hb : b.Small P) (hy : SmallOnDefect P y) (hd : 0 < h+t) (hc : 0 < r+s)
    (h1 : b.Homogeneous G P (h+r+(t+s))) (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (N : ℕ) :
    eta (G := G) (A := A) P.hbar b y hd hc N ∈
      couplings P.parity (theory G.odd A r).odd h P.ideal (h+t+1) := by
  refine Submodule.add_mem _ (Family.finiteEta_mem _ y _ (unpaired_of_small hy) hd h2
    (P.withLoop (loopSign (h+t))).even N) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)))
  unfold etaTuple
  split
  · rename_i he
    have h3 : ∀ i, P.parity (Sum.elim b.coeff y.coeff i) =
        (-1 : ℂ)^(Sum.elim b.parity y.parity i) • Sum.elim b.coeff y.coeff i :=
      Sum.forall.mpr ⟨fun i => (h1 i).2, fun i => (h2 i).2⟩
    exact Submodule.sum_mem _ fun p _ => etaTerm_mem _ hd hc _ he.1 he.2 G A _ _ _
      (words_profile (fun i => (h1 i).1) (fun i => (h2 i).1) e) (tuple_collect hb hy e he.2 _)
      (fun i => h3 (e i)) p
  · exact Submodule.zero_mem _

end Finite
end HTProof.Pairing.Defect.Intrinsic
end
