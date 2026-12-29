module

public import HTProof.Fields.PinnedCouplings
public import HTProof.Fields.WickUpper
public import HTProof.Universal.LargeScale
public import HTProof.Universal.IntrinsicLargeScale

/-!
# The graphs of pinned couplings

Layers F and D, for statement D8 of `SPEC.md`, section 7, in particular for D1. The action and the
anomaly of a pair of couplings are finite sums over the matchings of the letters of two
presentations. The factor of a matching contains the pairing of every matched pair. So in a term
which is not zero a letter without a pairing is not matched. It stays at its vertex as a test field
(`freeOwner_surjective`).

The test form of such a term is a product of derivatives of components of the test fields, taken at
the positions of the letters which are not matched. Every component has compact support. If every
vertex has such a letter, the test form has compact support in the positions of all vertices
(`TestField.remainder_compact`). For pinned couplings this holds in every term: in the graphs with
bulk vertices only and with defect vertices only (`Pinned.compact`, `PinnedLine.compact`) and in the
graphs with both (`expansion_compact`). A bulk letter restricted to the defect keeps its pairing
with the other bulk letters in a mixed graph. It has none in a graph with defect vertices only.

If the test form of a graph has compact support in all positions, the terms with the heat kernel
`K_L` on one edge tend to zero as `L → ∞` (`TestIntegral.upperSum_large`, `Diagram.upperSum_large`).
The sum over the graphs is finite. So for pinned couplings the part `wickUpper` of the anomaly tends
to zero (`wickUpper_large`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData Koszul Graph Filter Topology
open scoped Classical

/-- A finite sum tends to zero if the coefficient of every term does. -/
theorem tendsto_lsum_zero {α β M : Type} [AddCommGroup M] [Module ℂ M] {l : Filter β}
    {f : β → α → ℂ} (x : α →₀ M) (hf : ∀ d ∈ x.support, Tendsto (fun t => f t d) l (𝓝 0))
    (p : Module.Dual ℂ M) :
    Tendsto (fun t => p (Finsupp.lsum ℂ (fun d => f t d • (LinearMap.id : M →ₗ[ℂ] M)) x)) l
      (𝓝 0) := by
  have he (t : β) : p (Finsupp.lsum ℂ (fun d => f t d • (LinearMap.id : M →ₗ[ℂ] M)) x) =
      ∑ d ∈ x.support, f t d * p (x d) :=
    (map_sum p _ _).trans (Finset.sum_congr rfl fun d _ => map_smul p (f t d) (x d))
  simp only [he]
  rw [← Finset.sum_const_zero (s := x.support)]
  refine tendsto_finsetSum _ fun d hd => ?_
  rw [← zero_mul (p (x d))]
  exact (hf d hd).mul_const _

/-- A letter without pairings is not in a pair, if the product of the pairings is not zero. -/
theorem exists_freeLabel {k n : ℕ} {w : Fin k → Fin (n+1)} {S : Finset (Fin k)} {η : Edge k → ℂ}
    (p : Matching w) {i : Fin k} (hi : ∀ e, i ∈ ends e → η e = 0) (hp : wickFactor S η p ≠ 0) :
    ∃ u, freeLabel p u = i :=
  freeLabel_surj p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he h => hp (by
    rw [wickFactor, Finset.prod_eq_zero he (hi e h), mul_zero])⟩)

/-- If the factor of a matching is not zero and every vertex has a letter without a pairing, then
every vertex has a letter which is not matched. -/
theorem freeOwner_surjective {l n : ℕ} {w : Fin l → Fin (n+1)} (p : Matching w)
    {s : Finset (Fin l)} {η : Edge l → ℂ} (hp : wickFactor s η p ≠ 0)
    (h : ∀ v, ∃ i, w i = v ∧ ∀ e, i ∈ ends e → η e = 0) : Function.Surjective (freeOwner p) := by
  intro v
  obtain ⟨i, rfl, hi⟩ := h v
  obtain ⟨j, rfl⟩ := exists_freeLabel p hi hp
  exact ⟨j, rfl⟩

/-- The sums of integrals whose test forms have compact support in all positions. -/
abbrev compactSums (H T : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :
    Submodule ℂ (Expansion H T σ R) :=
  Finsupp.supported (Response σ R) ℂ {D : TestIntegral H T | D.Compact}

namespace TestField

variable {ι J σ : Type} [LinearOrder σ] {odd : ι → Bool} {H T k n m : ℕ}
  (φ : TestField odd H T σ J)

/-- If every position has a factor, the test form has compact support in all positions. -/
theorem remainder_compact (a : Fin k → ι) (j : Fin k → J) {ρ : Fin k → Fin n}
    (hρ : Function.Surjective ρ) (l : List (Fin k × Fin H)) :
    ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → φ.remainderForm a j ρ l x = 0 := by
  choose R hR using fun i => (φ.compact (a i) (j i)).isBounded.subset_closedBall 0
  refine ⟨∑ i, |R i|, fun x ⟨v, hv⟩ => Finset.sum_eq_zero fun I _ => ?_⟩
  obtain ⟨i, rfl⟩ := hρ v
  have h0 : x (ρ i) ∉ tsupport (φ.fn (a i) (j i)) := fun h => by
    refine absurd hv (not_lt.mpr ((mem_closedBall_zero_iff.mp (hR i h)).trans ?_))
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ i))
  have ho : IsOpen ((fun y : Fin k → Space H T => y i) ⁻¹' (tsupport (φ.fn (a i) (j i)))ᶜ) :=
    (isClosed_tsupport _).isOpen_compl.preimage (continuous_apply i)
  rw [positionWord_zero, zero_smul]
  filter_upwards [ho.mem_nhds (show (x ∘ ρ) i ∉ tsupport (φ.fn (a i) (j i)) from h0)] with y hy
  have hz : φ.fn (a i) (j i) (y i) = 0 := image_eq_zero_of_notMem_tsupport hy
  rw [Form.coeff, separatedForm, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_smul, map_zero]

variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]

/-- The test forms of the graph with one vertex have compact support. -/
theorem vertexTerm_compact (r : R) (x : JetWord ι H) :
    φ.vertexTerm r x ∈ compactSums H T σ R := by
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  refine Finsupp.single_mem_supported _ _ (φ.remainder_compact x.label j (fun v => ?_) _)
  exact ⟨⟨0, x.pos⟩, Subsingleton.elim _ _⟩

/-- The test forms of a graph have compact support in all positions, if every vertex has a letter
which is not matched. -/
theorem edgePolynomial_compact (a : Fin k → ι) {w : Fin k → Fin (n+1)}
    (hw : Function.Surjective w) (G : Graph (n+1) m) (r : R) (hk : 0 < k) (hg : G.Connected)
    (P : EdgeJets m (Fin k) H) : φ.edgePolynomial a w G r hk hg P ∈ compactSums H T σ R := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => exact map_add (φ.edgePolynomial a w G r hk hg) P Q ▸ Submodule.add_mem _ hp hq
  | monomial p c =>
    rw [edgePolynomial_monomial]
    refine Submodule.smul_mem _ _ ?_
    cases m with
    | zero => exact Submodule.zero_mem _
    | succ m => exact Submodule.sum_mem _ fun j _ =>
        Finsupp.single_mem_supported _ _ (φ.remainder_compact a j hw _)

end TestField

section Bulk

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ}

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J)

/-- The test forms in the contribution of a matching have compact support in all positions, if every
word has a letter without a pairing. -/
theorem connectedTerm_compact {n : ℕ} (h : R) (x : Fin (n+1) → JetWord ι H)
    (hx : ∀ v, ∃ j, Unpaired G ((x v).label j)) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
    (p : Matching (JetWord.owner x)) : G.connectedTerm φ h x t r p ∈ compactSums H T σ R := by
  unfold connectedTerm
  split_ifs with hp
  · by_cases hf : wickFactor (oddPlaces G.odd (JetWord.labels x))
      (G.fields.coeff (JetWord.labels x)) p = 0
    · rw [hf, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (φ.edgePolynomial_compact _
        (freeOwner_surjective p hf fun v => ?_) _ _ _ _ _)
      obtain ⟨j, hj⟩ := hx v
      refine ⟨JetWord.place x v j, JetWord.owner_place x v j, Unpaired.coeff_eq_zero ?_⟩
      rwa [JetWord.labels_place]
  · exact Submodule.zero_mem _

/-- If every word has a letter without a pairing, the test forms in the sum over all graphs have
compact support in the positions of all vertices. -/
theorem weightedExpansion_compact [Fintype β] (h : R) (X : β → JetWord ι H)
    (hX : ∀ i, ∃ j, Unpaired G ((X i).label j)) (v : β → ℕ) (c : β → R) (s : ℕ → ℂ) (b : ℕ) :
    ∀ D ∈ (G.weightedExpansion φ h X v c s b).support, D.Compact := by
  have hm : G.weightedExpansion φ h X v c s b ∈ compactSums H T σ R :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      φ.vertexTerm_compact _ _)) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
          (connectedTerm_compact G φ h _ (fun i => hX (e i)) _ _ p)))
  exact fun D hD => hm hD

end Bulk

namespace Defect.Intrinsic

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s k n m : ℕ}

/-- The sums of mixed graphs whose test forms have compact support in all positions. -/
abbrev compactMixed (h t r s : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :
    Submodule ℂ (Mixed h t r s σ R) :=
  Finsupp.supported (Response σ R) ℂ {d : Graph.Defect.Intrinsic.Diagram h t r s | d.Compact}

/-- The test forms of a graph with both kinds of vertices have compact support in all positions, if
every vertex has a letter which is not matched. -/
theorem polynomial_compact {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin k → ι)
    {w : Fin k → Fin (n+1)} (hw : Function.Surjective w) (b : R) (B : Graph (n+1) m)
    (hg : B.Connected) (hk : 0 < k) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
    (P : EdgeJets m (Fin k) (h+r)) :
    polynomial φ D hd hu a w b B hg hk E he P ∈ compactMixed h t r s σ R := by
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  cases m with
  | zero => exact Submodule.zero_mem _
  | succ m => exact Submodule.sum_mem _ fun j _ =>
      Finsupp.single_mem_supported _ _ (φ.remainder_compact a j hw _)

/-- A letter without a pairing in its own theory has none in a mixed graph. -/
theorem pair_eq_zero (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) {a : Fin k → ι ⊕ κ} {i : Fin k}
    (hi : Sum.elim (Unpaired G) (Unpaired A) (a i)) (e : Edge k) (he : i ∈ ends e) :
    pair G A D w a e = 0 := by
  unfold pair
  split
  · rfl
  · simp only [ends, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · cases h1 : a (ofLex e).1 <;> cases a (ofLex e).2 <;> rewrite [h1] at hi
      · exact (hi _).1
      · rfl
      · rfl
      · exact (ite_congr rfl (fun _ => (hi _).1) fun _ => rfl).trans (ite_self _)
    · cases h2 : a (ofLex e).2 <;> cases a (ofLex e).1 <;> rewrite [h2] at hi
      · exact (hi _).2
      · rfl
      · rfl
      · exact (ite_congr rfl (fun _ => (hi _).2) fun _ => rfl).trans (ite_self _)

/-- For a graph with both kinds of vertices the test forms in the contribution of a matching have
compact support in all positions, if every word has a letter without a pairing. -/
theorem term_compact (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (χ : Orientation) (ℏ : R)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
    (hx : ∀ v, ∃ j, Sum.elim (Unpaired G) (Unpaired A) ((x v).label j))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    term D hd hu G A F χ ℏ x u c p ∈ compactMixed h t r s σ R := by
  unfold term
  split_ifs with hp
  · dsimp only
    by_cases hf : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (JetWord.labels x))
      (pair G A D (JetWord.owner x) (JetWord.labels x)) p = 0
    · rw [hf, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (polynomial_compact F D hd hu _
        (freeOwner_surjective p hf fun v => ?_) _ _ _ _ _ _ _)
      obtain ⟨j, hj⟩ := hx v
      refine ⟨JetWord.place x v j, JetWord.owner_place x v j, pair_eq_zero G A D _ ?_⟩
      rwa [JetWord.labels_place]
  · exact Submodule.zero_mem _

/-- The restriction of a bulk letter has no pairing in the theory of the defect, and the letters of
the defect have the pairing of `A`. -/
theorem UnpairedLine.unpaired {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
    {l : Label ι κ r} (hl : UnpairedLine G A l) : Unpaired (theory G.odd A r) l := by
  rcases l with i | i
  · exact unpaired_bulk i
  · rintro (j | j)
    exacts [⟨rfl, rfl⟩, hl j]

variable {P : Parameters R}

/-- **Graphs of a pinned coupling.** Every test form has compact support in the positions of all
vertices. -/
theorem Pinned.compact {H T d : ℕ} {F : PairingData ι H T} {f : F.SpaceAt P d}
    {B : Presentation F P d f} (hB : Pinned B) (φ : TestField F.odd H T σ J) (z : ℕ → ℂ) (b : ℕ) :
    ∀ D ∈ (F.weightedExpansion φ P.hbar B.word B.parity B.coeff z b).support, D.Compact :=
  weightedExpansion_compact F φ _ _ hB _ _ _ _

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  {B : Presentation G P (h+r+(t+s)) g} {Y : Presentation (theory G.odd A r) P (h+t) δ}

/-- **Graphs of a pinned coupling of the defect.** Every test form has compact support in the
positions of all vertices. -/
theorem PinnedLine.compact (hY : PinnedLine Y) (φ : TestField (theory G.odd A r).odd h t σ J)
    (z : ℕ → ℂ) (b : ℕ) :
    ∀ D ∈ ((theory G.odd A r).weightedExpansion φ P.hbar Y.word Y.parity Y.coeff z b).support,
      D.Compact :=
  weightedExpansion_compact _ φ _ _ (fun i => (hY i).imp fun _ => UnpairedLine.unpaired) _ _ _ _

/-- For pinned couplings every vertex of a mixed graph has a letter without a pairing. -/
theorem mixed_unpaired (hB : Pinned B) (hY : PinnedLine Y) (i : B.Index ⊕ Y.Index) :
    ∃ j, Sum.elim (Unpaired G) (Unpaired A)
      ((Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) i).label j) := by
  rcases i with i | i
  · exact hB i
  · obtain ⟨j, hj⟩ := hY i
    refine ⟨j, ?_⟩
    change Sum.elim _ _ (asJet ((Y.word i).label j)).1
    cases hl : (Y.word i).label j <;> rw [hl] at hj <;> exact hj

/-- **Mixed graphs of pinned couplings.** Every test form has compact support in the positions of
all vertices. -/
theorem expansion_compact (hB : Pinned B) (hY : PinnedLine Y)
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (χ : Orientation) (b : ℕ) :
    ∀ d ∈ (expansion φ ψ B Y χ b).support, d.Compact := by
  have hm : expansion φ ψ B Y χ b ∈ compactMixed h t r s σ R := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
    unfold tuple
    split_ifs with hd
    · exact Submodule.sum_mem _ fun p _ => term_compact G A _ _ _ _ χ _ _
        (fun v => mixed_unpaired hB hY (e v)) _ _ p
    · exact Submodule.zero_mem _
  exact fun d hd => hm hd

/-- **The upper faces tend to zero for `L → ∞`.** For pinned couplings the part of the anomaly with
the heat kernel `K_L` on one edge tends to zero as `L → ∞`. -/
theorem wickUpper_large (hd : 0 < h+t) (hc : 0 < r+s) (hB : Pinned B) (hY : PinnedLine Y)
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (b : ℕ) (p : Module.Dual ℂ (Response σ R)) :
    Tendsto (fun L => p (wickUpper φ ψ B Y b L)) atTop (𝓝 0) := by
  have h1 := tendsto_lsum_zero _ (fun D hD => TestIntegral.upperSum_large (dim_pos hc) D
    (hB.compact φ (masterOrder (h+r+(t+s))) b D hD)) p
  have h2 := tendsto_lsum_zero _ (fun D hD => TestIntegral.upperSum_large hd D
    (hY.compact (test G.odd A φ ψ) (masterOrder (h+t)) b D hD)) p
  have h3 := tendsto_lsum_zero _ (fun d hm => Graph.Defect.Intrinsic.Diagram.upperSum_large d hd hc
    (expansion_compact hB hY φ ψ (masterOrientation h t r s) b d hm)) p
  have h4 := (h1.add h2).add h3
  simp only [← map_add, add_zero] at h4
  exact h4

end Defect.Intrinsic
end HTProof.Pairing
end
