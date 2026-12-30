module

public import HTProof.Fields.WickUpper
public import HTProof.Uniform.BlockFields
public import HTProof.Uniform.EtaSquare

/-!
# The effective action of a uniform coupling

Layer D, for statement M3 of `SPEC.md`, section 8. Let `g` be a uniform coupling and `φ` a test field with values in
matrices, for a finite set of indices with the types `τ`. The effective action `g.action φ L` is a finitely supported
function of the number `b` of traces. Its value at `b` is a sum of Feynman integrals of products of `b` traces of `φ`,
with coefficients in the polynomials in `ħ²` and the `ν_a`. The left side `g.anomaly φ L` of the master equation has the
same form.

* `action_eq`, `anomaly_eq`: they are the sums over the connected graphs for every presentation of `g` by words.
* `action_ev`, `anomaly_ev`: for every even `ħ` the effective action of the theory of the matrix entries is the sum over
  `b` of `ħ^(b-1)` times the values at `ħ²` and `ν_a = ħ N_a`. By `regulated_ev` this holds also with a cutoff.
* Statements D2 to D4 for each `b` are in `Master.lean` and `SmallScale.lean`: `tendsto_action`, `tendsto_anomaly`,
  `action_small`, `anomaly_variation`, `eta_eq_zero_iff`.

The statements for each `b` follow from those for the sums, because on the test fields `φ ⊗ 1_n` the part with `b`
traces has the factor `n^b`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R : Type} [Ring R]
  [Algebra ℂ R] {G : PairingData ι H T} {P : Parameters R}

/-! ## Block matrices -/

/-- The test field `φ ⊗ 1_n` for the entries of block matrices, with the component zero for all other entries. -/
def blockField {τ : I → A} {K : Type} (κ : K → A) (n : ℕ) (φ : TestField (G.matrices q τ).odd H T σ J) :
    TestField (G.matrices q (blockTypes τ κ n)).odd H T σ J :=
  φ.pull unblock fun _ _ h => congrArg G.odd (unblock_field h)

theorem expansion_blockField {τ : I → A} [Fintype I] {K : Type} [Fintype K] (κ : K → A) (n : ℕ)
    (φ : TestField (G.matrices q τ).odd H T σ J) {f : TestIntegral H T → ℂ} (hf : TestIntegral.IsLinear f)
    (g : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateSum (IntegralSum.value f) (g.expansion (Names.self G) (blockField κ n φ) s N) =
      scaleWords n (evaluateSum (IntegralSum.value f) (g.expansion (Names.self G) φ s N)) :=
  g.expansion_block (Names.self G) (Names.self G) (pull_extends φ unblock _) (fun x => by
    change unblock x = (unblock x).map id
    rw [Option.map_id]
    rfl) hf s N

/-- **The separation of the numbers of traces**, for given sets of indices. -/
theorem eq_zero_of_blockTypes {V : Type} [AddCommGroup V] [Module ℂ V] (P : Parameters R) (τ : I → A) [Fintype I]
    (Δ : ℕ →₀ V ⊗[ℂ] Coeff A R) (h : ∀ (n : ℕ) (K : Type) [Fintype K] (κ : K → A) (ħ : ℂ), ħ ≠ 0 →
      boundaryTotal (P.atNumber ħ) (sizes (blockTypes τ κ n)) (scaleWords n Δ) = 0) : Δ = 0 := by
  refine eq_zero_of_blocks P (N := sizes τ) ?_ Δ fun n m ħ _ hm h0 => ?_
  · refine (Set.finite_range τ).subset fun a ha => ?_
    by_contra h1
    refine ha (Nat.card_eq_zero.mpr (.inl ⟨fun x => h1 ⟨x.1, x.2⟩⟩))
  · have h1 (a : A) : Nat.card {s : Fin 0 // (Fin.elim0 s : A) = a} = 0 :=
      Nat.card_eq_zero.mpr (.inl ⟨fun x => x.1.elim0⟩)
    obtain ⟨K, _, κ, -, -, -, h2⟩ := exists_indices (Fin.elim0 : Fin 0 → A) m (fun a => (h1 a).trans_le (Nat.zero_le _))
      (by simpa only [h1] using hm)
    have h3 := h n K κ ħ h0
    rwa [show sizes (blockTypes τ κ n) = fun a => n * sizes τ a + m a from
      funext fun a => (sizes_blockTypes a).trans (by rw [h2])] at h3

/-! ## The effective action -/

namespace Space

variable {τ : I → A} [Fintype I] (g : Space q G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J)

/-- **The effective action** `W_b^L(g)(φ)` as a function of the number `b` of traces. The coefficients are polynomials
in `ħ²` and the `ν_a`. It is the sum over the connected graphs for every presentation of `g` by words (`action_eq`).
-/
def action (L : ℝ) : ℕ →₀ Response σ (Coeff A R) := evaluateSum (IntegralSum.value (effective L))
  (g.exists_family.choose.expansion (Names.self G) φ (wickOrder (H + T)) P.bound)

/-- **The left side of the master equation** for each number `b` of traces. -/
def anomaly (L : ℝ) : ℕ →₀ Response σ (Coeff A R) := evaluateSum (IntegralSum.value (insertion L))
  (g.exists_family.choose.expansion (Names.self G) φ (masterOrder (H + T)) P.bound)

end Space

/-! ### Values -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
include hq

/-- **M3: the values of the regulated sums.** For every presentation of `g` by words, every function `v` of the
graphs, for example the regulated integral, and every even `ħ`, the sum over the graphs in the theory of the matrix
entries is the sum over `b` of `ħ^(b-1)` times the values of the coefficients. -/
theorem regulated_ev (f : TraceFamily q H (Coeff A R)) (P : Parameters R) {τ : I → A} [Fintype I]
    (φ : TestField (G.matrices q τ).odd H T σ J) (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ) :
    IntegralSum.value v ((G.matrices q τ).weightedExpansion φ P.hbar (f.expand (Names.self G) P).word
      (f.expand (Names.self G) P).parity (f.expand (Names.self G) P).coeff s N) =
        boundaryTotal P (sizes τ) (evaluateSum (IntegralSum.value v) (f.expansion (Names.self G) φ s N)) := by
  rw [f.expansion_eq (F := G.matrices q τ) (Names.self G) φ (Names.self_respects G τ) hq P s N, value_boundarySum]

namespace TraceFamily.Good

variable {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) {g : Space q G P (H + T)}
  (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) {L : ℝ} (hL : 0 < L) {τ : I → A} [Fintype I]
  (φ : TestField (G.matrices q τ).odd H T σ J) (ħ : R) (he : P.parity ħ = ħ)
include hf hg hN hL

theorem action_value : boundaryTotal (P.atLoop ħ he) (sizes τ) (evaluateSum (IntegralSum.value (effective L))
    (f.expansion (Names.self G) φ (wickOrder (H + T)) N)) = (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he)
      (matrices_compatible q τ hG) hd L := by
  obtain ⟨h1, h2⟩ := TraceFamily.Good.expand (P := P.atLoop ħ he) (free := fun _ => False) (d := H + T)
    (G.matrices q τ) (Names.self G) hf
  rw [← regulated_ev hq f (P.atLoop ħ he)]
  refine ((G.matrices q τ).wickAction_eq φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd _ _ _ hN
    (fun i => (h1 i).1) (fun i => (h2 i).resolve_right fun h => ?_) (fun i => (h1 i).2) ?_ hL).symm
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand (Names.self G) (P.atLoop ħ he)).word i).pos⟩
    exact hx
  · exact ((f.value_sum _ _ _).symm.trans (congrArg _ hg))

theorem anomaly_value : boundaryTotal (P.atLoop ħ he) (sizes τ) (evaluateSum (IntegralSum.value (insertion L))
    (f.expansion (Names.self G) φ (masterOrder (H + T)) N)) = (G.matrices q τ).wickDefect φ (P.atLoop ħ he)
      (g.ev τ ħ he) (matrices_compatible q τ hG) hd L := by
  obtain ⟨h1, h2⟩ := TraceFamily.Good.expand (P := P.atLoop ħ he) (free := fun _ => False) (d := H + T)
    (G.matrices q τ) (Names.self G) hf
  rw [← regulated_ev hq f (P.atLoop ħ he)]
  refine ((G.matrices q τ).wickDefect_eq φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd _ _ _ hN
    (fun i => (h1 i).1) (fun i => (h2 i).resolve_right fun h => ?_) (fun i => (h1 i).2) ?_ hL).symm
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand (Names.self G) (P.atLoop ħ he)).word i).pos⟩
    exact hx
  · exact ((f.value_sum _ _ _).symm.trans (congrArg _ hg))

end TraceFamily.Good

variable (g : Space q G P (H + T)) {τ : I → A} [Fintype I] (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ}
  (hL : 0 < L)
include hd hG hL

/-- **M3: the sum over the graphs.** Every presentation of `g` by words gives the effective action. -/
theorem action_eq {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) : g.action φ L =
      evaluateSum (IntegralSum.value (effective L)) (f.expansion (Names.self G) φ (wickOrder (H + T)) N) := by
  obtain ⟨h1, h2⟩ := g.exists_family.choose_spec
  refine sub_eq_zero.mp (eq_zero_of_blockTypes P τ _ fun n K _ κ ħ _ => ?_)
  have hv := TestIntegral.effective_linear hd hL
  rw [map_sub, Space.action, ← expansion_blockField κ n φ hv, ← expansion_blockField κ n φ hv, map_sub, sub_eq_zero]
  exact (h1.action_value hd hG hq h2 P.nil hL (blockField κ n φ) _ (P.parity.commutes ħ)).trans
    (hf.action_value hd hG hq hg hN hL (blockField κ n φ) _ (P.parity.commutes ħ)).symm

/-- **M3: the sum over the graphs for the anomaly.** Every presentation of `g` by words gives the left side of the
master equation. -/
theorem anomaly_eq {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) : g.anomaly φ L =
      evaluateSum (IntegralSum.value (insertion L)) (f.expansion (Names.self G) φ (masterOrder (H + T)) N) := by
  obtain ⟨h1, h2⟩ := g.exists_family.choose_spec
  refine sub_eq_zero.mp (eq_zero_of_blockTypes P τ _ fun n K _ κ ħ _ => ?_)
  have hv := TestIntegral.insertion_linear hd hL
  rw [map_sub, Space.anomaly, ← expansion_blockField κ n φ hv, ← expansion_blockField κ n φ hv, map_sub, sub_eq_zero]
  exact (h1.anomaly_value hd hG hq h2 P.nil hL (blockField κ n φ) _ (P.parity.commutes ħ)).trans
    (hf.anomaly_value hd hG hq hg hN hL (blockField κ n φ) _ (P.parity.commutes ħ)).symm

/-- **M3: the values.** For every even `ħ` the effective action of the theory of the matrix entries is the sum over the
number `b` of traces of `ħ^(b-1)` times the value of `W_b^L(g)(φ)` at `ħ²` and `ν_a = ħ N_a`. -/
theorem action_ev (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (g.action φ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [action_eq hd hG hq g φ hL hf hg P.nil]
  exact (hf.action_value hd hG hq hg P.nil hL φ ħ he).symm

/-- The values of the left side of the master equation. -/
theorem anomaly_ev (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickDefect φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (g.anomaly φ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [anomaly_eq hd hG hq g φ hL hf hg P.nil]
  exact (hf.anomaly_value hd hG hq hg P.nil hL φ ħ he).symm

end HTProof.Uniform
end
