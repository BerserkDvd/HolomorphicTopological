module

public import HTProof.Examples.LocalOperator

/-!
# Holomorphic defects with chiral matter

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^s` with `r+s ≥ 1` and the
defect is `ℂ^h` with `h ≥ 1`, so there is no topological direction along the defect. The theory in
the bulk, with density `F`, contains a gauge field: odd fields `c^a`, for a basis `b_a` of a
finite-dimensional complex Lie algebra `L`, with the BRST variation `½ [c, c]`
(`ChiralDefect.GaugeField`). On the defect there are fields `Y^j` of parities `o(j)` and their
momenta `b_j`. (So `b_a`, `b_p`, `b_q` are vectors of `L`, and `b_i`, `b_j` are fields.) For `h = 1`
an even field and its momentum form a `βγ` system, an odd field and its momentum a `bc` system. The
density on the defect is

  `E = (-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j + U`   (`ChiralDefect.density`)

with a linear map `ρ` from `L` to the matrices which preserve the parity, and a density `U` of the
parity of `h` in the fields `Y` and the restrictions of bulk fields, without momenta. It is assumed
that `F` defines a theory in the bulk, and that `TreeCoupled` holds: `s ≥ 2`, or the fields of the
bulk are of two types which are paired only with each other, no term of `F` has two fields of the
first type, and the gauge field and `U` have none. Then only graphs with a single edge join the bulk
to the defect in the vector field.

**Surface defects.** Let `h = 1`. Over every parameter algebra

  `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x² - ½ ∑_(p,q) Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ⊗ ħ x²`

(`chiralDefect_eta`). Here `𝒬` is the total charge, `d` the dimension of the bulk, `∂` the
derivative along the defect, and `Str` the trace over the even fields minus the trace over the odd
ones. So `F` and `E` define a theory with a defect if and only if

* `ρ` is a representation of `L`,
* `𝒬 U` is a total derivative along the defect, up to a constant, and
* `Str(ρ(x) ρ(y)) = 0` for all `x` and `y` in `L`

(`chiralDefect_iff`). The first two conditions are those of the classical theory. The third one is
the cancellation of the anomaly at one loop, and there is no further condition. For even fields in a
representation `M₀`, odd fields in a representation `M₁` and `U = 0` the condition is that the trace
forms of `M₀` and `M₁` are equal (`chiralMatter_iff`, with the formula `chiralMatter_eta`). This is
applied to the following bulk theories.

* Gauge theories of BF type with any matter in the bulk (`gauge_chiralMatter`, for `s ≥ 1`), also
  with a superpotential or Chern–Simons terms (`gauge_chiralMatter_iff`).
* Theories of Chern–Simons type, for `s ≥ 2` (`chernSimons_chiralMatter`). For `(H,T) = (1,2)` this
  is four-dimensional Chern–Simons theory. For `L = gl_n` with `N₀` `βγ` systems and `N₁` `bc`
  systems in the fundamental representation the condition is `N₀ = N₁`
  (`chernSimons_chiralFlavors`, and `chiralFlavors_iff` for other bulk theories). So one `βγ`
  system does not define a theory (`chernSimons_chiral_single`).

Chiral fields with charges `q_j` under a one-dimensional `L` define a theory if and only if
`∑ (-1)^(o(j)) q_j² = 0` (`chiralCharges_iff`, and `chiralWeights_iff` for any `L`). So one field of
charge `q ≠ 0` does not define a theory (`chiralCharge_single`).

**Defects of any dimension `h ≥ 1`.** The criterion is the same, with the third condition replaced
by `Z = 0` for the class `Z` of the terms with one loop (`holomorphicDefect_iff`, with
`ChiralDefect.loopClass`). This condition is satisfied if `Str(ρ(x_0) ⋯ ρ(x_h))` changes its sign
when the order of the `x_k` is reversed (`holomorphicDefect`, `holomorphicMatter`, and for the bulk
theories above `gauge_holomorphicMatter` and `chernSimons_holomorphicMatter`). For `h = 2` this is
the condition `Tr_(M₀)(x³) = Tr_(M₁)(x³)` on the cubic anomaly (`holomorphicMatter_cubic`). For `h`
even it holds if `M₀` and `M₁` are self-dual (`holomorphicMatter_selfdual`), and for every `h` if
`M₀ = M₁` (`holomorphicMatter_pair`). For `h ≥ 2` it is not proved that it is necessary. More
generally let `E = (-1)^(r+s) ∑ b_i R^i + U`, where `R^i` and `U` contain no momenta. Then the
conditions are `𝒬 R^i = 0` for all `i`, the same condition on `U`, and that the terms with one loop
cancel (`ChiralDefect.MomentumWords.consistent_iff`). The terms with one loop are computed from any
way to write `∑ b_i R^i` as a sum of words, and there always is one
(`ChiralDefect.exists_momentumWords`).

**Interpretation.** None of this is formalized.

* The operators `J_a = ∑ b_i ρ(b_a)^i_j Y^j` are currents in the chiral algebra of the free fields
  on the surface, and `Str(ρ(x) ρ(y))` is their level, up to a sign. The theorem says that they can
  be coupled to a gauge field of the bulk if and only if the level is zero.
* For `(H,T) = (1,1)` BF theory is the twist of three-dimensional `N=2` gauge theory
  (`GaugeTheory.lean`). The fields on the defect are those of the holomorphic twist of chiral
  multiplets in `M₀` and Fermi multiplets in `M₁` with `N=(0,2)` supersymmetry on a surface, and the
  condition is the cancellation of their gauge anomaly. In the same way `(H,T) = (2,1)`, `h = 2` is
  five-dimensional gauge theory with four-dimensional chiral multiplets on a wall.
* In four-dimensional Chern–Simons theory the defect is the holomorphic plane, at a point of the
  topological plane. The anomaly of these defects was computed by Khan (arXiv:2209.07387, section
  3.2). There a curved topological plane can cancel it at the critical level. Here the space is
  flat. For chiral fermions on a surface in a five-dimensional noncommutative gauge theory the
  anomaly was computed by Costello (arXiv:1610.04144, section 12). There a background of the gauge
  field of the bulk cancels it, that of a 't Hooft operator on the surface. The chiral and
  antichiral surface defects of Costello–Yamazaki (arXiv:1908.02289, section 4) are along the
  topological plane, and are not covered here.

**Not covered.** Several defects, for which the anomalies of different defects could cancel each
other. Densities which are not linear in the momenta of the defect. Explicit terms with one loop for
couplings `b_i R^i` with other `R^i` than `ρ(c) Y`. Theories of Chern–Simons type with `s ≤ 1`,
where other graphs can join the bulk to the defect. Interfaces at which a Chern–Simons level jumps,
where the difference of the levels cancels the anomaly, are in `GaugeInterface.lean`. Walls at which
the gauge field jumps.

In the proof eta of the theory on the defect is a sum over the matchings of the letters of some
words of `E`. Each word has at most one momentum, so there is at most one loop
(`ChiralDefect.eta_loop`). The gauge field is not paired on the defect. So a graph with a loop is a
closed loop of fields `Y` through `h+1` words, and as in `HolomorphicGauge.lean` it is the trace of
the product of the matrices of the words, times a factor which has opposite signs for even and odd
fields (`ChiralDefect.chain_joined`). For `h = 1` the factor is computed from the weight `-λ` of two
parallel edges (`ChiralDefect.loopClass_one`). For other `h` only the fact is used that it is the
same for the reversed loop (`HolomorphicGauge.loop_reverse`), and not its value, which is computed
in `LoopValue.lean`. The terms without loops and the graphs which join the bulk to the defect give
the total charge (`DefectData.eta_momentum_limit`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct Defect.Intrinsic
open scoped Classical

namespace ChiralDefect

open DefectData (IsMomentum line_ends not_isMomentum paired_fields)
open GaugeTheory (bilin bilin_mem trilin derivation_bilin bilin_smul_left bilin_left bilin_right
  trilin_swap anticommute sum_coord)
open HolomorphicGauge (loopPart loopPart_degree pairs_le wordBracket_loop Pairings Follows circuit
  rest letters letters_site term term_pairs term_loop factor_loop loop_cycle loop_reverse sum_words
  reverse reverse_twice reverse_card reverse_joined reverse_label circuit_cycle connected_move)
open Abelian (Place kind site Joined loopSign loopSign_not)

section OneLoop

variable {ν B R : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} {β : ν → Prop} {X : B → JetWord ν H}

/-- Coefficients which are multiples of one even parameter, if the nonzero ones have parity zero. -/
theorem collect_even (f t : Fin n → ℕ) (c : Fin n → ℂ) (ht : ∀ v, c v ≠ 0 → t v = 0) (r : R) :
    collect f t (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  by_cases h : ∀ v, c v ≠ 0
  · rw [funext fun v => ht v (h v)]
    exact HolomorphicGauge.collect_smul f c r
  · push Not at h
    obtain ⟨v, hv⟩ := h
    have h0 : ((indices (Finset.univ : Finset (Fin n))).map fun v => c v • r).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨v, (mem_indices _ _).mpr (Finset.mem_univ v),
        by rw [hv, zero_smul]⟩)
    rw [collect, h0, smul_zero, Finset.prod_eq_zero (Finset.mem_univ v) hv, zero_smul]

variable [Fintype B] (y : B → ℂ)

variable (X) in
/-- The sum of the terms with one loop in the brackets of `H+1` words `X i` with the coefficients
`y i`. -/
def loopTotal (G : PairingData ν H T) : In G.odd H :=
  ∑ u : Fin (H + 1) → B, (∏ v, y (u v)) • loopPart G (X ∘ u)

variable (G : PairingData ν H 0) (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))
  (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a') (hH : 0 < H)

include hβ hX

/-- Without topological directions the sum over the brackets of words with at most one letter of
type `β` is its value at `ħ = 0` plus the terms with one loop, which are of order `H+1`. -/
theorem finiteEta_loop (t : B → ℕ) (ht : ∀ i, y i ≠ 0 → t i = 0) (r h : R) {m : ℕ}
    (hm : H + 2 ≤ m) : G.finiteEta hH h X t (fun i => y i • r) m =
      G.finiteEta hH 0 X t (fun i => y i • r) m +
        ((H + 1).factorial : ℂ)⁻¹ • loopTotal X y G ⊗ₜ[ℂ] (h * r ^ (H + 1)) := by
  have h1 (k : ℕ) : G.etaOrder hH h X t (fun i => y i • r) k =
      G.etaOrder hH 0 X t (fun i => y i • r) k + ((k + 2).factorial : ℂ)⁻¹ •
        (∑ u : Fin (k + 2) → B, (∏ v, y (u v)) • loopPart G (X ∘ u)) ⊗ₜ[ℂ] (h * r ^ (k + 2)) := by
    rw [PairingData.etaOrder, PairingData.etaOrder, ← smul_add, sum_tmul,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    refine (wordBracket_loop G hH (X ∘ u) (fun p hp => (pairs_le (M := fun _ => True) G hβ hX
      (fun _ _ _ => trivial) u p hp).1) _ _ h).trans (congrArg _ ?_)
    rw [← smul_tmul', ← tmul_smul, ← mul_smul_comm]
    exact congrArg _ (congrArg _ (collect_even _ (t ∘ u) (y ∘ u) (fun v => ht (u v)) r))
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [PairingData.finiteEta, PairingData.finiteEta, Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_eq_single d (fun k _ hk => ?_)
    fun hd => absurd (Finset.mem_range.mpr (by omega)) hd)
  rw [Finset.sum_eq_zero fun u _ => smul_eq_zero_of_right _
    (loopPart_degree G hH (by omega) (X ∘ u)), zero_tmul, smul_zero]

/-- **Eta at one loop.** Without topological directions let the density `F` be the sum of the words
`X i` with the coefficients `y i`, with at most one letter of type `β` in each word. Then eta of
`F ⊗ r` is the sum of its value at `ħ = 0` and of the terms with one loop. -/
theorem eta_loop (hG : G.fields.Compatible) (P : Parameters R) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + 0) F) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)
    (hy : ∀ i, y i ≠ 0 → (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0))
    (hw : G.present X (fun i => y i • r) = G.localClass F ⊗ₜ[ℂ] r) :
    (G.eta hH hG P (G.coupling P hF hr he)).val =
      (G.eta hH hG (P.withLoop 0) (G.coupling (P.withLoop 0) hF hr he)).val +
        ((H + 1).factorial : ℂ)⁻¹ • loopTotal X y G ⊗ₜ[ℂ] (P.hbar * r ^ (H + 1)) := by
  let t (i : B) : ℕ := if (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0) then 0 else 1
  have ht (i) (hi : y i ≠ 0) : t i = 0 := ite_eq_left (hy i hi)
  have h0 : P.ideal ^ max P.bound (H + 2) = ⊥ :=
    P.nil_of_le (le_max_left P.bound (H + 2))
  have h1 (i) : (-1 : ℂ) ^ (JetWord.degree G.odd (X i) + t i) = (-1) ^ (H + 0) := by
    by_cases h : (-1 : ℂ) ^ JetWord.degree G.odd (X i) = (-1) ^ (H + 0)
    · rw [show t i = 0 from ite_eq_left h, add_zero, h]
    · rw [show t i = 1 from ite_eq_right h, pow_succ]
      rcases neg_one_pow_eq_or ℂ (JetWord.degree G.odd (X i)) with h2 | h2 <;>
        rcases neg_one_pow_eq_or ℂ (H + 0) with h3 | h3 <;> rw [h2, h3] at h ⊢ <;> simp at h ⊢
  have h2 (i) : y i • r ∈ P.ideal := (P.ideal.restrictScalars ℂ).smul_mem _ hr
  have h3 (i) : P.parity (y i • r) = (-1 : ℂ) ^ t i • y i • r := by
    by_cases hi : y i = 0
    · rw [hi, zero_smul, map_zero, smul_zero]
    · rw [ht i hi, map_smul, he, pow_zero, one_smul]
  rw [G.eta_eq hH hG P _ X t (fun i => y i • r) h0 h1 h2 h3 hw,
    G.eta_eq hH hG (P.withLoop 0) _ X t (fun i => y i • r) h0 h1 h2 h3 hw,
    finiteEta_loop y G hβ hX hH t ht r P.hbar (le_max_right _ _),
    show (P.withLoop 0).hbar = 0 from zero_smul _ _]

end OneLoop

section Eta

variable {ι κ : Type} {h r s : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool} {B : Set ι}
  [Fintype κ]

theorem degree_jetWord {ν : Type} {H n : ℕ} (odd : ν → Bool) (a : Fin (n + 1) → ν)
    (p : Fin (n + 1) → Fin H → ℕ) : JetWord.degree odd (jetWord a p) = oddTotal (odd ∘ a) := by
  rw [JetWord.degree, oddPlaces, Finset.card_filter, oddTotal]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if odd (a i) = true then 1 else 0) = (odd (a i)).toNat
  cases odd (a i) <;> rfl

/-- The part `(-1)^(r+s) ∑ b_i R^i` of a density on the defect, which is linear in the momenta, as a
finite sum of words with coefficients. Each word has at most one momentum and the parity of the
dimension of the defect. -/
structure MomentumWords (D : DefectData G o B) where
  Index : Type
  finite : Fintype Index
  len : Index → ℕ
  label : ∀ i, Fin (len i + 1) → Label ι (κ ⊕ κ) r
  order : ∀ i, Fin (len i + 1) → Fin h → ℕ
  coeff : Index → ℂ
  one : ∀ i a a', IsMomentum (label i a) → IsMomentum (label i a') → a = a'
  parity : ∀ i, coeff i ≠ 0 → (-1 : ℂ) ^ oddTotal ((line G o).odd ∘ label i) = (-1) ^ h
  value : ∑ i, coeff i • product (line G o).odd (label i) (order i) =
    (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i

attribute [instance] MomentumWords.finite

/-- Every density which is linear in the momenta has such words. -/
theorem exists_momentumWords (D : DefectData G o B) (hh : 0 < h) :
    Nonempty (MomentumWords D) := by
  let C (n : ℕ) (a : Fin n → Label ι (κ ⊕ κ) r) : Prop :=
    0 < n ∧ ∀ i j : Fin n, IsMomentum (a i) → IsMomentum (a j) → i = j
  have h1 : (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i ∈
      wordSpan (line G o).odd C := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    refine jet_mul_wordSpan _ _ _ (fun n b hb => ⟨n.succ_pos, ?_⟩) (adjoin_wordSpan _ _ (D.baseR i))
    have h0 (j : Fin (n + 1)) (hj : IsMomentum
        ((Fin.cons (.inr (.inr i)) b : Fin (n + 1) → Label ι (κ ⊕ κ) r) j)) : j = 0 := by
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hj (not_isMomentum (hb j))
    exact fun i j hi hj => (h0 i hi).trans (h0 j hj).symm
  let D' : DefectData G o B := ⟨D.R, 0, D.baseR, zero_mem _, D.parityR, Homogeneous.zero⟩
  have h2 : Homogeneous (line G o).odd (h + 0)
      ((-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i) := by
    have h3 := D'.density_parity (t := 0) hh
    rwa [show D'.density = (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i
      from add_zero _] at h3
  obtain ⟨w, hw⟩ := exists_words _ h1 h2
  have hl (i : w.index) : w.len i - 1 + 1 = w.len i := Nat.sub_add_cancel (w.good i).1
  have key (n m : ℕ) (hn : n = m) (a : Fin m → Label ι (κ ⊕ κ) r) (p : Fin m → Fin h → ℕ) :
      product (line G o).odd (a ∘ Fin.cast hn) (p ∘ Fin.cast hn) = product (line G o).odd a p ∧
        oddTotal ((line G o).odd ∘ a ∘ Fin.cast hn) = oddTotal ((line G o).odd ∘ a) := by
    subst hn
    exact ⟨rfl, rfl⟩
  exact ⟨{
    Index := w.index
    finite := w.finite
    len := fun i => w.len i - 1
    label := fun i => w.label i ∘ Fin.cast (hl i)
    order := fun i => w.order i ∘ Fin.cast (hl i)
    coeff := w.coeff
    one := fun i a a' ha ha' => Fin.cast_injective (hl i) ((w.good i).2 _ _ ha ha')
    parity := fun i _ => (congrArg _ (key _ _ (hl i) (w.label i) (w.order i)).2).trans (w.parity i)
    value := (Finset.sum_congr rfl fun i _ => congrArg _
      (key _ _ (hl i) (w.label i) (w.order i)).1).trans hw }⟩

namespace MomentumWords

variable {D : DefectData G o B} (W : MomentumWords D)

/-- **The terms with one loop**, from the brackets of `h+1` words. -/
def loops : In (line G o).odd h :=
  loopTotal (fun i => jetWord (W.label i) (W.order i)) W.coeff (line G o)

/-- Words without momenta do not contribute to the terms with one loop. -/
theorem loops_elim {J : Type} [Fintype J] {Y : J → JetWord (Label ι (κ ⊕ κ) r) h}
    (hY : ∀ i a, ¬IsMomentum ((Y i).label a)) (y : J → ℂ) :
    loopTotal (Sum.elim (fun i => jetWord (W.label i) (W.order i)) Y) (Sum.elim W.coeff y)
      (line G o) = W.loops := by
  let X := Sum.elim (fun i => jetWord (W.label i) (W.order i)) Y
  have hX (i : W.Index ⊕ J) (a b : Fin (X i).len) (ha : IsMomentum ((X i).label a))
      (hb : IsMomentum ((X i).label b)) : a = b := by
    rcases i with i | i
    · exact W.one i a b ha hb
    · exact absurd ha (hY i a)
  rw [loops, loopTotal, loopTotal]
  refine (Fintype.sum_of_injective (fun w : Fin (h + 1) → W.Index => Sum.inl ∘ w)
    (Sum.inl_injective.comp_left) _ _ (fun u hu => ?_) fun w => rfl).symm
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => by_contra fun h0 => hu ?_)
  have h2 := (pairs_le (M := fun i => i.isLeft = true) (line G o) line_ends hX (fun i a hi => ?_)
    u p fun h => h0 (by rw [h, map_zero])).2 (Finset.mem_filter.mp hp).2
  · exact ⟨fun v => (u v).getLeft (h2 v), funext fun v => by simp⟩
  · rcases i with w | i
    · rfl
    · exact absurd hi (hY i a)

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- Eta of the theory on the defect: the value at `ħ = 0` and the terms with one loop. -/
theorem line_eta (hh : 0 < h) (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    ((line G o).eta hh (line_compatible G o) P
      ((line G o).coupling P (D.density_parity (t := 0) hh) hx hx')).val =
    ((line G o).eta hh (line_compatible G o) (P.withLoop 0) ((line G o).coupling (P.withLoop 0)
      (D.density_parity (t := 0) hh) hx hx')).val +
        ((h + 1).factorial : ℂ)⁻¹ • W.loops ⊗ₜ[ℂ] (P.hbar * x ^ (h + 1)) := by
  obtain ⟨w, hw⟩ := exists_words _ (adjoin_wordSpan _ (baseLetters B) D.baseU) D.parityU
  have hY (i : {i : w.index // 0 < w.len i}) (a) : ¬IsMomentum ((w.input i).label a) :=
    not_isMomentum (w.good i.val a)
  rw [← W.loops_elim hY (fun i => w.coeff i.val)]
  refine eta_loop (β := IsMomentum) _ (line G o) line_ends ?_ hh (line_compatible G o) P _ hx hx'
    ?_ ?_
  · intro i a b ha hb
    rcases i with i | i
    · exact W.one i a b ha hb
    · exact absurd ha (hY i a)
  · intro i hi
    rcases i with i | i
    · exact (congrArg ((-1 : ℂ) ^ ·) (degree_jetWord _ _ _)).trans (W.parity i hi)
    · exact (line G o).degree_input w i
  · rw [DefectData.density, ← W.value, map_add, add_tmul, map_sum, sum_tmul]
    refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_
      (((line G o).present_input w x).trans
        (congrArg (fun y => (line G o).localClass y ⊗ₜ[ℂ] x) hw)))
    refine Finset.sum_congr rfl fun i _ => ?_
    change (line G o).wordClass (jetWord (W.label i) (W.order i)) ⊗ₜ[ℂ] (W.coeff i • x) = _
    rw [jetWord, PairingData.localClass_word, map_smul, tmul_smul, smul_tmul']

variable [Fintype ι] {F : Alg G.odd (h + r)}

/-- **The vector field on a holomorphic defect** for a density which is linear in the momenta, under
the condition `TreeCoupled`, by which only graphs with a single edge join the bulk to the defect in
the vector field. The first term is the class of the total charge of the density on the defect, the
second one is the sum of the terms with one loop. -/
theorem eta (hh : 0 < h) (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (0 + s)) F)
    (hG : G.fields.Compatible) (hm : TreeCoupled G F B) (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible h 0 o) hh hc (G.coupling P hF hx hx')
      ((line G o).coupling P (D.density_parity (t := 0) hh) hx hx')).val =
    (-1 : ℂ) ^ (h + r + (0 + s)) • (line G o).localClass
        (D.charge hc hF D.density) ⊗ₜ[ℂ] (x * x) +
      (((h + 1).factorial : ℂ)⁻¹ * PairingData.loopSign h) •
        W.loops ⊗ₜ[ℂ] (P.hbar * x ^ (h + 1)) := by
  have hE := D.density_parity (t := 0) hh
  let c := PairingData.loopSign (h + 0)
  have h1 := defectEta_tree G (cotangent h 0 o) P hG (cotangent_compatible h 0 o) hh hc hF hE
    (D.density_charged hm) hx hx' hx hx'
  have h2 := defectEta_tree G (cotangent h 0 o) (P.withLoop 0) hG (cotangent_compatible h 0 o) hh hc
    hF hE (D.density_charged hm) hx hx' hx hx'
  have h3 := D.eta_momentum_limit (P.withLoop 0) hx hx' hh hc hF hG hm (zero_smul _ _)
  have h4 := W.line_eta hh (P.withLoop c) hx hx'
  have h5 := (line G o).eta_paired_limit paired_fields hh (line_compatible G o)
    ((P.withLoop c).withLoop 0) hE hx hx' (zero_smul _ _)
  have h6 := (line G o).eta_paired_limit paired_fields hh (line_compatible G o)
    ((P.withLoop 0).withLoop c) hE hx hx' (by
      change c • (0 : ℂ) • P.hbar = 0
      rw [zero_smul, smul_zero])
  refine h1.trans ?_
  refine (congrArg (_ + ·) (h4.trans (congrArg (· + _) (h5.trans h6.symm)))).trans ?_
  rw [← add_assoc]
  refine congrArg₂ (· + ·) (h2.symm.trans h3) ?_
  change ((h + 1).factorial : ℂ)⁻¹ • W.loops ⊗ₜ[ℂ] ((c • P.hbar) * x ^ (h + 1)) = _
  rw [smul_mul_assoc, tmul_smul, smul_smul]
  rfl

/-- **The criterion for a holomorphic defect** with a density which is linear in the momenta. Let
the density `F` define a theory in the bulk, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑
b_i R^i + U` define a theory with a defect if and only if `𝒬 R^i = 0` for all `i`, `𝒬 U` is a total
derivative along the defect, up to a constant, and the terms with one loop cancel. -/
theorem consistent_iff (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F B) : Consistent G (cotangent h 0 o) F D.density ↔
      (∀ a, D.charge hc hb.homogeneous (D.R a) = 0) ∧
        (line G o).localClass (D.charge hc hb.homogeneous D.U) = 0 ∧ W.loops = 0 := by
  have h0 (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x) := W.eta hh hc hb.homogeneous hb.compatible hm P hx hx'
  rw [← and_assoc]
  constructor
  · intro he
    have h1 := D.class_zero (t := 0) he hc hm
    refine ⟨(D.class_zero_iff hc hb.homogeneous).mp h1, ?_⟩
    have hx := Parameters.coupling_mem (h + 3)
    have h3 := ((consistent_iff_eta (t := 0) hh hc hb.compatible (cotangent_compatible h 0 o)
      hb.homogeneous (D.density_parity hh)).mp he).2 _ _ _ hx rfl
    have h4 := (h0 _ _ _ hx rfl).symm.trans (congrArg Subtype.val h3)
    rw [h1, zero_tmul, smul_zero] at h4
    refine HolomorphicGauge.zero_of_tmul (HolomorphicGauge.parameter_ne_zero h)
      ((smul_eq_zero.mp ((zero_add _).symm.trans h4)).resolve_left ?_)
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
    unfold PairingData.loopSign
    split_ifs
    · exact pow_ne_zero _ (by norm_num)
    · exact one_ne_zero
  · rintro ⟨h1, h2⟩
    refine (consistent_iff_eta (t := 0) hh hc hb.compatible (cotangent_compatible h 0 o)
      hb.homogeneous (D.density_parity hh)).mpr ⟨hb, fun R _ _ P x hx hx' => Subtype.ext ?_⟩
    refine (h0 R P x hx hx').trans ?_
    rw [(D.class_zero_iff hc hb.homogeneous).mpr h1, h2, zero_tmul, zero_tmul, smul_zero, smul_zero,
      add_zero]
    rfl

end MomentumWords

end Eta

section Words

variable {ι α κ : Type} {h t r s n : ℕ} (G : PairingData ι (h + r) (t + s)) (o : κ → Bool)
  (g : α → Jet ι r)

/-- The gauge field `c^a` on the defect: the restriction of the field `(g a).1` of the bulk, with
the normal derivatives `(g a).2`. -/
def ghost (a : α) : Alg (line G o).odd h := jet _ (.inl (g a)) 0

/-- The field `Y^j` on the defect. -/
def matter (j : κ) : Alg (line G o).odd h := jet _ (.inr (.inl j)) 0

/-- The momentum `b_i` of the field `Y^i`. -/
def momentum (i : κ) : Alg (line G o).odd h := jet _ (.inr (.inr i)) 0

/-- The letters of the word `b_i c^a Y^j`, for `w = (i, a, j)`. -/
def letter (w : κ × α × κ) : Fin 3 → Label ι (κ ⊕ κ) r :=
  ![.inr (.inr w.1), .inl (g w.2.1), .inr (.inl w.2.2)]

variable (h) in
/-- The word `b_i c^a Y^j`. -/
def word (w : κ × α × κ) : JetWord (Label ι (κ ⊕ κ) r) h := jetWord (letter g w) fun _ => 0

theorem letter_momentum (w : κ × α × κ) (k : Fin 3) : IsMomentum (letter g w k) ↔ k = 0 := by
  fin_cases k <;> simp [letter, IsMomentum]

/-- The labels of the letters in some words `b_i c^a Y^j`. -/
def chainLetters (w : Fin (n + 1) → κ × α × κ) : Place h n → Label ι (κ ⊕ κ) r :=
  letters (fun v => .inr (.inr (w v).1)) (fun v => .inl (g (w v).2.1))
    fun v => .inr (.inl (w v).2.2)

end Words

section Loops

variable {ι α κ : Type} {h r s n : ℕ} (G : PairingData ι (h + r) (0 + s)) (o : κ → Bool)
  (g : α → Jet ι r)

/-- A closed loop of an even field on the defect with the free letters `c^(a v)`, without the
matrices of the coupling. -/
def loopValue (p : Pairings h n) (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → α) :
    In (line G o).odd h :=
  loopSign p σ (decide (Odd (h + 0 - 1))) false • rest (line G o) p fun v => .inl (g (a v))

/-- The sum over the closed paths of the permutation `σ`, with one matrix for each point, and with
the sign `-1` for the paths through odd fields. -/
def superCircuit [Fintype κ] (N : Fin (n + 1) → Matrix κ κ ℂ) (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  ∑ f : Fin (n + 1) → κ, (-1) ^ (o (f 0)).toNat * ∏ v, N v (f (σ v)) (f v)

variable {G o g} {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
  {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hg : ∀ a, G.odd (g a).1 = true)

include hJ hg

/-- A closed loop for given labels of the letters. It contributes if the momentum in each word is
that of the field in the next word. -/
theorem term_chain (hh : 0 < h) (hj : Joined p) (hc : p.val.card = n + 1)
    (hp : (graph p).Connected) (m f : Fin (n + 1) → κ) (a : Fin (n + 1) → α)
    (ho : ∀ v, o (m v) = o (f v)) : term (line G o) (chainLetters g fun v => (m v, a v, f v)) p =
      (if m = f ∘ σ then (-1) ^ (o (f 0)).toNat else 0 : ℂ) • loopValue G o g p σ a := by
  by_cases hm : m = f ∘ σ
  · subst hm
    have h0 (v : Fin (n + 1)) : o (f v) = o (f 0) := by
      obtain ⟨i, hi⟩ := (loop_cycle hJ hp 0 v).exists_nat_pow_eq
      rw [← hi]
      clear hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
        exact ho _
    have h1 (v : Fin (n + 1)) : (line G o).odd (.inr (.inr ((f ∘ σ) v))) =
        (o (f 0) ^^ decide (Odd (h + 0 - 1))) := congrArg (· ^^ _) (h0 _)
    have h2 (v : Fin (n + 1)) : (line G o).odd (.inl (g (a v))) = true := hg _
    have h3 (v : Fin (n + 1)) : (line G o).odd (.inr (.inl (f v))) = o (f 0) := h0 v
    have h4 : ∏ v, (line G o).pair (.inr (.inr ((f ∘ σ) v))) (.inr (.inl (f (σ v)))) = 1 :=
      Finset.prod_eq_one fun v _ => ite_eq_left rfl
    rw [chainLetters, term_loop _ hj hc, factor_loop (line G o) hJ (line_compatible G o) hh h1 h2
      h3, h4, one_mul, ite_eq_left rfl, loopValue, smul_smul]
    congr 1
    cases o (f 0)
    · rw [Bool.false_xor]
      simp
    · have h := loopSign_not hJ hp (decide (Odd (h + 0 - 1))) false
      rw [Bool.not_false] at h
      rw [Bool.true_xor, h]
      simp
  · rw [ite_eq_right hm, zero_smul]
    by_contra h0
    refine hm (funext fun v => ?_)
    have hl (u : Fin (n + 1)) (k : Fin 3) : chainLetters g (fun v => (m v, a v, f v))
        (site u k : Place h n) = ![.inr (.inr (m u)), .inl (g (a u)), .inr (.inl (f u))] k :=
      letters_site u k
    have h1 := label_mem p (J v)
    rw [hJ] at h1
    split_ifs at h1 with h2 <;> have h3 := term_pairs h0 h1 <;> rw [hl, hl] at h3 <;> by_contra h4
    · exact h3 (ite_eq_right fun h5 => h4 h5.symm)
    · exact h3 (ite_eq_right h4)

end Loops

section Sums

variable {ι α κ : Type} {h r s n : ℕ} (G : PairingData ι (h + r) (0 + s)) (o : κ → Bool)
  (g : α → Jet ι r) [Fintype α] [Fintype κ] (N : α → Matrix κ κ ℂ)

/-- The summand of a matching, summed over all words `b_i c^a Y^j` with the coefficients
`N_a(i, j)`. -/
def chain (p : Pairings h n) : In (line G o).odd h :=
  ∑ w : Fin (n + 1) → κ × α × κ, (∏ v, N (w v).2.1 (w v).1 (w v).2.2) •
    term (line G o) (chainLetters g w) p

/-- **The class of the terms with one loop**, from the brackets of `h+1` words `b_i c^a Y^j` with
the coefficients `N_a(i, j)`. -/
def loopClass : In (line G o).odd h :=
  loopTotal (word h g) (fun w => N w.2.1 w.1 w.2.2) (line G o)

variable {G o g N}

omit [Fintype α] [Fintype κ] in
/-- The momentum `b_i` is paired only with the field `Y^i`. -/
theorem matter_joined {p : Pairings h n} {w : Fin (n + 1) → κ × α × κ}
    (h0 : term (line G o) (chainLetters g w) p ≠ 0) : Joined p := by
  intro f hf
  have hp : (line G o).pair (chainLetters g w (ofLex f).1) (chainLetters g w (ofLex f).2) ≠ 0 :=
    term_pairs h0 hf
  rw [chainLetters, letters, letters] at hp
  generalize kind (ofLex f).1 = k at hp ⊢
  generalize kind (ofLex f).2 = l at hp ⊢
  fin_cases k <;> fin_cases l <;> simp at hp ⊢ <;> exact absurd rfl hp

/-- The class of the terms with one loop is the sum over the closed loops. -/
theorem loopClass_eq : loopClass G o g N =
    ∑ p : Pairings h h with p.val.card = h + 1 ∧ Joined p, chain G o g N p := by
  have h1 : loopClass G o g N = ∑ p : Pairings h h with p.val.card = h + 1, chain G o g N p := by
    change ∑ w : Fin (h + 1) → κ × α × κ, (∏ v, N (w v).2.1 (w v).1 (w v).2.2) •
      ∑ p : Pairings h h with p.val.card = h + 1, term (line G o) (chainLetters g w) p = _
    simp only [Finset.smul_sum]
    exact Finset.sum_comm
  rw [h1, ← Finset.filter_filter]
  symm
  refine Finset.sum_filter_of_ne fun p _ h0 => ?_
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact matter_joined (right_ne_zero_of_smul hw)

/-- **Closed loops as traces.** The value of a closed loop is a sum over the labels `a` of its free
letters, the gauge fields. It depends on the coupling by the sum over the closed paths of the
matrices `N_a`. -/
theorem chain_joined {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
    {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hg : ∀ a, G.odd (g a).1 = true)
    (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hh : 0 < h) (hj : Joined p)
    (hc : p.val.card = n + 1) (hp : (graph p).Connected) : chain G o g N p =
      ∑ a : Fin (n + 1) → α, superCircuit o (fun v => N (a v)) σ • loopValue G o g p σ a := by
  rw [chain, sum_words]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [superCircuit, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 (m : Fin (n + 1) → κ) : (∏ v, N (a v) (m v) (f v)) •
      term (line G o) (chainLetters g fun v => (m v, a v, f v)) p =
        (if m = f ∘ σ then (-1) ^ (o (f 0)).toNat * ∏ v, N (a v) (f (σ v)) (f v) else 0 : ℂ) •
          loopValue G o g p σ a := by
    by_cases h0 : ∏ v, N (a v) (m v) (f v) = 0
    · rw [h0, zero_smul]
      split_ifs with hm
      · subst hm
        rw [show ∏ v, N (a v) (f (σ v)) (f v) = 0 from h0, mul_zero, zero_smul]
      · rw [zero_smul]
    · rw [term_chain hJ hg hh hj hc hp m f a fun v =>
        hN _ _ _ (Finset.prod_ne_zero_iff.mp h0 v (Finset.mem_univ v)), smul_smul]
      congr 1
      split_ifs with hm
      · subst hm
        exact mul_comm _ _
      · exact mul_zero _
  simp only [h1]
  rw [Finset.sum_eq_single (f ∘ σ) (fun m _ hm => by rw [ite_eq_right hm, zero_smul])
    (fun h0 => absurd (Finset.mem_univ _) h0), ite_eq_left rfl]

end Sums

section SuperTrace

variable {κ : Type*} [Fintype κ] (o : κ → Bool)

/-- The supertrace of a matrix, for basis vectors with the parities `o`: the sum of the diagonal
entries, with the sign `-1` for the odd ones. -/
def superTrace : Matrix κ κ ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ j, (-1) ^ (o j).toNat * A j j
  map_add' A B := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_left_comm c]

theorem superTrace_apply (A : Matrix κ κ ℂ) :
    superTrace o A = ∑ j, (-1) ^ (o j).toNat * A j j := rfl

variable {o}

/-- The supertrace is symmetric, if one of the matrices is even. -/
theorem superTrace_comm {A B : Matrix κ κ ℂ} (hA : ∀ i j, A i j ≠ 0 → o i = o j) :
    superTrace o (A * B) = superTrace o (B * A) := by
  simp only [superTrace_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : A j k = 0
  · simp [h0]
  · rw [hA j k h0, mul_comm (A j k)]

/-- The bilinear form `Str(ρ(x) ρ(y))`. -/
def superForm {L : Type*} [AddCommGroup L] [Module ℂ L] (o : κ → Bool) (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) :
    LinearMap.BilinForm ℂ L :=
  ((LinearMap.mul ℂ (Matrix κ κ ℂ)).compr₂ (superTrace o)).compl₁₂ ρ ρ

theorem superForm_apply {L : Type*} [AddCommGroup L] [Module ℂ L] (ρ : L →ₗ[ℂ] Matrix κ κ ℂ)
    (x y : L) : superForm o ρ x y = superTrace o (ρ x * ρ y) := rfl

end SuperTrace

section DimensionOne

variable {ι α κ : Type} {r s : ℕ} {G : PairingData ι (1 + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ}

/-- **The terms with one loop in dimension one** are `-∑ Str(N_p N_q) [∂c^p c^q]`. -/
theorem loopClass_one (hg : ∀ a, G.odd (g a).1 = true) (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) :
    loopClass G o g N = -∑ p, ∑ q, superTrace o (N p * N q) •
      (line G o).localClass ((derivatives _ 1).D 0 (ghost G o g p) * ghost G o g q) := by
  obtain ⟨σ, J, hJ, h0, h1⟩ := BetaGamma.exists_swap BetaGamma.loop_joined BetaGamma.loop_card
  have hp : (graph BetaGamma.loop).Connected :=
    ((graph BetaGamma.loop).laman_two (H := 1) (T := 0) rfl).connected one_pos
      (two_pos.trans_eq BetaGamma.loop_card.symm)
  have hz : loopSign BetaGamma.loop σ false false = -1 := by
    rw [loopSign, Abelian.signs_eq, Fin.prod_univ_two, h0, h1]
    simp [Fin.prod_univ_three, Abelian.crossings_one hJ]
  have ht (M : Fin 2 → Matrix κ κ ℂ) : superCircuit o M σ = superTrace o (M 1 * M 0) := by
    rw [superCircuit, ← (finTwoArrowEquiv κ).symm.sum_comp, Fintype.sum_prod_type, superTrace_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two, h0, h1, mul_comm (M 1 i j)]
    rfl
  rw [loopClass_eq, Finset.sum_eq_single_of_mem BetaGamma.loop
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, BetaGamma.loop_card, BetaGamma.loop_joined⟩)
    fun p hp hn => ?_]
  · rw [chain_joined hJ hg hN one_pos BetaGamma.loop_joined BetaGamma.loop_card hp,
      ← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ht, superTrace_comm (hN _), loopValue, HolomorphicGauge.rest_loop,
      show decide (Odd (1 + 0 - 1)) = false by simp, hz, neg_one_smul, smul_neg]
    rfl
  · have hp := (Finset.mem_filter.mp hp).2
    exact absurd (BetaGamma.eq_loop hp.2 hp.1) hn

end DimensionOne

section Reverse

/-- In a product of elements which commute with `P`, one factor can be multiplied by `P`. -/
theorem prod_update {M : Type*} [Monoid M] {n : ℕ} (A : Fin n → M) (k : Fin n) {P : M}
    (h : ∀ v, Commute P (A v)) :
    (List.ofFn (Function.update A k (A k * P))).prod = (List.ofFn A).prod * P := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    induction k using Fin.cases with
    | zero =>
      have h1 : Commute P (List.ofFn fun i : Fin n => A i.succ).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact h _
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      rw [mul_assoc, h1.eq, mul_assoc]
    | succ k =>
      have h1 : (fun i : Fin n => Function.update A k.succ (A k.succ * P) i.succ) =
          Function.update (fun i => A i.succ) k (A k.succ * P) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp
        · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
      rw [h1, ih (fun i => A i.succ) k fun v => h _,
        Function.update_of_ne (Fin.succ_ne_zero k).symm, mul_assoc]

/-- For even matrices the sums over the closed paths of a cycle through all points and of the
inverse cycle are the supertraces of the products of the matrices in the two cyclic orders. -/
theorem superCircuit_cycle {κ : Type} [Fintype κ] {o : κ → Bool} {n : ℕ} (hn : 0 < n)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ u v, σ.SameCycle u v) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ N : Fin (n + 1) → Matrix κ κ ℂ,
      (∀ v i j, N v i j ≠ 0 → o i = o j) →
        superCircuit o N σ = superTrace o (List.ofFn (N ∘ τ)).prod ∧
          superCircuit o N σ⁻¹ = superTrace o (List.ofFn (N ∘ τ ∘ Fin.rev)).prod := by
  obtain ⟨τ, h⟩ := circuit_cycle hn hσ
  refine ⟨τ, fun N hN => ?_⟩
  -- one of the matrices is multiplied by the matrix `E` of the signs
  let E : Matrix κ κ ℂ := Matrix.diagonal fun j => (-1) ^ (o j).toNat
  let N' := Function.update N 0 (N 0 * E)
  have hE (v : Fin (n + 1)) : Commute E (N v) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : N v i j = 0
    · rw [h0, mul_zero, zero_mul]
    · rw [hN v i j h0, mul_comm]
  have h1 (ρ : Equiv.Perm (Fin (n + 1))) : superCircuit o N ρ = circuit N' ρ := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun v => N' v (f (ρ v)) (f v))]
    simp only [N', Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    rw [Matrix.mul_diagonal]
    ring
  have h2 (A : Matrix κ κ ℂ) : (A * E).trace = superTrace o A := by
    rw [Matrix.trace, superTrace_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
  have h3 (e : Fin (n + 1) ≃ Fin (n + 1)) : N' ∘ e =
      Function.update (N ∘ e) (e.symm 0) ((N ∘ e) (e.symm 0) * E) := by
    funext v
    by_cases hv : v = e.symm 0
    · subst hv
      simp [N']
    · rw [Function.update_of_ne hv, Function.comp_apply, Function.comp_apply]
      exact Function.update_of_ne
        (fun h' => hv (e.injective (h'.trans (e.apply_symm_apply 0).symm))) _ _
  have h4 (e : Fin (n + 1) ≃ Fin (n + 1)) :
      (List.ofFn (N' ∘ e)).prod.trace = superTrace o (List.ofFn (N ∘ e)).prod := by
    rw [h3, prod_update (N ∘ e) _ fun v => hE (e v), h2]
  refine ⟨?_, ?_⟩
  · rw [h1, (h N').1]
    exact h4 τ
  · rw [h1, (h N').2]
    exact h4 (Fin.revPerm.trans τ)

end Reverse

section Cancel

variable {ι α κ : Type} {h r s n : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} (hg : ∀ a, G.odd (g a).1 = true)

include hg

/-- The closed loop of an even field and the reversed loop are equal. -/
theorem loopValue_reverse {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
    {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hh : 0 < h) (hn : n = h)
    (hj : Joined p) (hc : p.val.card = n + 1) (hp : (graph p).Connected) (j : κ)
    (a : Fin (n + 1) → α) : loopValue G o g (reverse p) σ⁻¹ a = loopValue G o g p σ a := by
  obtain ⟨J', hJ'⟩ := reverse_label hJ
  have h1 := loop_reverse (line G o) hJ (line_compatible G o) hh hn hj hc hp
    (b := .inr (.inr j)) (f := .inr (.inl j)) (c := fun v => (.inl (g (a v)) : Label ι (κ ⊕ κ) r))
      (ite_eq_left rfl) fun v => hg (a v)
  have h2 : (line G o).odd (.inr (.inr j)) = (o j ^^ decide (Odd (h + 0 - 1))) := rfl
  have h3 : (line G o).odd (.inr (.inl j)) = o j := rfl
  rw [h2, h3] at h1
  rw [loopValue, loopValue]
  cases hoj : o j <;> rw [hoj] at h1
  · rwa [Bool.false_xor] at h1
  · have h4 := loopSign_not hJ hp (decide (Odd (h + 0 - 1))) false
    have h5 := loopSign_not hJ' (connected_move _ hp) (decide (Odd (h + 0 - 1))) false
    rw [Bool.not_false] at h4 h5
    rw [Bool.true_xor, h4, h5, neg_smul, neg_smul] at h1
    exact neg_injective h1

variable [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ} (hN : ∀ a i j, N a i j ≠ 0 → o i = o j)

include hN

/-- A closed loop and the reversed loop cancel, if the supertraces do. -/
theorem chain_cancel (hh : 0 < h) (hn : n = h) {p : Pairings h n} (hj : Joined p)
    (hc : p.val.card = n + 1) (hD : ∀ a : Fin (n + 1) → α,
      superTrace o (List.ofFn fun k => N (a k)).prod +
        superTrace o (List.ofFn fun k => N (a k.rev)).prod = 0) :
    chain G o g N p + chain G o g N (reverse p) = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
  · have h1 (q : Pairings h n) : chain G o g N q = 0 := Finset.sum_eq_zero fun w _ =>
      hκ.elim (w 0).1
    rw [h1, h1, add_zero]
  by_cases hL : (graph p).Laman h 0
  · have hp : (graph p).Connected := hL.connected hh (by omega)
    obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
    obtain ⟨J', hJ'⟩ := reverse_label hJ
    obtain ⟨τ, hτ⟩ := superCircuit_cycle (κ := κ) (o := o) (hn ▸ hh) (loop_cycle hJ hp)
    rw [chain_joined hJ hg hN hh hj hc hp, chain_joined hJ' hg hN hh (reverse_joined hj)
      (reverse_card.trans hc) (connected_move _ hp), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 := hτ (fun v => N (a v)) fun v => hN (a v)
    rw [loopValue_reverse hg hJ hh hn hj hc hp j, h1.1, h1.2, ← add_smul]
    exact smul_eq_zero_of_left (hD (a ∘ τ)) _
  · have h1 := HolomorphicGauge.term_off_laman (line G o) hL
    have h2 := HolomorphicGauge.reverse_off_laman (line G o) (line_compatible G o) hh hL
    simp only [chain, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]

/-- **The terms with one loop cancel**, if the supertrace of the product of `h+1` matrices changes
its sign when the order of the matrices is reversed. -/
theorem loopClass_zero (hh : 0 < h) (hD : ∀ a : Fin (h + 1) → α,
    superTrace o (List.ofFn fun k => N (a k)).prod +
      superTrace o (List.ofFn fun k => N (a k.rev)).prod = 0) : loopClass G o g N = 0 := by
  rw [loopClass_eq]
  have h1 (p : Pairings h h)
      (hp : p ∈ Finset.univ.filter fun p : Pairings h h => p.val.card = h + 1 ∧ Joined p) :=
    chain_cancel (G := G) hg hN hh rfl (Finset.mem_filter.mp hp).2.2
      (Finset.mem_filter.mp hp).2.1 hD
  refine Finset.sum_involution (fun p _ => reverse p) h1 (fun p hp h0 h' => h0 ?_) (fun p hp => ?_)
    fun p _ => reverse_twice
  · have h2 := h1 p hp
    rw [h', ← two_smul ℂ] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hp := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reverse_card.trans hp.1, reverse_joined hp.2⟩

end Cancel

section Density

variable {ι α κ : Type} {h t r s : ℕ} {G : PairingData ι (h + r) (t + s)} {o : κ → Bool}
  {g : α → Jet ι r} {B : Set ι}

theorem ghost_odd {a : α} (hg : G.odd (g a).1 = true) :
    Homogeneous (line G o).odd 1 (ghost G o g a) := by
  have h := homogeneous_jet (line G o).odd (.inl (g a) : Label ι (κ ⊕ κ) r) (0 : Fin h → ℕ)
  rwa [show (line G o).odd (.inl (g a)) = true from hg] at h

theorem matter_homogeneous (j : κ) : Homogeneous (line G o).odd (o j).toNat (matter G o j) :=
  homogeneous_jet _ _ _

variable [Fintype α] [Fintype κ]

variable (G o g) in
/-- The characteristics `R^i = ∑ N_a(i, j) c^a Y^j`. -/
def current (N : α → Matrix κ κ ℂ) (i : κ) : Alg (line G o).odd h :=
  bilin (fun a j => N a i j) (ghost G o g) (matter G o)

variable (G o g) in
/-- **The density on the defect**, `(-1)^(r+s) ∑ N_a(i, j) b_i c^a Y^j + U`. -/
def density (N : α → Matrix κ κ ℂ) (U : Alg (line G o).odd h) : Alg (line G o).odd h :=
  (-1 : ℂ) ^ (r + s) • ∑ i, momentum G o i * ∑ a, ∑ j, N a i j • (ghost G o g a * matter G o j) + U

variable {N : α → Matrix κ κ ℂ} {U : Alg (line G o).odd h} (hg : ∀ a, G.odd (g a).1 = true)
  (hB : ∀ a, (g a).1 ∈ B) (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + t) U)

/-- The density on the defect is linear in the momenta. -/
def data : DefectData G o B where
  R := current G o g N
  U := U
  baseR _ := bilin_mem _ _ fun a j _ => ⟨defectBase_bulk (g a) (hB a) 0, defectBase_field j 0⟩
  baseU := hU
  parityR i := Homogeneous.sum _ fun a _ => Homogeneous.sum _ fun j _ => by
    change Homogeneous _ _ (N a i j • (ghost G o g a * matter G o j))
    by_cases h0 : N a i j = 0
    · rw [h0, zero_smul]
      exact Homogeneous.zero
    · rw [hN a i j h0, add_comm]
      exact ((ghost_odd (hg a)).mul (matter_homogeneous j)).smul _
  parityU := hp

theorem data_density : (data hg hB hN hU hp).density = density G o g N U := rfl

end Density

section GaugeWords

variable {ι α κ : Type} {h r s : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} {B : Set ι} [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ}
  {U : Alg (line G o).odd h} (hg : ∀ a, G.odd (g a).1 = true) (hB : ∀ a, (g a).1 ∈ B)
  (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + 0) U)

/-- The words `b_i c^a Y^j` of the density. -/
def gaugeWords (hh : 0 < h) : MomentumWords (data hg hB hN hU hp) where
  Index := κ × α × κ
  finite := inferInstance
  len _ := 2
  label := letter g
  order _ _ := 0
  coeff w := (-1) ^ (r + s) * N w.2.1 w.1 w.2.2
  one w a a' ha ha' := ((letter_momentum g w a).mp ha).trans ((letter_momentum g w a').mp ha').symm
  parity w hw := by
    have h1 := Abelian.word_parity hh (o w.2.2)
    rw [oddTotal, Fin.sum_univ_three]
    change (-1 : ℂ) ^ ((o w.1 ^^ decide (Odd (h + 0 - 1))).toNat + (G.odd (g w.2.1).1).toNat +
      (o w.2.2).toNat) = _
    rw [hg, hN _ _ _ (right_ne_zero_of_mul hw)]
    exact h1
  value := by
    have h1 (w : κ × α × κ) : product (line G o).odd (letter g w) (fun _ => 0) =
        momentum G o w.1 * (ghost G o g w.2.1 * matter G o w.2.2) := by
      change momentum G o w.1 * (ghost G o g w.2.1 * (matter G o w.2.2 * 1)) = _
      rw [mul_one]
    change _ = (-1 : ℂ) ^ (r + s) • ∑ i, momentum G o i * ∑ a, ∑ j, N a i j •
      (ghost G o g a * matter G o j)
    simp only [h1, Fintype.sum_prod_type, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul]

theorem gaugeWords_loops (hh : 0 < h) : (gaugeWords hg hB hN hU hp hh).loops =
    ((-1 : ℂ) ^ (r + s)) ^ (h + 1) • loopClass G o g N := by
  have h1 (w : Fin (h + 1) → κ × α × κ) : ∏ v, (-1 : ℂ) ^ (r + s) * N (w v).2.1 (w v).1 (w v).2.2 =
      ((-1 : ℂ) ^ (r + s)) ^ (h + 1) * ∏ v, N (w v).2.1 (w v).1 (w v).2.2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [MomentumWords.loops, loopTotal, loopClass, loopTotal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]
  exact congrArg₂ (· • ·) (h1 w) rfl

end GaugeWords

section GaugeField

/-- The derivatives of a product of two odd letters and a third letter, in the third one and then in
the odd ones. -/
theorem partial_word {ν : Type} (odd : ν → Bool) {H : ℕ} {i j k i' j' k' : ν} (hi : odd i = true)
    (hj : odd j = true) (hi' : odd i' = true) (h1 : i ≠ k') (h2 : j ≠ k') :
    constant odd H (Operator.partialJet odd j' 0 (Operator.partialJet odd i' 0
      (Operator.partialJet odd k' 0 (jet odd i 0 * jet odd j 0 * jet odd k 0)))) =
        if k = k' then (if i = i' ∧ j = j' then 1 else 0) - (if i = j' ∧ j = i' then 1 else 0)
          else 0 := by
  have ht (k : ℕ) {i : ν} (hi : odd i = true) :
      twist odd k (jet odd i (0 : Fin H → ℕ)) = (-1 : ℂ) ^ k • jet odd i 0 := by
    rw [twist_homogeneous k (homogeneous_jet odd i 0), hi, Bool.toNat_true, mul_one]
  have h0 (a b : ν) : Operator.partialJet odd a 0 (jet odd b (0 : Fin H → ℕ)) =
      if b = a then 1 else 0 := by simp [partialJet_jet]
  have h3 : Operator.partialJet odd k' 0 (jet odd i 0 * jet odd j 0 * jet odd k (0 : Fin H → ℕ)) =
      if k = k' then jet odd i 0 * jet odd j 0 else 0 := by
    rw [partialJet_mul, partialJet_mul, h0, h0, h0, map_mul, ht _ hi, ht _ hj, ite_eq_right h1,
      ite_eq_right h2, smul_mul_smul_comm, negOne_sq, one_smul]
    simp
  by_cases hk : k = k'
  · have h4 : Operator.partialJet odd i' 0 (jet odd i 0 * jet odd j (0 : Fin H → ℕ)) =
        (if i = i' then jet odd j 0 else 0) - if j = i' then jet odd i 0 else 0 := by
      rw [partialJet_mul, h0, h0, ht _ hi, hi']
      by_cases h5 : i = i' <;> by_cases h6 : j = i' <;> simp [h5, h6, sub_eq_add_neg]
    have h5 (P : Prop) (a b : ν) : constant odd H (Operator.partialJet odd b 0
        (if P then jet odd a 0 else 0)) = if P ∧ a = b then 1 else 0 := by
      by_cases hP : P <;> by_cases hb : a = b <;> simp [h0, hP, hb]
    rw [h3, ite_eq_left hk, ite_eq_left hk, h4, map_sub, map_sub, h5, h5]
    simp only [and_comm]
  · rw [h3, ite_eq_right hk, ite_eq_right hk, map_zero, map_zero, map_zero]

variable {ι α κ : Type} {h t r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] {G : PairingData ι (h + r) (t + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}

/-- **A gauge field in the bulk.** Let `b_a` be a basis of the Lie algebra `L`. For each `a` let
`c^a` be the field `(g a).1` with the normal derivatives `(g a).2`. These jets are different and
odd, and their variation generated by the density `F` is `½ [c, c]`. -/
structure GaugeField (G : PairingData ι (h + r) (t + s)) (F : Alg G.odd (h + r))
    (b : Module.Basis α ℂ L) (g : α → Jet ι r) : Prop where
  injective : Function.Injective g
  odd : ∀ a, G.odd (g a).1 = true
  variation : ∀ a, iterD G.odd (Fin.append 0 (g a).2) (fieldVariation G F (g a).1) =
    (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (fun p => jet G.odd (g p).1 (Fin.append 0 (g p).2))
      (fun p => jet G.odd (g p).1 (Fin.append 0 (g p).2)) a

/-- The case of fields without derivatives. -/
theorem gaugeField_ghosts {c : α → ι} (hg : LocalOperator.Ghosts G F b c) :
    GaugeField G F b fun a => (c a, 0) where
  injective _ _ h := hg.injective (congrArg Prod.fst h)
  odd := hg.odd
  variation a := by
    have h0 : (Fin.append 0 0 : Fin (h + r) → ℕ) = 0 := Defect.Oriented.append_parts 0
    simp only [h0]
    rw [iterD_zero, hg.variation]

variable {g : α → Jet ι r} {o : κ → Bool} {B : Set ι}

/-- The total charge acts on the restricted gauge field as in the bulk, `𝒬 c = ½ [c, c]`. -/
theorem charge_ghost (hg : GaugeField G F b g) (D : DefectData G o B) (hc : 0 < r + s)
    (hF : Homogeneous G.odd (h + r + (t + s)) F) (a : α) : D.charge hc hF (ghost G o g a) =
      (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (ghost G o g) (ghost G o g) a := by
  have h1 (p : α) : restrictOp G (cotangent h t o) (jet G.odd (g p).1 (Fin.append 0 (g p).2)) =
      ghost G o g p := by
    have h2 : (Fin.append 0 (g p).2 : Fin (h + r) → ℕ) ∘ Fin.natAdd h = (g p).2 :=
      funext fun i => Fin.append_right _ _ i
    have h3 : (Fin.append 0 (g p).2 : Fin (h + r) → ℕ) ∘ Fin.castAdd r = 0 :=
      funext fun i => Fin.append_left _ _ i
    rw [restrictOp_jet, h2, h3]
    rfl
  rw [ghost, D.charge_bulk hc hF, hg.variation, map_smul]
  simp only [GaugeTheory.bracket, bilin, map_sum, map_smul, map_mul, h1]

omit [Fintype ι] in
/-- The products `c^p c^q Y^k` are linearly independent, up to the antisymmetry in `p` and `q`. -/
theorem trilin_eq_zero_iff [Fintype κ] (hg : Function.Injective g) (ho : ∀ a, G.odd (g a).1 = true)
    (T : α → α → κ → ℂ) : trilin T (ghost G o g) (ghost G o g) (matter G o) = 0 ↔
      ∀ p q k, T p q k = T q p k := by
  constructor
  · intro h0 p' q' k'
    have h1 := congrArg (fun x => constant (line G o).odd h (Operator.partialJet _ (.inl (g q')) 0
      (Operator.partialJet _ (.inl (g p')) 0 (Operator.partialJet _ (.inr (.inl k')) 0 x)))) h0
    have h2 (p q : α) (k : κ) : constant (line G o).odd h (Operator.partialJet _ (.inl (g q')) 0
        (Operator.partialJet _ (.inl (g p')) 0 (Operator.partialJet _ (.inr (.inl k')) 0
          (ghost G o g p * ghost G o g q * matter G o k)))) = if k = k' then
            (if p = p' ∧ q = q' then 1 else 0) - (if p = q' ∧ q = p' then 1 else 0) else 0 := by
      have ho' (a : α) : (line G o).odd (.inl (g a)) = true := ho a
      refine (partial_word (line G o).odd (ho' p) (ho' q) (ho' p') Sum.inl_ne_inr
        Sum.inl_ne_inr).trans ?_
      simp only [Sum.inr.injEq, Sum.inl.injEq, hg.eq_iff]
    simp only [trilin, map_sum, map_smul, h2, map_zero, smul_eq_mul, mul_ite, mul_zero, mul_sub,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at h1
    exact sub_eq_zero.mp h1
  · intro hT
    have h1 := trilin_swap T (ε := -1) (matter G o) fun p q =>
      anticommute (ghost_odd (o := o) (h := h) (ho p)) (ghost_odd (ho q))
    rw [show (fun q p r => T p q r) = T from funext fun p => funext fun q => funext fun k =>
      hT q p k] at h1
    linear_combination (norm := module) (2 : ℂ)⁻¹ • h1

variable [Fintype κ] (hg : GaugeField G F b g) (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hB : ∀ a, (g a).1 ∈ B)
  (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) {U : Alg (line G o).odd h}
  (hU : U ∈ defectBase G o B) (hp : Homogeneous (line G o).odd (h + t) U)

/-- The charge of the characteristics, `𝒬 R = ½ ρ([c, c]) Y - ρ(c) ρ(c) Y`. -/
theorem charge_current (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (t + s)) F) (i : κ) :
    (data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hF (current G o g (fun a => ρ (b a)) i) =
      trilin (fun p q k => (2 : ℂ)⁻¹ * ρ ⁅b p, b q⁆ i k - (ρ (b p) * ρ (b q)) i k)
        (ghost G o g) (ghost G o g) (matter G o) := by
  let D := data hg.odd hB (fun a => hρ (b a)) hU hp
  have hY (j : κ) : D.charge hc hF (matter G o j) = current G o g (fun a => ρ (b a)) j :=
    (D.charge_field hc hF j 0).trans (iterD_zero _ _)
  change D.charge hc hF (bilin _ _ _) = _
  rw [derivation_bilin _ _ (D.charge_mul hc hF) _ (ε := -1) fun p => by
    simpa using twist_homogeneous 1 (ghost_odd (hg.odd p))]
  simp only [charge_ghost hg D hc hF, hY, bilin_smul_left]
  have h1 : bilin (fun a j => ρ (b a) i j) (GaugeTheory.bracket b b (ghost G o g) (ghost G o g))
      (matter G o) = trilin (fun p q k => ρ ⁅b p, b q⁆ i k) (ghost G o g) (ghost G o g)
        (matter G o) := by
    refine (bilin_left _ _ _ _ _).trans (congrArg (fun k => trilin k _ _ _) ?_)
    funext p q k
    exact sum_coord b ((Matrix.entryLinearMap ℂ ℂ i k).comp ρ) ⁅b p, b q⁆
  have h2 : bilin (fun a j => ρ (b a) i j) (ghost G o g) (current G o g fun a => ρ (b a)) =
      trilin (fun p q k => (ρ (b p) * ρ (b q)) i k) (ghost G o g) (ghost G o g) (matter G o) :=
    (bilin_right _ _ _ _ _).trans (congrArg (fun k => trilin k _ _ _)
      (funext fun p => funext fun q => funext fun k => (Matrix.mul_apply ..).symm))
  rw [h1, h2, neg_one_smul, ← sub_eq_add_neg]
  simp only [trilin, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]

omit [Fintype α] in
/-- A linear map to matrices is a representation if it is one on a basis. -/
theorem representation_iff {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (b : Module.Basis α ℂ L) :
    (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ↔
      ∀ p q, ρ ⁅b p, b q⁆ = ρ (b p) * ρ (b q) - ρ (b q) * ρ (b p) := by
  refine ⟨fun h p q => h _ _, fun h => ?_⟩
  have h1 (p : α) (y : L) : ρ ⁅b p, y⁆ = ρ (b p) * ρ y - ρ y * ρ (b p) :=
    LinearMap.congr_fun (f := ρ ∘ₗ (LieAlgebra.ad ℂ L (b p) : L →ₗ[ℂ] L))
      (g := (LinearMap.mulLeft ℂ (ρ (b p)) - LinearMap.mulRight ℂ (ρ (b p))) ∘ₗ ρ) (b.ext (h p)) y
  intro x y
  have h2 : ρ ⁅y, x⁆ = ρ y * ρ x - ρ x * ρ y :=
    LinearMap.congr_fun (f := ρ ∘ₗ (LieAlgebra.ad ℂ L y : L →ₗ[ℂ] L))
      (g := (LinearMap.mulLeft ℂ (ρ y) - LinearMap.mulRight ℂ (ρ y)) ∘ₗ ρ) (b.ext fun p => by
        change ρ ⁅y, b p⁆ = ρ y * ρ (b p) - ρ (b p) * ρ y
        rw [← lie_skew, map_neg, h1, neg_sub]) x
  rw [← lie_skew, map_neg, h2, neg_sub]

/-- The characteristics are closed if and only if `ρ` is a representation. -/
theorem current_closed_iff (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (t + s)) F) :
    (∀ i, (data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hF
      (current G o g (fun a => ρ (b a)) i) = 0) ↔ ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := by
  rw [representation_iff b]
  simp only [charge_current hg, trilin_eq_zero_iff hg.injective hg.odd]
  constructor
  · intro h1 p q
    ext i k
    have h2 := h1 i p q k
    rw [← lie_skew (b q), map_neg, Matrix.neg_apply] at h2
    rw [Matrix.sub_apply]
    linear_combination h2
  · intro h1 i p q k
    rw [h1 p q, h1 q p, Matrix.sub_apply, Matrix.sub_apply]
    ring

end GaugeField

section Modules

variable {β₀ β₁ : Type} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M₀]
  [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀] [AddCommGroup M₁] [Module ℂ M₁]
  [LieRingModule L M₁] [LieModule ℂ L M₁] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

/-- The parities of the fields with values in `M₀ ⊕ M₁`: even for `M₀` and odd for `M₁`. -/
abbrev parity (β₀ β₁ : Type) : β₀ ⊕ β₁ → Bool := Sum.isRight

/-- The matrices of the action of `L` on `M₀ ⊕ M₁`. -/
def action : L →ₗ[ℂ] Matrix (β₀ ⊕ β₁) (β₀ ⊕ β₁) ℂ where
  toFun x := Matrix.fromBlocks (LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)) 0 0
    (LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x))
  map_add' x y := by simp only [map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' c x := by simp only [map_smul, Matrix.fromBlocks_smul, smul_zero, RingHom.id_apply]

theorem action_apply (x : L) : action m₀ m₁ x = Matrix.fromBlocks
    (LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)) 0 0
      (LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x)) := rfl

/-- The action preserves the parity. -/
theorem action_even (x : L) (i j : β₀ ⊕ β₁) (h : action m₀ m₁ x i j ≠ 0) :
    parity β₀ β₁ i = parity β₀ β₁ j := by
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · exact absurd rfl h
  · exact absurd rfl h
  · rfl

theorem action_lie (x y : L) : action m₀ m₁ ⁅x, y⁆ =
    action m₀ m₁ x * action m₀ m₁ y - action m₀ m₁ y * action m₀ m₁ x := by
  simp only [action_apply, Matrix.fromBlocks_multiply, LieHom.map_lie, Ring.lie_def, map_sub,
    LinearMap.toMatrix_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem superTrace_blocks (A : Matrix β₀ β₀ ℂ) (D : Matrix β₁ β₁ ℂ) :
    superTrace (parity β₀ β₁) (Matrix.fromBlocks A 0 0 D) = A.trace - D.trace := by
  rw [superTrace_apply, Fintype.sum_sum_type, Matrix.trace, Matrix.trace, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp

variable (M₀ M₁) in
/-- The difference `Tr_(M₀)(x_1 ⋯ x_n) - Tr_(M₁)(x_1 ⋯ x_n)` of the traces of a product. -/
def traceDifference {n : ℕ} (x : Fin n → L) : ℂ :=
  LinearMap.trace ℂ M₀ (List.ofFn fun k => LieModule.toEnd ℂ L M₀ (x k)).prod -
    LinearMap.trace ℂ M₁ (List.ofFn fun k => LieModule.toEnd ℂ L M₁ (x k)).prod

/-- The supertrace of a product of elements of `L` on `M₀ ⊕ M₁` is the difference of the traces. -/
theorem superTrace_action {n : ℕ} {dec : DecidableEq (β₀ ⊕ β₁)} (x : Fin n → L) :
    superTrace (parity β₀ β₁) (List.ofFn fun k => action m₀ m₁ (x k)).prod =
      traceDifference M₀ M₁ x := by
  obtain rfl : dec = instDecidableEqSum := Subsingleton.elim _ _
  have h (l : List L) : (l.map fun x => action m₀ m₁ x).prod = Matrix.fromBlocks
      (l.map fun x => LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)).prod 0 0
        (l.map fun x => LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x)).prod := by
    induction l with
    | nil => exact Matrix.fromBlocks_one.symm
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih, action_apply, Matrix.fromBlocks_multiply]
      simp
  have h1 := h (List.ofFn x)
  simp only [List.map_ofFn, Function.comp_def] at h1
  rw [h1, superTrace_blocks]
  exact congrArg₂ (· - ·) (HolomorphicGauge.trace_matrix m₀ _) (HolomorphicGauge.trace_matrix m₁ _)

/-- On `M₀ ⊕ M₁` the form `Str(x y)` is the difference of the trace forms. -/
theorem superForm_action : superForm (parity β₀ β₁) (action m₀ m₁) =
    LieModule.traceForm ℂ L M₀ - LieModule.traceForm ℂ L M₁ := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h := superTrace_action (dec := instDecidableEqSum) m₀ m₁ ![x, y]
  simp only [traceDifference, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  exact h

variable {ι α : Type} {h t r s : ℕ} [Fintype α] (G : PairingData ι (h + r) (t + s))
  (g : α → Jet ι r) (b : Module.Basis α ℂ L)

/-- **The density of the matter on the defect** in the representation `M₀ ⊕ M₁`,
`(-1)^(r+s) (∑ b_i [c, Y]^i + ∑ b'_i [c, Y']^i)`, with even fields `Y` in `M₀` and odd fields `Y'`
in `M₁`. -/
def matterDensity : Alg (line G (parity β₀ β₁)).odd h := (-1 : ℂ) ^ (r + s) •
  (∑ i, momentum G _ (.inl i) * GaugeTheory.bracket b m₀ (ghost G _ g) (matter G _ ∘ .inl) i +
    ∑ i, momentum G _ (.inr i) * GaugeTheory.bracket b m₁ (ghost G _ g) (matter G _ ∘ .inr) i)

theorem density_action : density G (parity β₀ β₁) g (fun a => action m₀ m₁ (b a)) 0 =
    matterDensity m₀ m₁ G g b := by
  have h1 (x : L) (i j : β₀) : action m₀ m₁ x (.inl i) (.inl j) = m₀.repr ⁅x, m₀ j⁆ i :=
    LinearMap.toMatrix_apply _ _ _ _ _
  have h2 (x : L) (i j : β₁) : action m₀ m₁ x (.inr i) (.inr j) = m₁.repr ⁅x, m₁ j⁆ i :=
    LinearMap.toMatrix_apply _ _ _ _ _
  have h3 (x : L) (i : β₀) (j : β₁) : action m₀ m₁ x (.inl i) (.inr j) = 0 := rfl
  have h4 (x : L) (i : β₁) (j : β₀) : action m₀ m₁ x (.inr i) (.inl j) = 0 := rfl
  simp only [density, matterDensity, add_zero, Fintype.sum_sum_type, h1, h2, h3, h4, zero_smul,
    Finset.sum_const_zero, zero_add]
  rfl

theorem matterDensity_parity (hg : ∀ a, G.odd (g a).1 = true) (hd : 0 < h + t) :
    Homogeneous (line G (parity β₀ β₁)).odd (h + t) (matterDensity m₀ m₁ G g b) := by
  rw [← density_action]
  exact (data (B := Set.univ) hg (fun _ => trivial) (fun a => action_even m₀ m₁ (b a)) (zero_mem _)
    Homogeneous.zero).density_parity hd

end Modules

section Bulk

variable {α : Type} {h t r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]

section Gauge

variable {β : Type} [Fintype β] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  (b : Module.Basis α ℂ L) (e : Module.Basis β ℂ V)
  {W : Alg (cotangentOdd (h + r) (t + s) (GaugeTheory.parity α β)) (h + r)}
  (hW : W ∈ baseJets (h + r) (t + s) (GaugeTheory.parity α β))
  (hB : (cotangent (h + r) (t + s) (GaugeTheory.parity α β)).Consistent
    (GaugeTheory.density b e W))

include hW hB

/-- The ghosts of a gauge theory of BF type are a gauge field. -/
theorem gaugeField_gauge :
    GaugeField (cotangent (h + r) (t + s) (GaugeTheory.parity α β)) (GaugeTheory.density b e W) b
      fun a => (.inl (.inl a), 0) := gaugeField_ghosts (LocalOperator.gauge_ghosts b e hW hB)

/-- A gauge theory of BF type and a defect on which there are no momenta of the bulk satisfy the
condition `TreeCoupled`. So only graphs with a single edge join the bulk to the defect in the vector
field. -/
theorem treeCoupled_gauge {B : Set ((α ⊕ β) ⊕ (α ⊕ β))} (hB' : B ⊆ Set.range Sum.inl) :
    TreeCoupled (cotangent (h + r) (t + s) (GaugeTheory.parity α β)) (GaugeTheory.density b e W)
      B := by
  rw [← GaugeTheory.density_data b e hW (GaugeTheory.extra_parity b e hB)]
  exact treeCoupled_density _ hB'

end Gauge

/-- The fields of a theory of Chern–Simons type are a gauge field. -/
theorem gaugeField_chernSimons {A : LinearMap.BilinForm ℂ L} (ho : Odd (h + r + (t + s)))
    (hA : A.Nondegenerate) (hs : A.IsSymm) (hi : ∀ x y z, A ⁅x, y⁆ z = A x ⁅y, z⁆)
    (b : Module.Basis α ℂ L) : GaugeField (ChernSimons.free ho hA b)
      (ChernSimons.density (h + r) A b) b fun a => (a, 0) :=
  gaugeField_ghosts (LocalOperator.chernSimons_ghosts ho hA hs hi b)

end Bulk

end ChiralDefect

open ChiralDefect

section Matrices

variable {ι α κ : Type} {h r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] [Fintype κ]

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) {o : κ → Bool} {B : Set ι}
  {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (hB : ∀ a, (g a).1 ∈ B) (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)
  {U : Alg (line G o).odd h} (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + 0) U) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F B)

include hh hm

/-- **The criterion for a holomorphic defect of any dimension.** Let the density `F` define a theory
in the bulk with a gauge field, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U`
define a theory with a defect if and only if `ρ` is a representation of `L`, `𝒬 U` is a total
derivative along the defect, up to a constant, and the terms with one loop cancel. -/
theorem holomorphicDefect_iff :
    Consistent G (cotangent h 0 o) F (density G o g (fun a => ρ (b a)) U) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (line G o).localClass
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0 ∧
          loopClass G o g (fun a => ρ (b a)) = 0 := by
  have hs : ((-1 : ℂ) ^ (r + s)) ^ (h + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  refine ((gaugeWords hg.odd hB (fun a => hρ (b a)) hU hp hh).consistent_iff hh hc hb hm).trans ?_
  rw [gaugeWords_loops, smul_eq_zero_iff_right hs,
    ← current_closed_iff hg ρ hB hρ hU hp hc hb.homogeneous]
  rfl

/-- **Holomorphic defects of any dimension.** Let the bulk be as in `holomorphicDefect_iff`. Let `ρ`
be a representation of `L` by even matrices and `𝒬 U` a total derivative along the defect, up to a
constant. For `x_0, …, x_h ∈ L` let the supertrace of `ρ(x_0) ⋯ ρ(x_h)` change its sign when the
order of the `x_k` is reversed. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U` define a theory with a
defect. -/
theorem holomorphicDefect (hr : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hQ : (line G o).localClass
      ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0)
    (hD : ∀ x : Fin (h + 1) → L, superTrace o (List.ofFn fun k => ρ (x k)).prod +
      superTrace o (List.ofFn fun k => ρ (x k.rev)).prod = 0) :
    Consistent G (cotangent h 0 o) F (density G o g (fun a => ρ (b a)) U) :=
  (holomorphicDefect_iff hg hB hρ hU hp hh hc hb hm).mpr
    ⟨hr, hQ, loopClass_zero hg.odd (fun a => hρ (b a)) hh fun a => hD (b ∘ a)⟩

end Holomorphic

section Chiral

variable {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) {o : κ → Bool} {B : Set ι}
  {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (hB : ∀ a, (g a).1 ∈ B) (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)
  {U : Alg (line G o).odd 1} (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (1 + 0) U) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F B)

include hm

/-- **The vector field on a holomorphic surface defect.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold. For any linear map `ρ` from `L` to the even
matrices,

  `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x² - ½ ∑ Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ⊗ ħ x²`,

where `E` is the density `(-1)^(r+s) ∑ b ρ(c) Y + U`, `𝒬` the total charge and `d` the dimension of
the bulk. -/
theorem chiralDefect_eta {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible 1 0 o) one_pos hc (G.coupling P hb.homogeneous hx hx')
      ((line G o).coupling P
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).density_parity one_pos) hx hx')).val =
      (-1 : ℂ) ^ (1 + r + (0 + s)) • (line G o).localClass ((data hg.odd hB (fun a => hρ (b a)) hU
        hp).charge hc hb.homogeneous (density G o g (fun a => ρ (b a)) U)) ⊗ₜ[ℂ] (x * x) -
          (2 : ℂ)⁻¹ • (∑ p, ∑ q, superForm o ρ (b p) (b q) • (line G o).localClass
            ((derivatives _ 1).D 0 (ghost G o g p) * ghost G o g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2) := by
  have h1 : ((1 + 1).factorial : ℂ)⁻¹ * PairingData.loopSign 1 = (2 : ℂ)⁻¹ := by
    rw [PairingData.loopSign]
    norm_num
  have h2 : ((-1 : ℂ) ^ (r + s)) ^ (1 + 1) = 1 := by
    rw [← pow_mul, mul_comm (r + s), pow_mul, neg_one_sq, one_pow]
  refine ((gaugeWords hg.odd hB (fun a => hρ (b a)) hU hp one_pos).eta one_pos hc hb.homogeneous
    hb.compatible hm P hx hx').trans ?_
  rw [gaugeWords_loops, h1, h2, one_smul, loopClass_one hg.odd fun a => hρ (b a), neg_tmul,
    smul_neg, ← sub_eq_add_neg]
  rfl

/-- **The criterion for a holomorphic surface defect.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U` define
a theory with a defect if and only if `ρ` is a representation of `L`, `𝒬 U` is a total derivative
along the defect, up to a constant, and `Str(ρ(x) ρ(y)) = 0` for all `x` and `y` in `L`. -/
theorem chiralDefect_iff :
    Consistent G (cotangent 1 0 o) F (density G o g (fun a => ρ (b a)) U) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (line G o).localClass
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0 ∧
          superForm o ρ = 0 := by
  rw [holomorphicDefect_iff hg hB hρ hU hp one_pos hc hb hm, loopClass_one hg.odd fun a => hρ (b a)]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have hi : Function.Injective fun a => (.inl (g a) : Label ι (κ ⊕ κ) r) :=
      Sum.inl_injective.comp hg.injective
    exact b.ext fun p => b.ext fun q =>
      HolomorphicGauge.symmetric_class (line G o) hi (fun a => hg.odd a)
      (fun p q => superTrace_comm (hρ (b p))) (neg_eq_zero.mp h) p q
  · have h1 (p q : α) : superTrace o (ρ (b p) * ρ (b q)) = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun h (b p)) (b q)
    simp only [h1, zero_smul, Finset.sum_const_zero, neg_zero]

end Chiral

end Matrices

section Matter

variable {ι α β₀ β₁ : Type} {h r s : ℕ} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype ι] [Fintype α] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hh hc hb hm

/-- **Holomorphic defects with matter.** Let the density `F` define a theory in the bulk with a
gauge field, and let `TreeCoupled` hold. Let the matter on the defect have even fields in `M₀` and
odd fields in `M₁`. For `x_0, …, x_h ∈ L` let `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` change its
sign when the order of the `x_k` is reversed. Then the bulk and the matter on the defect define a
theory with a defect. -/
theorem holomorphicMatter (hD : ∀ x : Fin (h + 1) → L,
    traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  rw [← density_action]
  refine holomorphicDefect hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩)
    (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hh hc hb hm (action_lie m₀ m₁)
    (by rw [map_zero, map_zero]) fun x => ?_
  exact (congrArg₂ (· + ·) (superTrace_action m₀ m₁ x) (superTrace_action m₀ m₁ _)).trans (hD x)

end Holomorphic

section Chiral

variable {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hc hb hm

/-- **Holomorphic surface defects with chiral matter.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold for the defect `ℂ`. Let the matter on the defect
have even fields in `M₀` and odd fields in `M₁`. The bulk and the matter on the defect define a
theory with a defect if and only if the trace forms of `M₀` and `M₁` are equal. -/
theorem chiralMatter_iff : Consistent G (cotangent 1 0 (parity β₀ β₁)) F
    (matterDensity m₀ m₁ G g b) ↔ LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ := by
  rw [← density_action, chiralDefect_iff hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩)
    (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc hb hm, superForm_action, sub_eq_zero,
    and_iff_right (action_lie m₀ m₁), map_zero, map_zero, and_iff_right rfl]

/-- **The anomaly of chiral matter on a surface defect.** Let the bulk be as in `chiralMatter_iff`.
For matter with even fields in `M₀` and odd fields in `M₁` the vector field on the defect is
`-½ ∑ (Tr_(M₀)(b_p b_q) - Tr_(M₁)(b_p b_q)) [∂c^p c^q] ⊗ ħ x²`. -/
theorem chiralMatter_eta {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible 1 0 _) one_pos hc (G.coupling P hb.homogeneous hx hx')
      ((line G (parity β₀ β₁)).coupling P (matterDensity_parity m₀ m₁ G g b hg.odd one_pos)
        hx hx')).val =
      -((2 : ℂ)⁻¹ • (∑ p, ∑ q, (LieModule.traceForm ℂ L M₀ (b p) (b q) -
        LieModule.traceForm ℂ L M₁ (b p) (b q)) • (line G (parity β₀ β₁)).localClass
          ((derivatives _ 1).D 0 (ghost G _ g p) * ghost G _ g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2)) := by
  have key {E : Alg (line G (parity β₀ β₁)).odd 1} (hE : Homogeneous _ (1 + 0) E)
      (h : density G (parity β₀ β₁) g (fun a => action m₀ m₁ (b a)) 0 = E) :
      (defectEta (cotangent_compatible 1 0 _) one_pos hc (G.coupling P hb.homogeneous hx hx')
        ((line G (parity β₀ β₁)).coupling P hE hx hx')).val =
      -((2 : ℂ)⁻¹ • (∑ p, ∑ q, (LieModule.traceForm ℂ L M₀ (b p) (b q) -
        LieModule.traceForm ℂ L M₁ (b p) (b q)) • (line G (parity β₀ β₁)).localClass
          ((derivatives _ 1).D 0 (ghost G _ g p) * ghost G _ g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2)) := by
    subst h
    have hB (a : α) : (g a).1 ∈ Set.range fun a => (g a).1 := ⟨a, rfl⟩
    have h0 := (DefectData.class_zero_iff _ hc hb.homogeneous).mpr
      ⟨(current_closed_iff hg (action m₀ m₁) hB (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc
        hb.homogeneous).mpr (action_lie m₀ m₁), (congrArg _ (map_zero _)).trans (map_zero _)⟩
    refine (chiralDefect_eta hg hB (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc hb hm P hx
      hx').trans ?_
    rw [← data_density hg.odd hB (fun a => action_even m₀ m₁ (b a)) (zero_mem _) Homogeneous.zero,
      h0, zero_tmul, smul_zero, superForm_action, zero_sub]
    rfl
  exact key _ (density_action m₀ m₁ G g b)

end Chiral

end Matter

section Traces

variable {ι α β₀ β₁ : Type} {h r s : ℕ} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype ι] [Fintype α] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hh hc hb hm

/-- **Matter in pairs.** Let the bulk be as in `holomorphicMatter`. Even and odd fields in the same
representation define a theory with a holomorphic defect of any dimension `h ≥ 1`. -/
theorem holomorphicMatter_pair (m₀' : Module.Basis β₁ ℂ M₀) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₀' G g b) :=
  holomorphicMatter m₀ m₀' hg hh hc hb hm fun x => by simp [traceDifference]

/-- **Self-dual matter.** Let the bulk be as in `holomorphicMatter`. Let `h` be even, and let `M₀`
and `M₁` have nondegenerate invariant bilinear forms. Then the matter defines a theory with a
holomorphic defect of dimension `h`. -/
theorem holomorphicMatter_selfdual (he : Even h) {K₀ : LinearMap.BilinForm ℂ M₀}
    (h₀ : K₀.Nondegenerate) (h₀' : ∀ (x : L) (v w : M₀), K₀ ⁅x, v⁆ w = -K₀ v ⁅x, w⁆)
    {K₁ : LinearMap.BilinForm ℂ M₁} (h₁ : K₁.Nondegenerate)
    (h₁' : ∀ (x : L) (v w : M₁), K₁ ⁅x, v⁆ w = -K₁ v ⁅x, w⁆) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  have := m₀.finiteDimensional_of_finite
  have := m₁.finiteDimensional_of_finite
  refine holomorphicMatter m₀ m₁ hg hh hc hb hm fun x => ?_
  have h2 := HolomorphicGauge.trace_antisymmetric h₀ (fun k => LieModule.toEnd ℂ L M₀ (x k))
    fun k => h₀' (x k)
  have h3 := HolomorphicGauge.trace_antisymmetric h₁ (fun k => LieModule.toEnd ℂ L M₁ (x k))
    fun k => h₁' (x k)
  rw [he.add_one.neg_one_pow] at h2 h3
  simp only [traceDifference, Function.comp_def] at h2 h3 ⊢
  linear_combination h2 - h3

end Holomorphic

/-- **The cubic anomaly.** Let the bulk be as in `holomorphicMatter`. For a holomorphic defect of
dimension two let `Tr_(M₀)(x³) = Tr_(M₁)(x³)` for all `x ∈ L`. Then the matter defines a theory with
a defect. -/
theorem holomorphicMatter_cubic {G : PairingData ι (2 + r) (0 + s)} {F : Alg G.odd (2 + r)}
    {b : Module.Basis α ℂ L} {g : α → Jet ι r} (hg : GaugeField G F b g) (hc : 0 < r + s)
    (hb : G.Consistent F) (hm : TreeCoupled G F (Set.range fun a => (g a).1))
    (h : ∀ x : L, LinearMap.trace ℂ M₀ (LieModule.toEnd ℂ L M₀ x ^ 3) =
      LinearMap.trace ℂ M₁ (LieModule.toEnd ℂ L M₁ x ^ 3)) :
    Consistent G (cotangent 2 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  refine holomorphicMatter m₀ m₁ hg two_pos hc hb hm fun x => ?_
  have h1 := HolomorphicGauge.trace_polarize (LieModule.toEnd ℂ L M₀ (x 0))
    (LieModule.toEnd ℂ L M₀ (x 1)) (LieModule.toEnd ℂ L M₀ (x 2))
  have h2 := HolomorphicGauge.trace_polarize (LieModule.toEnd ℂ L M₁ (x 0))
    (LieModule.toEnd ℂ L M₁ (x 1)) (LieModule.toEnd ℂ L M₁ (x 2))
  simp only [← map_add (LieModule.toEnd ℂ L M₁)] at h2
  simp only [← map_add (LieModule.toEnd ℂ L M₀), h] at h1
  let A₀ := LieModule.toEnd ℂ L M₀
  let A₁ := LieModule.toEnd ℂ L M₁
  have h3 (y : Fin 3 → L) : traceDifference M₀ M₁ y =
      LinearMap.trace ℂ M₀ (A₀ (y 0) * A₀ (y 1) * A₀ (y 2)) -
        LinearMap.trace ℂ M₁ (A₁ (y 0) * A₁ (y 1) * A₁ (y 2)) := by
    simp [A₀, A₁, traceDifference, List.ofFn_succ, mul_assoc]
  refine (congrArg₂ (· + ·) (h3 x) (h3 (x ∘ Fin.rev))).trans ?_
  change _ - _ + (LinearMap.trace ℂ M₀ (A₀ (x 2) * A₀ (x 1) * A₀ (x 0)) -
    LinearMap.trace ℂ M₁ (A₁ (x 2) * A₁ (x 1) * A₁ (x 0))) = 0
  linear_combination (3 : ℂ)⁻¹ * h1 - (3 : ℂ)⁻¹ * h2

end Traces

section Bulk

variable {α β β₀ β₁ : Type} {h r s : ℕ} {L V M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype α] [Fintype β] [Fintype β₀] [Fintype β₁] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) (m₀ : Module.Basis β₀ ℂ M₀) (m₁ : Module.Basis β₁ ℂ M₁)

omit [Fintype α] [Fintype β] in
theorem ChiralDefect.ghosts_base :
    (Set.range fun a : α => ((.inl (.inl a), 0) : Jet ((α ⊕ β) ⊕ (α ⊕ β)) r).1) ⊆
      Set.range Sum.inl := by
  rintro _ ⟨a, rfl⟩
  exact ⟨.inl a, rfl⟩

omit [LieModule ℂ L V] in
/-- **Gauge theories of BF type with chiral matter on a surface defect.** Let the density
`½ b[c, c] + b[c, X] + W` define a theory in the bulk, for example as in `gauge_iff`. It defines a
theory with chiral matter in `M₀` and `M₁` on the defect `ℂ` if and only if the trace forms of `M₀`
and `M₁` are equal. -/
theorem gauge_chiralMatter_iff (hc : 0 < r + s)
    {W : Alg (cotangentOdd (1 + r) (0 + s) (GaugeTheory.parity α β)) (1 + r)}
    (hW : W ∈ baseJets (1 + r) (0 + s) (GaugeTheory.parity α β))
    (hb : (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)).Consistent
      (GaugeTheory.density b e W)) :
    Consistent (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)) (cotangent 1 0 (parity β₀ β₁))
      (GaugeTheory.density b e W) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  chiralMatter_iff m₀ m₁ (gaugeField_gauge b e hW hb) hc hb
    (treeCoupled_gauge b e hW hb ghosts_base)

/-- **BF theory with matter in the bulk and chiral matter on a surface defect.** Let there be a
topological direction normal to the defect. The density `½ b[c, c] + b[c, X]` defines a theory with
chiral matter in `M₀` and `M₁` on the defect `ℂ` if and only if the trace forms of `M₀` and `M₁` are
equal. -/
theorem gauge_chiralMatter (hs : 1 ≤ s) :
    Consistent (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)) (cotangent 1 0 (parity β₀ β₁))
      (GaugeTheory.density b e 0) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  gauge_chiralMatter_iff b e m₀ m₁ (by omega) (zero_mem _) (gauge_matter b e (by omega))

omit [LieModule ℂ L V] in
/-- **Gauge theories of BF type with matter on a holomorphic defect** of any dimension `h ≥ 1`. Let
the density `½ b[c, c] + b[c, X] + W` define a theory in the bulk. It defines a theory with matter
in `M₀` and `M₁` on the defect `ℂ^h` if `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` changes its sign
when the order of the `x_k` is reversed. -/
theorem gauge_holomorphicMatter (hh : 0 < h) (hc : 0 < r + s)
    {W : Alg (cotangentOdd (h + r) (0 + s) (GaugeTheory.parity α β)) (h + r)}
    (hW : W ∈ baseJets (h + r) (0 + s) (GaugeTheory.parity α β))
    (hb : (cotangent (h + r) (0 + s) (GaugeTheory.parity α β)).Consistent
      (GaugeTheory.density b e W))
    (hD : ∀ x : Fin (h + 1) → L,
      traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent (cotangent (h + r) (0 + s) (GaugeTheory.parity α β)) (cotangent h 0 (parity β₀ β₁))
      (GaugeTheory.density b e W) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) :=
  holomorphicMatter m₀ m₁ (gaugeField_gauge b e hW hb) hh hc hb
    (treeCoupled_gauge b e hW hb ghosts_base) hD

variable {A : LinearMap.BilinForm ℂ L} (hs : 2 ≤ s) (hA : A.Nondegenerate) (hA' : A.IsSymm)
  (hi : ∀ x y z, A ⁅x, y⁆ z = A x ⁅y, z⁆)

include hs hA' hi

/-- **Theories of Chern–Simons type with chiral matter on a surface defect.** Let there be at least
two topological directions normal to the defect `ℂ`. The matter in `M₀` and `M₁` defines a theory
with a defect if and only if the trace forms of `M₀` and `M₁` are equal. -/
theorem chernSimons_chiralMatter (ho : Odd (1 + r + (0 + s))) :
    Consistent (ChernSimons.free ho hA b) (cotangent 1 0 (parity β₀ β₁))
      (ChernSimons.density (1 + r) A b) (matterDensity m₀ m₁ _ (fun a => (a, 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  chiralMatter_iff m₀ m₁ (gaugeField_chernSimons ho hA hA' hi b) (by omega)
    (chernSimons (by omega) ho hA hA' hi b) (.inl hs)

/-- **Theories of Chern–Simons type with matter on a holomorphic defect** of any dimension `h ≥ 1`.
Let there be at least two topological directions normal to the defect. The matter in `M₀` and `M₁`
defines a theory with a defect if `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` changes its sign when
the order of the `x_k` is reversed. -/
theorem chernSimons_holomorphicMatter (hh : 0 < h) (ho : Odd (h + r + (0 + s)))
    (hD : ∀ x : Fin (h + 1) → L,
      traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent (ChernSimons.free ho hA b) (cotangent h 0 (parity β₀ β₁))
      (ChernSimons.density (h + r) A b) (matterDensity m₀ m₁ _ (fun a => (a, 0)) b) :=
  holomorphicMatter m₀ m₁ (gaugeField_chernSimons ho hA hA' hi b) hh (by omega)
    (chernSimons (by omega) ho hA hA' hi b) (.inl hs) hD

end Bulk

section Charges

variable {ι α κ : Type} {r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] [Fintype κ] [DecidableEq κ] {G : PairingData ι (1 + r) (0 + s)}
  {F : Alg G.odd (1 + r)}

/-- **Charged chiral fields.** Let the bulk be as in `chiralMatter_iff`. Let the fields `Y^j` on the
defect have the parities `o j` and the weights `w j`, linear forms on `L`. The density
`(-1)^(r+s) ∑ b_j w_j(c) Y^j` defines a theory with a defect if and only if the `w j` vanish on the
brackets of `L` and `∑ (-1)^(o j) w_j(x) w_j(y) = 0` for all `x` and `y`. -/
theorem chiralWeights_iff {b : Module.Basis α ℂ L} {g : α → Jet ι r} (hg : GaugeField G F b g)
    (hc : 0 < r + s) (hb : G.Consistent F) (hm : TreeCoupled G F (Set.range fun a => (g a).1))
    (o : κ → Bool) (w : κ → L →ₗ[ℂ] ℂ) : Consistent G (cotangent 1 0 o) F
      (density G o g (fun a => Matrix.diagonal fun j => w j (b a)) 0) ↔
        (∀ j, ∀ x y : L, w j ⁅x, y⁆ = 0) ∧
          ∀ x y, ∑ j, (-1) ^ (o j).toNat * (w j x * w j y) = 0 := by
  let ρ : L →ₗ[ℂ] Matrix κ κ ℂ := (Matrix.diagonalLinearMap κ ℂ ℂ) ∘ₗ LinearMap.pi w
  have h1 (x : L) : ρ x = Matrix.diagonal fun j => w j x := rfl
  have hρ (x : L) (i j : κ) (h : ρ x i j ≠ 0) : o i = o j := by
    by_contra h0
    exact h (Matrix.diagonal_apply_ne _ fun h1 => h0 (congrArg o h1))
  refine (chiralDefect_iff (ρ := ρ) hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩) hρ
    (zero_mem _) Homogeneous.zero hc hb hm).trans ?_
  rw [map_zero, map_zero, and_iff_right rfl]
  refine and_congr ⟨fun h j x y => ?_, fun h x y => ?_⟩ ⟨fun h x y => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrFun (h x y) j) j
    rw [h1, h1, h1, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h2
    rw [h2]
    ring
  · rw [h1, h1, h1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [h, mul_comm (w _ x), sub_self]
    exact Matrix.diagonal_zero
  · have h2 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [superForm_apply, h1, h1, Matrix.diagonal_mul_diagonal, superTrace_apply] at h2
    simpa only [Matrix.diagonal_apply_eq, LinearMap.zero_apply] using h2
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [superForm_apply, h1, h1, Matrix.diagonal_mul_diagonal, superTrace_apply]
    simpa only [Matrix.diagonal_apply_eq, LinearMap.zero_apply] using h x y

/-- **An abelian gauge field.** Let the bulk be as in `chiralMatter_iff`, with `L` one-dimensional.
Chiral fields of charges `q_j` and parities `o j` define a theory with a defect if and only if
`∑ (-1)^(o j) q_j² = 0`. -/
theorem chiralCharges_iff {b : Module.Basis Unit ℂ L} {g : Unit → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (o : κ → Bool) (q : κ → ℂ) :
    Consistent G (cotangent 1 0 o) F (density G o g (fun _ => Matrix.diagonal q) 0) ↔
      ∑ j, (-1) ^ (o j).toNat * q j ^ 2 = 0 := by
  have h1 (x : L) : x = b.repr x () • b () := by
    conv_lhs => rw [← b.sum_repr x, Fintype.sum_unique]
  have h := chiralWeights_iff hg hc hb hm o fun j => q j • b.coord ()
  have h2 (j : κ) (a : Unit) : (q j • b.coord ()) (b a) = q j := by simp
  simp only [h2] at h
  refine h.trans ⟨fun h' => ?_, fun h' => ⟨fun j x y => ?_, fun x y => ?_⟩⟩
  · simpa only [h2, ← pow_two] using h'.2 (b ()) (b ())
  · rw [h1 x, h1 y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, map_zero]
  · have h3 : ∑ j, (-1) ^ (o j).toNat * ((q j • b.coord ()) x * (q j • b.coord ()) y) =
        b.repr x () * b.repr y () * ∑ j, (-1) ^ (o j).toNat * q j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      ring
    rw [h3, h', mul_zero]

/-- **One charged field.** Let the bulk be as in `chiralMatter_iff`, with `L` one-dimensional. One
chiral field of charge `q ≠ 0`, for example one `βγ` system of charge one, does not define a theory
with a defect. -/
theorem chiralCharge_single {b : Module.Basis Unit ℂ L} {g : Unit → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (o : Unit → Bool) {q : Unit → ℂ}
    (hq : q () ≠ 0) :
    ¬Consistent G (cotangent 1 0 o) F (density G o g (fun _ => Matrix.diagonal q) 0) := by
  refine (chiralCharges_iff hg hc hb hm o q).not.mpr ?_
  rw [Fintype.sum_unique]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq)

end Charges

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α n : Type} {r s : ℕ} [Fintype α] [Fintype ι] [Fintype n]
  {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)}

/-- The action of `gl_n` on `N₀ + N₁` copies of the fundamental representation. -/
def ChiralDefect.flavors (n : Type) (N₀ N₁ : ℕ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × (Fin N₀ ⊕ Fin N₁)) (n × (Fin N₀ ⊕ Fin N₁)) ℂ where
  toFun x := Matrix.blockDiagonal fun _ => x
  map_add' _ _ := Matrix.blockDiagonal_add _ _
  map_smul' c _ := Matrix.blockDiagonal_smul c _

theorem ChiralDefect.flavors_apply (n : Type) (N₀ N₁ : ℕ) (x : Matrix n n ℂ) :
    flavors n N₀ N₁ x = Matrix.blockDiagonal fun _ : Fin N₀ ⊕ Fin N₁ => x := rfl

/-- The parities of the fields with values in these copies: even for the first `N₀`. -/
abbrev ChiralDefect.flavorParity (n : Type) (N₀ N₁ : ℕ) (j : n × (Fin N₀ ⊕ Fin N₁)) : Bool :=
  j.2.isRight

/-- The form `Str(x y)` on the copies is `(N₀ - N₁) tr(x y)`. -/
theorem ChiralDefect.superForm_flavors (N₀ N₁ : ℕ) (x y : Matrix n n ℂ) :
    superForm (flavorParity n N₀ N₁) (flavors n N₀ N₁) x y =
      ((N₀ : ℂ) - N₁) * (x * y).trace := by
  rw [superForm_apply, flavors_apply, flavors_apply, ← Matrix.blockDiagonal_mul, superTrace_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply_eq, Fintype.sum_sum_type, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [flavorParity]
  ring

/-- **Chiral fields in the fundamental representation of `gl_n`.** Let the bulk be as in
`chiralMatter_iff`, with `L = gl_n` and `n ≥ 1`. On the defect let there be `N₀` copies of even
fields and `N₁` copies of odd fields in the fundamental representation. They define a theory with a
defect if and only if `N₀ = N₁`. -/
theorem chiralFlavors_iff [Nonempty n] {b : Module.Basis α ℂ (Matrix n n ℂ)} {g : α → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (N₀ N₁ : ℕ) :
    Consistent G (cotangent 1 0 (flavorParity n N₀ N₁)) F
      (density G _ g (fun a => flavors n N₀ N₁ (b a)) 0) ↔ N₀ = N₁ := by
  have hρ (x : Matrix n n ℂ) (i j : n × (Fin N₀ ⊕ Fin N₁)) (h : flavors n N₀ N₁ x i j ≠ 0) :
      flavorParity n N₀ N₁ i = flavorParity n N₀ N₁ j := by
    by_contra h0
    refine h ((congrFun (congrFun (flavors_apply n N₀ N₁ x) i) j).trans ?_)
    exact Matrix.blockDiagonal_apply_ne (fun _ => x) i.1 j.1 fun h1 => h0 (congrArg Sum.isRight h1)
  have hr (x y : Matrix n n ℂ) : flavors n N₀ N₁ ⁅x, y⁆ = flavors n N₀ N₁ x * flavors n N₀ N₁ y -
      flavors n N₀ N₁ y * flavors n N₀ N₁ x := by
    simp only [flavors_apply]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_sub]
    rfl
  rw [chiralDefect_iff hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩) hρ (zero_mem _)
    Homogeneous.zero hc hb hm, map_zero, map_zero, and_iff_right hr, and_iff_right rfl]
  constructor
  · intro h
    have h2 := (superForm_flavors N₀ N₁ 1 1).symm.trans
      (LinearMap.congr_fun (LinearMap.congr_fun h 1) 1)
    rw [mul_one, Matrix.trace_one] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact_mod_cast sub_eq_zero.mp h3
  · rintro rfl
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [superForm_flavors, sub_self, zero_mul]
    rfl

variable [DecidableEq n] [Nonempty n] {k l : ℂ}

/-- **Four-dimensional Chern–Simons theory of `gl_n` with chiral fields** on the holomorphic plane
at a point of the topological plane, `(H,T) = (1,2)`. With `N₀` copies of even fields and `N₁`
copies of odd fields in the fundamental representation it is a theory if and only if `N₀ = N₁`. -/
theorem chernSimons_chiralFlavors (hk : k ≠ 0) (hl : k + Fintype.card n * l ≠ 0)
    (b : Module.Basis α ℂ (Matrix n n ℂ)) (N₀ N₁ : ℕ) :
    Consistent (r := 0) (t := 0) (s := 2) (ChernSimons.free (H := 1 + 0) (T := 0 + 2) (by decide)
      (ChernSimons.matrixForm_nondegenerate hk hl) b) (cotangent 1 0 (flavorParity n N₀ N₁))
        (ChernSimons.density (1 + 0) (ChernSimons.matrixForm k l) b)
          (density _ _ (fun a => (a, 0)) (fun a => flavors n N₀ N₁ (b a)) 0) ↔ N₀ = N₁ :=
  chiralFlavors_iff (gaugeField_chernSimons _ _ ChernSimons.matrixForm_symm
    ChernSimons.matrixForm_invariant b) (by decide) (chernSimons_gl le_rfl (by decide) hk hl b)
      (.inl le_rfl) N₀ N₁

/-- One `βγ` system in the fundamental representation of `gl_n`, for `n = 1` of charge one, on the
holomorphic plane in four-dimensional Chern–Simons theory does not define a theory. -/
theorem chernSimons_chiral_single (hk : k ≠ 0) (hl : k + Fintype.card n * l ≠ 0)
    (b : Module.Basis α ℂ (Matrix n n ℂ)) :
    ¬Consistent (r := 0) (t := 0) (s := 2) (ChernSimons.free (H := 1 + 0) (T := 0 + 2) (by decide)
      (ChernSimons.matrixForm_nondegenerate hk hl) b) (cotangent 1 0 (flavorParity n 1 0))
        (ChernSimons.density (1 + 0) (ChernSimons.matrixForm k l) b)
          (density _ _ (fun a => (a, 0)) (fun a => flavors n 1 0 (b a)) 0) :=
  (chernSimons_chiralFlavors hk hl b 1 0).not.mpr one_ne_zero

end GeneralLinear

end HTProof.Pairing.Examples
end
