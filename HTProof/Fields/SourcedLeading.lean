module

public import HTProof.Defect.Theory
public import HTProof.Fields.EtaLastOrder
public import HTProof.Fields.PlaneWaveAdditive
public import HTProof.Fields.SourcedBackground

/-!
# Backgrounds in the last order, for every theory in the bulk

Layer F, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the
defect is `ℂ^h × ℝ^t`, with `h+t > 0` and `r+s > 0`. As in `SourcedBackground.lean`, a term `e O` of
the bulk action consists of an operator `O` of the bulk and a background `e` with a source `f` on
the defect. In that file the letters of the operators `O` are paired only with the letters of one
type, for example with the momenta. Here the theory `G` in the bulk and its coupling `g` are
arbitrary. For example a field can be paired with itself, as the gauge field in Chern–Simons theory.
Instead the coefficients of the terms `e O` are in the last order: their products with all small
parameters are zero.

**The couplings.** Let `𝔪` be the ideal of the parameters, and let the couplings `g` in the bulk and
`δ` on the defect have coefficients in `𝔪`. For `m` in a finite set `M` let `O_m` be any operator of
the bulk of the parity `h+t+1`, and let `j_m` be an even element of `𝔪` with `j_m 𝔪 = 0`.

* In the bulk one adds the terms `e_m O_m ⊗ j_m` to `g`, with the backgrounds `e_m = e_(m,∅)`
  (`leadingCoupling`).
* On the defect one adds the sources `∑_(m,n) ∂^n f_m ⊗ k_(m,n)` to `δ` (`sourceCoupling`). Here
  `∂^n` are derivatives normal to the defect, and the even parameters `k_(m,n)` need not be small.

**The theorems.** Let `[ ]` be the class of the restriction to the defect, modulo total derivatives
along the defect and constants.

* `bulkEta_leading`: the vector field in the bulk does not change, `η(g + ∑ e_m O_m ⊗ j_m) = η(g)`.
* `eta_leading`: the vector field on the coupling of the defect is
  `η_Y(g, δ) + (-1)^d ∑_(m,n) [∂^n O_m] ⊗ j_m k_(m,n)`.
* `solution_leading_iff`: so the couplings define a theory with a defect if and only if `η(g) = 0`
  and this expression is zero.
* `solution_leading`: if `η(g) = 0`, an anomaly `η_Y(g, δ) = ∑_m [O_m] ⊗ j_m` of the defect is
  cancelled by the terms `e_m O_m ⊗ j_m` in the bulk and the sources `-(-1)^d f_m` on the defect.

An anomaly with coefficients in a power `𝔪^N` is in the last order if one puts the elements of
`𝔪^(N+1)` to zero.

**The proof.** The products of the `j_m` with the coefficients of `g` and `δ` and with each other
are zero. So in a graph with a vertex `e_m O_m` all other vertices are sources
(`FiniteCoupling.eta_add_last`). The sources are paired only with the backgrounds. So the
propagators of the fields of `G` do not occur in such a graph (`Finite.eta_onlyBackgrounds`), and
the graph has only one edge, from `e_m` to a source `∂^n f_m`. It leaves the restriction of
`∂^n O_m` to the defect (`pairSum_background`, `eta_background`). In the graphs without a vertex
`e_m O_m` the sources are joined to nothing (`FiniteCoupling.eta_sources`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord
open HTProof.Pairing.Defect (Presentation presentation_exists dim_pos)
open scoped Classical

/-! ### Couplings in the last order -/

section LastOrder

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- **The last order**: the ideal of the elements of the ideal `𝔪` of the parameters whose products
with all elements of `𝔪` are zero. -/
def Parameters.lastOrder (P : Parameters R) : Infinitesimals P where
  ideal :=
    { carrier := {a | a ∈ P.ideal ∧ ∀ b ∈ P.ideal, a * b = 0 ∧ b * a = 0}
      add_mem' := fun ha ha' => ⟨add_mem ha.1 ha'.1, fun b hb =>
        ⟨by rw [add_mul, (ha.2 b hb).1, (ha'.2 b hb).1, add_zero],
          by rw [mul_add, (ha.2 b hb).2, (ha'.2 b hb).2, add_zero]⟩⟩
      zero_mem' := ⟨zero_mem _, fun b _ => ⟨zero_mul b, mul_zero b⟩⟩
      smul_mem' := fun c a ha => ⟨P.ideal.mul_mem_left c ha.1, fun b hb =>
        ⟨by rw [smul_eq_mul, mul_assoc, (ha.2 b hb).1, mul_zero],
          by rw [smul_eq_mul, ← mul_assoc, (ha.2 _ (P.ideal.mul_mem_right c hb)).2]⟩⟩ }
  le a ha := ha.1
  stable a ha := ⟨P.stable a ha.1, fun b hb =>
    ⟨by rw [← P.invol b, ← map_mul, (ha.2 _ (P.stable b hb)).1, map_zero],
      by rw [← P.invol b, ← map_mul, (ha.2 _ (P.stable b hb)).2, map_zero]⟩⟩
  square a ha b hb := (ha.2 b hb.1).1

variable {P : Parameters R} {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (h0 : ∀ a ∈ P.ideal, x * a = 0)

include hx hx' h0

/-- An even element `x` of the ideal `𝔪` is in the last order if `x 𝔪 = 0`. -/
theorem Parameters.mem_lastOrder : x ∈ P.lastOrder.ideal :=
  ⟨hx, fun b hb => ⟨h0 b hb, (P.commute_even hx' b).eq ▸ h0 b hb⟩⟩

/-- **A coupling `V ⊗ x` in the last order does not change the vector field** of a theory without a
defect. -/
theorem Operator.PairingData.eta_add_last {ν : Type} {H T : ℕ} (F : PairingData ν H T)
    (hd : 0 < H+T) (hF : F.fields.Compatible) (g : F.SpaceAt P (H+T)) {V : Alg F.odd H}
    (hV : Homogeneous F.odd (H+T) V) :
    F.eta hd hF P (g + F.coupling P hV hx hx') = F.eta hd hF P g := by
  let J := P.lastOrder
  have hJ : J.ideal ^ 2 = ⊥ := by
    rw [Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
    exact fun a ha b hb => J.square a ha b hb
  exact F.eta_perturb_small hd hF g J (fun a ha b hb => (ha.2 b hb).1)
    (fun a ha b hb => (ha.2 b hb).2) ⟨_, F.coupling_mem
      { P with ideal := J.ideal, stable := J.stable, bound := 2, nil := hJ } hV
        (P.mem_lastOrder hx hx' h0) hx'⟩

end LastOrder

/-- Let `f` change by `c m` if `v m` is added to the argument. Then `f` changes by the sum of the
`c m` if all `v m` are added. -/
theorem apply_add_sum {M X Y : Type*} [Fintype M] [AddCommMonoid X] [AddCommMonoid Y] (f : X → Y)
    (v : M → X) (c : M → Y) (h : ∀ m a, f (a + v m) = f a + c m) (a : X) :
    f (a + ∑ m, v m) = f a + ∑ m, c m := by
  have h1 (S : Finset M) : f (a + ∑ m ∈ S, v m) = f a + ∑ m ∈ S, c m := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
    | insert m S hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, add_comm (v m), ← add_assoc, h, ih, add_assoc,
        add_comm (c m)]
  exact h1 _

/-- The tuples of elements of `(α ⊕ β) ⊕ (γ ⊕ ε)` without elements of `β`, and those with only
elements of `β` and `ε`. -/
theorem overlap_last (α β γ ε : Type*) :
    Overlap (Sum.map Sum.inl id : α ⊕ (γ ⊕ ε) → (α ⊕ β) ⊕ (γ ⊕ ε))
      (Sum.map Sum.inr Sum.inr : β ⊕ ε → _) (Sum.map Empty.elim Sum.inr : Empty ⊕ ε → _) :=
  Overlap.sumMap
    ⟨Sum.inl_injective, Sum.inr_injective, Function.injective_of_subsingleton _,
      fun x => by cases x <;> simp, fun x => by cases x <;> simp⟩
    ⟨Function.injective_id, Sum.inr_injective, Sum.inr_injective, fun x => .inl ⟨x, rfl⟩,
      fun x => by simp⟩

namespace Defect.Intrinsic

section Graphs

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} (ℏ : R) (χ : Orientation) (hc : 0 < r+s)

namespace Finite

/-- The contribution of a tuple depends only on its words, with their coefficients. -/
theorem etaTuple_comp {I J : Type} [Fintype I] [Fintype J] (b : Family ι (h+r) R)
    (y : Family (Label ι κ r) h R) (f : I → b.Index) (g : J → y.Index) {n : ℕ}
    (e : Fin (n+1) → I ⊕ J) :
    etaTuple (G := G) (A := A) ℏ b y χ hc (Sum.map f g ∘ e) = etaTuple (G := G) (A := A) ℏ
      ⟨I, inferInstance, b.word ∘ f, b.parity ∘ f, b.coeff ∘ f⟩
        ⟨J, inferInstance, y.word ∘ g, y.parity ∘ g, y.coeff ∘ g⟩ χ hc e := by
  let E (D : Finset (Fin (n+1))) (X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
      (c : Fin (n+1) → R) : Local G.odd A r ⊗[ℂ] R :=
    if hD : D.Nonempty ∧ Dᶜ.Nonempty then ∑ p, etaTerm D hD.1 hD.2 hc G A χ ℏ X u c p else 0
  have h1 {D D' X X' u u' c c'} (hD : D = D') (hX : X = X') (hu : u = u') (hc : c = c') :
      E D X u c = E D' X' u' c' := by rw [hD, hX, hu, hc]
  have h2 {M : Type} (a : b.Index → M) (c : y.Index → M) :
      Sum.elim a c ∘ Sum.map f g ∘ e = Sum.elim (a ∘ f) (c ∘ g) ∘ e :=
    congrArg (· ∘ e) (Sum.elim_comp_map ..)
  exact h1 (Oriented.marked_map f g e) (h2 _ _) (h2 _ _) (h2 _ _)

/-- A tuple with two coefficients whose products are zero does not contribute. -/
theorem etaTuple_annihilate {J J' : Ideal R} (hl : ∀ a ∈ J, ∀ b ∈ J', a * b = 0)
    (hr : ∀ a ∈ J, ∀ b ∈ J', b * a = 0) {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R}
    {n : ℕ} {e : Fin (n+1) → b.Index ⊕ y.Index} {i j : Fin (n+1)} (hij : i ≠ j)
    (hi : Sum.elim b.coeff y.coeff (e i) ∈ J) (hj : Sum.elim b.coeff y.coeff (e j) ∈ J') :
    etaTuple (G := G) (A := A) ℏ b y χ hc e = 0 := by
  unfold etaTuple
  split
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [etaTerm_pair, collect_eq_zero hl hr _ _ hij hi hj, mul_zero, tmul_zero]
  · rfl

/-- A tuple without words of the bulk does not contribute. -/
theorem etaTuple_defect {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R} {n : ℕ}
    {e : Fin (n+1) → b.Index ⊕ y.Index} (he : ∀ i, (e i).isRight = true) :
    etaTuple (G := G) (A := A) ℏ b y χ hc e = 0 :=
  dite_eq_right fun ⟨_, i, hi⟩ => Finset.mem_compl.mp hi (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, he i⟩)

/-- **Only the pairings between letters at different vertices matter** for the contribution of a
tuple of words. -/
theorem etaTuple_pairing {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R} {n : ℕ}
    {e : Fin (n+1) → b.Index ⊕ y.Index} {π : ι → ι → ℂ}
    (hπ : ∀ i j, π i j ≠ 0 → (-1 : ℂ) ^ ((G.odd i).toNat + (G.odd j).toNat) = (-1) ^ (h+r+(t+s)-1))
    (h1 : ∀ v u, v ≠ u → ∀ a c i j, (jointWord b y (e v)).label a = .inl i →
      (jointWord b y (e u)).label c = .inl j → G.pair i j = π i j) :
    etaTuple (G := G) (A := A) ℏ b y χ hc e =
      etaTuple (G := ⟨G.odd, π, hπ⟩) (A := A) ℏ b y χ hc e := by
  refine dite_congr rfl (fun hD => Finset.sum_congr rfl fun p _ => ?_) fun _ => rfl
  rw [etaTerm_pair, etaTerm_pair]
  refine congrArg (· ⊗ₜ[ℂ] _) ?_
  unfold pairTerm
  refine dite_congr rfl (fun hp => congrArg (fun z => (_ * z) • _) ?_) fun _ => rfl
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun f hf => ?_)
  unfold pair
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  have h2 (l : Fin (JetWord.size (jointWord b y ∘ e))) : ∃ a, (jointWord b y (e (JetWord.owner
      (jointWord b y ∘ e) l))).label a = JetWord.labels (jointWord b y ∘ e) l := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := h2 (ofLex f).1
  obtain ⟨c, hc⟩ := h2 (ofLex f).2
  rcases h3 : JetWord.labels (jointWord b y ∘ e) (ofLex f).1 with i | i <;>
    rcases h4 : JetWord.labels (jointWord b y ∘ e) (ofLex f).2 with j | j
  · exact h1 _ _ (p.prop.separate f hf) a c i j (ha.trans h3) (hc.trans h4)
  all_goals rfl

/-- **Words of the bulk in the last order.** Let the products of the coefficients of `v` with those
of `c` and `y` be zero. Then no contributing graph contains a word of `v` and a word of `c` or `y`.
So the vector field is the sum of the terms without `v` and of the terms with only `v` and `z`. The
terms with only `z` occur in both, and they are eta of the theory on the defect. -/
theorem eta_last {J J' : Ideal R} (hl : ∀ a ∈ J, ∀ b ∈ J', a * b = 0)
    (hr : ∀ a ∈ J, ∀ b ∈ J', b * a = 0) {c v : Family ι (h+r) R} {y z : Family (Label ι κ r) h R}
    (h1 : ∀ k, v.coeff k ∈ J) (h2 : ∀ k, c.coeff k ∈ J') (h3 : ∀ k, y.coeff k ∈ J') (hd : 0 < h+t)
    (N : ℕ) : eta (G := G) (A := A) ℏ (c.add v) (y.add z) hd hc N +
        (theory G.odd A r).finiteEta hd (loopSign (h+t) • ℏ) z.word z.parity z.coeff N =
      eta (G := G) (A := A) ℏ c (y.add z) hd hc N + eta (G := G) (A := A) ℏ v z hd hc N := by
  let χ : Orientation := masterOrientation h t r s
  have h4 (x) (hx : x ∉ Set.range (Sum.map Sum.inl id : c.Index ⊕ _ → _ ⊕ (y.Index ⊕ z.Index))) :
      Sum.elim (c.add v).coeff (y.add z).coeff x ∈ J := by
    rcases x with (k | k) | k
    exacts [(hx ⟨.inl k, rfl⟩).elim, h1 k, (hx ⟨.inr k, rfl⟩).elim]
  have h5 (x) (hx : x ∉ Set.range (Sum.map Sum.inr Sum.inr : v.Index ⊕ z.Index → _)) :
      Sum.elim (c.add v).coeff (y.add z).coeff x ∈ J' := by
    rcases x with (k | k) | (k | k)
    exacts [h2 k, (hx ⟨.inl k, rfl⟩).elim, h3 k, (hx ⟨.inr k, rfl⟩).elim]
  have h6 (n : ℕ) : ∑ e : Fin (n+1) → _, etaTuple (G := G) (A := A) ℏ (c.add v) (y.add z) χ hc e =
      ∑ e : Fin (n+1) → _, etaTuple (G := G) (A := A) ℏ c (y.add z) χ hc e +
        ∑ e : Fin (n+1) → _, etaTuple (G := G) (A := A) ℏ v z χ hc e := by
    refine Eq.trans ?_ (((overlap_last c.Index v.Index y.Index z.Index).sum_tuples (n := n+1)
      (fun e => etaTuple (G := G) (A := A) ℏ (c.add v) (y.add z) χ hc e) fun e i j hij hi hj =>
        etaTuple_annihilate ℏ χ hc hl hr hij (h4 _ hi) (h5 _ hj)).trans (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun e _ => etaTuple_comp ℏ χ hc (c.add v) (y.add z) .inl id e)
          (Finset.sum_congr rfl fun e _ => etaTuple_comp ℏ χ hc (c.add v) (y.add z) .inr .inr e)))
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun e _ => etaTuple_defect ℏ χ hc fun i => ?_)).symm
    rcases h7 : e i with k | k
    exacts [k.elim, (congrArg (fun x => (Sum.map _ _ x).isRight) h7).trans rfl]
  unfold eta
  rw [Finset.sum_congr rfl fun k _ => congrArg _ (h6 (k+1))]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

end Finite

namespace FiniteCoupling

variable {P : Parameters R} (hA : A.fields.Compatible) (hd : 0 < h+t)

include hA

/-- **The vector field on the defect without a coupling of the bulk** is the eta function of the
theory on the defect. -/
theorem eta_bulk_zero {δ : FiniteCoupling G A P} {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ.val) {N : ℕ}
    (hN : Finite.vertexBound P (.ofPresentation (.zero G P : Presentation G P (h+r+(t+s)) 0)) ≤ N) :
    (eta hd hc 0 δ).val = (theory G.odd A r).finiteEta hd (loopSign (h+t) • P.hbar) y.word y.parity
      y.coeff N := by
  rw [eta_eq hA hd hc (.zero G P) hy hN]
  refine add_eq_left.mpr (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ =>
    smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
      Finite.etaTuple_defect _ _ hc fun i => ?_)))
  rcases e i with k | k
  exacts [k.elim, rfl]

/-- **A coupling of the bulk in the last order.** Let `x` be a small even parameter whose products
with all small parameters are zero. Let `δ` be a small coupling on the defect, and let `σ` be a
coupling on the defect with any coefficients. If `V ⊗ x` is added to the coupling `g` of the bulk,
the vector field at `δ + σ` changes by `η_Y(V ⊗ x, σ) - η_Y(0, σ)`, which does not depend on `g` and
`δ`. -/
theorem eta_add_last (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)
    (σ : FiniteCoupling G A P) {V : Alg G.odd (h+r)} (hV : Homogeneous G.odd (h+r+(t+s)) V) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) (h0 : ∀ a ∈ P.ideal, x * a = 0) :
    (eta hd hc (g + G.coupling P hV hx hx') ((ofSmall δ).add σ)).val =
      (eta hd hc g ((ofSmall δ).add σ)).val +
        ((eta hd hc (G.coupling P hV hx hx') σ).val - (eta hd hc 0 σ).val) := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  obtain ⟨w, rfl⟩ := exists_words G.odd (mem_wordSpan G.odd V) hV
  obtain ⟨z, hz⟩ := σ.prop
  have hy := (Presents.ofPresentation Y).add hz
  let b : Family ι (h+r) R := .ofPresentation B
  let B₂ := wordPresentation G P w hV hx hx'
  let v : Family ι (h+r) R := .ofPresentation B₂
  let B₁ : Presentation G P (h+r+(t+s)) (g + G.coupling P hV hx hx') :=
    Family.presentation (f := b.add v)
      ((Family.homogeneous_presentation B).add (Family.homogeneous_presentation B₂))
      (Sum.forall.mpr ⟨Family.small_presentation B, Family.small_presentation B₂⟩)
      ((Family.value_add _ _).trans (congrArg₂ (· + ·) B.presents B₂.presents))
  let N := max (max (Finite.vertexBound P (.ofPresentation B₁)) (Finite.vertexBound P b))
    (max (Finite.vertexBound P v) (Finite.vertexBound P
      (.ofPresentation (.zero G P : Presentation G P (h+r+(t+s)) 0))))
  rw [eta_eq hA hd hc B₁ hy ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ N),
    eta_eq hA hd hc B hy ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ N),
    eta_eq hA hd hc B₂ hz ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ N),
    eta_bulk_zero hc hA hd hz ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ N),
    ← add_sub_assoc]
  refine eq_sub_of_add_eq (Finite.eta_last P.hbar hc (J := P.lastOrder.ideal)
    (fun a ha b hb => (ha.2 b hb).1) (fun a ha b hb => (ha.2 b hb).2) (fun i => ?_) B.mem Y.mem
      hd N)
  exact (P.lastOrder.ideal.restrictScalars ℂ).smul_mem _ (P.mem_lastOrder hx hx' h0)

end FiniteCoupling

end Graphs

/-! ### The contraction with a letter on the defect -/

section Letter

/-- **The contraction with a single letter on the defect.** Let `x_0 x_1 ⋯ x_m` be a word of the
bulk, where `x_0` has no derivatives. Let `∂^n φ^f` be a letter on the defect, with derivatives
normal to the defect, such that `φ^f` is not paired with `x_1, …, x_m`. The contraction is
`(-1)^d ⟨x_0, φ^f⟩ ∂^n (x_1 ⋯ x_m)`, restricted to the defect. This is a special case of
`pairSum_first`, but here the set of the fields need not be finite. -/
theorem pairSum_letter {ι κ : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
    {A : PairingData κ h t} (hc : 0 < r+s) {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (h0 : (0 : Fin 2) ∉ D) {m : ℕ} (a : Fin (m+1) → ι) (p : Fin (m+1) → Fin (h+r) → ℕ)
    (hp : p 0 = 0) (f : ι) (n : Fin r → ℕ)
    (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (h+r+(t+s)))
    (h1 : ∀ i : Fin m, G.pair (a i.succ) f = 0) :
    (-1 : ℂ) ^ (h+t) • pairSum G A hd hu hc
        ![bulkWord κ ⟨m+1, m.succ_pos, a, fun i => orders (p i)⟩,
          defectWord ⟨1, one_pos, fun _ => .inl (f, n), fun _ => orders 0⟩] =
      ((-1 : ℂ) ^ (h+r+(t+s)) * G.pair (a 0) f) • (theory G.odd A r).localClass (restrictOp G A
        (iterD G.odd (Fin.append 0 n) (product G.odd (a ∘ Fin.succ) (p ∘ Fin.succ)))) := by
  let b : Fin (0+1) → Label ι κ r := fun _ => .inl (f, n)
  let q : Fin (0+1) → Fin h → ℕ := fun _ => 0
  rw [pairSum, JetWord.two_words fun {_} w y u => ∑ π : Matching w with π.val.card = 1,
    pairTerm G A D hd hu hc (masterOrientation h t r s) w y u π, defectWord_jet (q := q)]
  change (-1 : ℂ) ^ (h+t) • ∑ π : Matching (side (m+1) (0+1)) with π.val.card = 1,
      pairTerm G A D hd hu hc (masterOrientation h t r s) (side (m+1) (0+1))
        (Fin.append (Sum.inl ∘ a) (letterField ∘ b))
        (Fin.append (fun i => orders (p i)) fun j => orders (letterOrder (b j) (q j))) π = _
  have h2 : (allFields G A).odd ∘ letterField ∘ b = (theory G.odd A r).odd ∘ b :=
    funext fun j => letter_odd G A (b j)
  have h3 {n : ℕ} (o : Fin (n+1) → Bool) : oddBefore o 0 = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (Fin.not_lt_zero j)
  rw [sum_side, Fintype.sum_eq_single 0 fun i hi => ?_, Fin.sum_univ_one]
  · rw [pairTerm_onePair G A hd hu hc h0 (side_mono (m+1) (0+1)) (side_left 0) (side_right 0) _ _
      (survivors_mono 0 0) (mem_survivors 0 0), wickFactor_side, realize_first (allFields G A)
        (Sum.inl ∘ a) p (letterField ∘ b) (fun j => letterOrder (b j) (q j)) 0 0, h2,
      map_smul, map_smul, map_mul, hp, zero_add (letterOrder _ _),
      show ∑ c : Fin (h+r), (0 : Fin (h+r) → ℕ) c = 0 from Finset.sum_const_zero, pow_zero,
      one_smul]
    by_cases h4 : G.pair (a 0) f = 0
    · have h5 : (allFields G A).pair ((Sum.inl ∘ a) 0) ((letterField ∘ b) 0) = 0 := h4
      rw [h4, h5, mul_zero, mul_zero, mul_zero, zero_smul, zero_smul]
    · refine congrArg₂ (fun (z : ℂ) x => z • (theory G.odd A r).localClass x) ?_
        ((congrArg (· * _) (confine_word G A _ (a ∘ Fin.succ) (p ∘ Fin.succ))).trans
          ((congrArg (_ * ·) (map_one _)).trans (mul_one _)))
      refine Eq.trans (congrArg (_ * ·) (congrArg (· * _) (pairSign_even
        ((theory G.odd A r).odd ∘ b) 0 0 (by omega : 0 < h+r+(t+s)) ha
          (letter_parity G A (i := a 0) (x := b 0) h4)))) ?_
      rw [h3, h3, mul_zero, mul_zero, pow_zero, one_mul, one_mul]
      rfl
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
    refine Finset.sum_eq_zero fun j _ => pairTerm_unpaired hc hd hu h0 _ _ _ _ _ ?_
    rw [Fin.append_left, Fin.append_right]
    exact h1 i

end Letter

/-! ### One background -/

section Background

variable {ι κ M R : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The density `e_m O` for a background `e_m = e_(m,∅)` and an operator `O` of the bulk. -/
def backgroundTerm (m : M) (O : Alg G.odd (h+r)) : Alg (sourced M G).odd (h+r) :=
  backgroundField G m ∅ * (intoSourced M G).alg O

variable (G) in
/-- The parity of the background `e_m` and of a word of the parity `h+t+1` together. -/
theorem background_parity (hd : 0 < h+r+(t+s)) (m : M) {k : ℕ}
    (hk : (-1 : ℂ) ^ k = (-1) ^ (h+t+1)) :
    (-1 : ℂ) ^ (((sourced M G).odd (.inr (.inr (m, ∅)))).toNat + k) = (-1) ^ (h+r+(t+s)) := by
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h1 := (sourced M G).parity (.inr (.inr (m, ∅))) (.inr (.inl (m, ∅)))
    ((ite_eq_left rfl).trans_ne one_ne_zero)
  rw [pow_add, show (-1 : ℂ) ^ ((sourced M G).odd (.inr (.inl (m, ∅)))).toNat = _ from
    neg_one_pow_bodd (h+t+0), hd', Nat.succ_sub_one] at h1
  rw [pow_add, hk, hd', pow_succ, pow_succ, ← mul_assoc]
  exact congrArg (· * -1) h1

/-- The density `e_m O` has the parity of the dimension of the bulk, if `O` has the parity of
`h+t+1` and the dimension of the bulk is not zero. -/
theorem backgroundTerm_homogeneous (hd : 0 < h+r+(t+s)) (m : M) {O : Alg G.odd (h+r)}
    (hO : Homogeneous G.odd (h+t+1) O) :
    Homogeneous (sourced M G).odd (h+r+(t+s)) (backgroundTerm m O) :=
  ((homogeneous_jet (sourced M G).odd (.inr (.inr (m, ∅))) 0).mul
    ((intoSourced M G).alg_homogeneous hO)).congr (background_parity G hd m rfl)

variable (M G) in
/-- The theory with backgrounds in which the fields of `G` have no propagators: only the backgrounds
are paired with their sources. -/
abbrev onlyBackgrounds :
    PairingData (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) (t+s) where
  odd := (sourced M G).odd
  pair
    | .inr i, .inr j => (backgroundPairs M h t r s).pair i j
    | _, _ => 0
  parity := by
    rintro (i | i) (j | j) hn
    exacts [absurd rfl hn, absurd rfl hn, absurd rfl hn, (sourced M G).parity (.inr i) (.inr j) hn]

/-- The propagator of the theory with only the backgrounds is graded symmetric. -/
theorem onlyBackgrounds_compatible : (onlyBackgrounds M G).fields.Compatible := by
  rintro (i | i) (j | j)
  exacts [(mul_zero _).symm, (mul_zero _).symm, (mul_zero _).symm,
    cotangent_compatible (h+r) (t+s) (sourceOdd M h t) i j]

/-- The backgrounds `e_(m,I)`. -/
abbrev IsBackground : ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h))) → Prop :=
  sourcedType fun _ => False

variable {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Operator.Words G.odd (h+r) (h+t+1) C)

/-- **The words `e_m x`** for the words `x` of an operator. In the theory with only the backgrounds
such a word can be joined only once. -/
def backgroundWords (hd : 0 < h+r+(t+s)) (m : M) : Operator.Words (sourced M G).odd (h+r)
    (h+r+(t+s)) (AttachedLetters (onlyBackgrounds M G) IsBackground) where
  index := w.index
  finite := w.finite
  len i := w.len i + 1
  label i := Fin.cons (.inr (.inr (m, ∅))) (.inl ∘ w.label i)
  order i := Fin.cons 0 (w.order i)
  coeff := w.coeff
  parity i := (congrArg _ (oddTotal_succ _)).trans (background_parity G hd m (w.parity i))
  good i := SpectatorLetters.attached_cons (G := onlyBackgrounds M G) (b := IsBackground)
    (i := .inr (.inr (m, ∅))) rfl fun a => ⟨id, fun j hj => by
      rcases j with j | j <;> exact (hj.elim (· rfl) (· rfl)).elim⟩

/-- The sum of the words `e_m x` is the density `e_m O`. -/
theorem backgroundWords_value (hd : 0 < h+r+(t+s)) (m : M) :
    (backgroundWords w hd m).value = backgroundTerm m w.value := by
  rw [backgroundTerm, show w.value = ∑ i, w.coeff i • product _ _ _ from rfl, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mul_smul_comm, LetterMap.alg_product, Finset.prod_const_one, one_smul]
  rfl

/-- **The contraction of a word `e_m x` with a source `∂^n f_m'`** is `(-1)^d ∂^n x`, restricted to
the defect, if `m = m'`, and zero otherwise. -/
theorem pairSum_background (hc : 0 < r+s) {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (h0 : (0 : Fin 2) ∉ D) (m m' : M) (i) (n : Fin r → ℕ) : (-1 : ℂ) ^ (h+t) •
      pairSum (onlyBackgrounds M G) A hd hu hc
        ![bulkWord κ ((backgroundWords w (dim_pos hc) m).input i),
          defectWord ⟨1, one_pos, fun _ => .inl (.inr (.inl (m', ∅)), n), fun _ => orders 0⟩] =
      (if m = m' then (-1 : ℂ) ^ (h+r+(t+s)) else 0) • (intoSourcedMap M G A).onIn
        ((theory G.odd A r).localClass (restrictOp G A (iterD G.odd (Fin.append 0 n)
          (product G.odd (w.label i.val) (w.order i.val))))) := by
  let W := backgroundWords w (dim_pos hc) m
  refine (pairSum_letter (G := onlyBackgrounds M G) (A := A) hc hd hu h0 (W.label i.val)
    (W.order i.val) rfl (.inr (.inl (m', ∅))) n (W.parity i.val) fun _ => rfl).trans ?_
  refine congrArg₂ (· • ·) ?_ ?_
  · by_cases hm : m = m'
    · subst hm
      exact (congrArg (_ * ·) (ite_eq_left rfl)).trans ((mul_one _).trans (ite_eq_left rfl).symm)
    · exact (congrArg (_ * ·) (ite_eq_right fun h => hm (congrArg Prod.fst h))).trans
        ((mul_zero _).trans (ite_eq_right hm).symm)
  · rw [LetterMap.onIn_class, ← FieldMap.restrictOp_alg]
    refine congrArg _ (congrArg (restrictOp (sourced M G) A) (Eq.trans (congrArg _ (Eq.trans ?_
      (LetterMap.alg_product _ _ _).symm)) (LetterMap.alg_iterD _ _ _).symm))
    exact ((congrArg (· • _) Finset.prod_const_one).trans (one_smul ℂ _)).symm

variable [Fintype M] [Ring R] [Algebra ℂ R]

/-- **The propagators of the theory in the bulk do not matter** if the words `v` of the bulk have
coefficients in an ideal `J` with `J² = 0`, and if there are only sources on the defect. For then a
contributing graph has only one vertex in the bulk. -/
theorem Finite.eta_onlyBackgrounds (hc : 0 < r+s) (hd : 0 < h+t) (ℏ : R) {J : Ideal R}
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b = 0) (k : M → (Fin r → ℕ) →₀ R) {v : Family _ (h+r) R}
    (hv : ∀ i, v.coeff i ∈ J) (N : ℕ) :
    Finite.eta (G := sourced M G) (A := A) ℏ v (sourceFamily ι κ h k) hd hc N =
      Finite.eta (G := onlyBackgrounds M G) (A := A) ℏ v (sourceFamily ι κ h k) hd hc N := by
  let z : Family (Label (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) κ r) h R :=
    sourceFamily ι κ h k
  refine congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _
    (Finset.sum_congr rfl fun e _ => ?_)))
  by_cases he : ∃ i j, i ≠ j ∧ (e i).isLeft = true ∧ (e j).isLeft = true
  · -- two vertices in the bulk
    obtain ⟨i, j, hij, hi, hj⟩ := he
    have h1 (l) (hl : (e l).isLeft = true) : Sum.elim v.coeff z.coeff (e l) ∈ J := by
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp hl
      exact ha ▸ hv a
    rw [etaTuple_annihilate ℏ _ hc hJ (fun a ha b hb => hJ b hb a ha) hij (h1 i hi) (h1 j hj),
      etaTuple_annihilate ℏ _ hc hJ (fun a ha b hb => hJ b hb a ha) hij (h1 i hi) (h1 j hj)]
  · -- one vertex in the bulk
    have h1 := etaTuple_pairing (G := sourced M G) (A := A) (b := v) (y := z) (e := e)
      (π := (onlyBackgrounds M G).pair) ℏ (masterOrientation h t r s) hc
        (onlyBackgrounds M G).parity
    have h2 : ∀ q a i, (jointWord v z q).label a = .inl (.inl i) → q.isLeft = true := by
      rintro (q | q) a i hi
      exacts [rfl, absurd (Sum.inl.inj hi) Sum.inr_ne_inl]
    refine h1 ?_
    rintro l l' hl a c (i | i) (j | j) hi hj
    exacts [absurd ⟨l, l', hl, h2 _ a i hi, h2 _ c j hj⟩ he, rfl, rfl, rfl]

variable {P : Parameters R} (hA : A.fields.Compatible) (hc : 0 < r+s) (hd : 0 < h+t) (m : M) {x : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (h0 : ∀ a ∈ P.ideal, x * a = 0)
  (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n)

include hA h0

/-- The terms with one background are the contractions of the words `e_m x` with the sources. -/
theorem eta_backgroundWords
    (hV : Homogeneous (sourced M G).odd (h+r+(t+s)) (backgroundWords w (dim_pos hc) m).value)
    (hd1 : ({1} : Finset (Fin 2)).Nonempty) (hu1 : ({1} : Finset (Fin 2))ᶜ.Nonempty) :
    (FiniteCoupling.eta hd hc ((sourced M G).coupling P hV hx hx')
        (sourceCoupling G A P k hk)).val -
      (FiniteCoupling.eta hd hc 0 (sourceCoupling G A P k hk)).val =
    (-1 : ℂ) ^ (h+t) • ∑ i : {i : w.index // 0 < w.len i + 1}, ∑ l : Σ m, (k m).support,
      pairSum (onlyBackgrounds M G) A hd1 hu1 hc
        ![bulkWord κ ((backgroundWords w (dim_pos hc) m).input i), defectWord
          ⟨1, one_pos, fun _ => .inl (.inr (.inl (l.1, ∅)), l.2.val), fun _ => orders 0⟩] ⊗ₜ[ℂ]
            ((w.coeff i.val • x) * k l.1 l.2.val) := by
  let F := sourced M G
  let F₀ := onlyBackgrounds M G
  let W := backgroundWords w (dim_pos hc) m
  let B := wordPresentation F P W hV hx hx'
  let z : Family (Label (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) κ r) h R :=
    sourceFamily ι κ h k
  have hz : Presents F A P z (sourceCoupling G A P k hk).val := sourceFamily_presents G A hk
  let N := max (max (Finite.vertexBound P (.ofPresentation B)) (Finite.vertexBound P
    (.ofPresentation (.zero F P : Presentation F P (h+r+(t+s)) 0)))) 1
  have hv : Attached F₀ IsBackground (Wall.noWords : Family _ (h+r) R) (.ofPresentation B) z :=
    ⟨fun k => k.elim, fun k a i hi => Sum.inl_injective hi ▸ Bool.false_ne_true,
      fun k => (W.good k.val).1, fun k => (W.good k.val).2⟩
  rw [FiniteCoupling.eta_eq hA hd hc B hz ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ N),
    FiniteCoupling.eta_bulk_zero hc hA hd hz ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ N),
    Finite.eta_onlyBackgrounds hc hd _ P.lastOrder.square k (fun i =>
      (P.lastOrder.ideal.restrictScalars ℂ).smul_mem _ (P.mem_lastOrder hx hx' h0)),
    Finite.eta_eq_ordered (G := F₀) (P := P) (Family.small_presentation B) hz.small
      (Family.homogeneous_presentation B) hz.homogeneous P.hbar onlyBackgrounds_compatible hA hd hc
        ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ N), add_sub_cancel_left,
    Finite.orderedEta_singles hv (dim_pos hc) (le_max_right _ _ : 1 ≤ N)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    (Finite.sortedTerm_single hv hc i l hd1 hu1).trans (congrArg (_ ⊗ₜ[ℂ] ·) ?_))
  exact (congrArg (· • _) ((congrArg _ (zero_mul _)).trans (pow_zero _))).trans (one_smul ℂ _)

/-- **The vector field for one background in the last order.** Let `x` be a small even parameter
whose products with all small parameters are zero. The vector field for the bulk coupling
`e_m O ⊗ x` and the sources `∑ ∂^n f_m' ⊗ k_(m',n)` is the one without the coupling of the bulk plus
`(-1)^d ∑_n [∂^n O] ⊗ x k_(m,n)`. -/
theorem eta_background {O : Alg G.odd (h+r)} (hO : Homogeneous G.odd (h+t+1) O) :
    (FiniteCoupling.eta hd hc ((sourced M G).coupling P
        (backgroundTerm_homogeneous (dim_pos hc) m hO) hx hx') (sourceCoupling G A P k hk)).val -
      (FiniteCoupling.eta hd hc 0 (sourceCoupling G A P k hk)).val =
    (intoSourcedMap M G A).onIn.rTensor R ((-1 : ℂ) ^ (h+r+(t+s)) • ∑ n ∈ (k m).support,
      (theory G.odd A r).localClass (restrictOp G A (iterD G.odd (Fin.append 0 n) O)) ⊗ₜ[ℂ]
        (x * k m n)) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd (mem_wordSpan G.odd O) hO
  let W := backgroundWords w (dim_pos hc) m
  let L := (intoSourcedMap M G A).onIn
  let T (n : Fin r → ℕ) : Alg G.odd (h+r) →ₗ[ℂ] Local G.odd A r := (theory G.odd A r).localClass ∘ₗ
    (restrictOp G A).toLinearMap ∘ₗ iterD G.odd (Fin.append 0 n)
  have e1 := backgroundWords_value w (dim_pos hc) m
  have hV : Homogeneous (sourced M G).odd (h+r+(t+s)) W.value :=
    e1.symm ▸ backgroundTerm_homogeneous (dim_pos hc) m hO
  have e2 : (sourced M G).coupling P (backgroundTerm_homogeneous (dim_pos hc) m hO) hx hx' =
      (sourced M G).coupling P hV hx hx' :=
    Subtype.ext (congrArg ((sourced M G).localClass · ⊗ₜ[ℂ] x) e1.symm)
  have hd1 : ({1} : Finset (Fin 2)).Nonempty := by decide
  have hu1 : ({1} : Finset (Fin 2))ᶜ.Nonempty := by decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  -- the sum over the words of the operator
  have h2 (m' : M) (n : Fin r → ℕ) : (-1 : ℂ) ^ (h+t) • ∑ i : {i : w.index // 0 < w.len i + 1},
      pairSum (onlyBackgrounds M G) A hd1 hu1 hc ![bulkWord κ (W.input i), defectWord
        ⟨1, one_pos, fun _ => .inl (.inr (.inl (m', ∅)), n), fun _ => orders 0⟩] ⊗ₜ[ℂ]
          ((w.coeff i.val • x) * k m' n) =
      (if m = m' then (-1 : ℂ) ^ (h+r+(t+s)) else 0) • L (T n w.value) ⊗ₜ[ℂ] (x * k m' n) := by
    let ε : ℂ := if m = m' then (-1 : ℂ) ^ (h+r+(t+s)) else 0
    let U (i : w.index) : Local (sourced M G).odd A r :=
      w.coeff i • ε • L (T n (product G.odd (w.label i) (w.order i)))
    have h3 : ∑ i : {i : w.index // 0 < w.len i + 1}, U i.val = ε • L (T n w.value) := by
      refine ((sourced M G).sum_input W U fun i hi => absurd hi (Nat.succ_ne_zero _)).trans ?_
      rw [show w.value = ∑ i, w.coeff i • product _ _ _ from rfl, map_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_comm]
    refine Eq.trans ?_ (congrArg (· ⊗ₜ[ℂ] (x * k m' n)) h3)
    rw [sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (congrArg (fun y => (w.coeff i.val • y) ⊗ₜ[ℂ]
      (x * k m' n)) (pairSum_background (A := A) w hc hd1 hu1 h01 m m' i n))
    rw [smul_mul_assoc, tmul_smul, ← smul_tmul', ← smul_tmul', smul_comm]
  rw [e2, eta_backgroundWords w hA hc hd m hx hx' h0 k hk hV hd1 hu1, Finset.sum_comm,
    Fintype.sum_sigma, Finset.smul_sum, Fintype.sum_eq_single m fun m' hm => ?_]
  · rw [Finset.smul_sum, Finset.sum_congr rfl fun n _ => h2 m n.val, ite_eq_left rfl, map_smul,
      map_sum, Finset.smul_sum]
    exact Finset.sum_coe_sort (k m).support fun n =>
      (-1 : ℂ) ^ (h+r+(t+s)) • L (T n w.value) ⊗ₜ[ℂ] (x * k m n)
  · rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun n _ => (h2 m' n.val).trans ?_
    rw [ite_eq_right hm.symm, zero_smul]

end Background

/-! ### The theorems -/

section Leading

variable {ι κ M R : Type} {h t r s : ℕ} [Fintype M] {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} [Ring R] [Algebra ℂ R] {P : Parameters R} (hG : G.fields.Compatible)
  (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {O : M → Alg G.odd (h+r)}
  (hO : ∀ m, Homogeneous G.odd (h+t+1) (O m)) (g : G.SpaceAt P (h+r+(t+s)))
  (δ : Coupling G.odd A P r) {j : M → R} (hj : ∀ m, j m ∈ P.ideal)
  (hj' : ∀ m, P.parity (j m) = j m) (h0 : ∀ m, ∀ a ∈ P.ideal, j m * a = 0)
  (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n)

/-- **The coupling `g + ∑_m e_m O_m ⊗ j_m` of the bulk**, with backgrounds `e_m` which multiply the
operators `O_m`. -/
def leadingCoupling : (sourced M G).SpaceAt P (h+r+(t+s)) :=
  (intoSourced M G).space g + ∑ m, (sourced M G).coupling P
    (backgroundTerm_homogeneous (dim_pos hc) m (hO m)) (hj m) (hj' m)

include h0 in
/-- **In the last order the backgrounds do not change the vector field of the bulk.** If `j_m 𝔪 = 0`
for the ideal `𝔪` of the parameters, `η(g + ∑_m e_m O_m ⊗ j_m)` is the image of `η(g)` in the larger
theory. -/
theorem bulkEta_leading : bulkEta (sourced_compatible hG) (dim_pos hc)
    (leadingCoupling hc hO g hj hj') = (intoSourced M G).space (bulkEta hG (dim_pos hc) g) := by
  have h1 (m : M) (a : (sourced M G).SpaceAt P (h+r+(t+s))) :
      bulkEta (sourced_compatible hG) (dim_pos hc) (a + (sourced M G).coupling P
        (backgroundTerm_homogeneous (dim_pos hc) m (hO m)) (hj m) (hj' m)) =
          bulkEta (sourced_compatible hG) (dim_pos hc) a + 0 :=
    ((sourced M G).eta_add_last (P := P.withLoop (loopSign (h+r+(t+s)))) (hj m) (hj' m) (h0 m)
      (dim_pos hc) (sourced_compatible hG) a (backgroundTerm_homogeneous (dim_pos hc) m
        (hO m))).trans (add_zero _).symm
  refine (apply_add_sum _ _ _ h1 _).trans ?_
  rw [Finset.sum_const_zero, add_zero]
  exact Subtype.ext (LetterMap.eta_space (fun i j => (congrArg (· * G.pair i j) (one_mul 1)).trans
    (one_mul _)) (dim_pos hc) hG (sourced_compatible hG) _ g)

include hA h0 in
/-- **Backgrounds in the last order, for every theory in the bulk** (statement D21). Let `j_m` be
even parameters with `j_m 𝔪 = 0`, where `𝔪` is the ideal of the parameters. Then the vector field on
the coupling of the defect for the bulk coupling `g + ∑_m e_m O_m ⊗ j_m` and the coupling
`δ + ∑_(m,n) ∂^n f_m ⊗ k_(m,n)` of the defect is the image of

  `η_Y(g, δ) + (-1)^d ∑_(m,n) [∂^n O_m] ⊗ j_m k_(m,n)`

in the larger theory. Here `d` is the dimension of the bulk, `∂^n` are derivatives normal to the
defect, and `[ ]` is the class of the restriction to the defect. The parameters `k_(m,n)` need not
be small. -/
theorem eta_leading : (FiniteCoupling.eta hd hc (leadingCoupling hc hO g hj hj')
    (((intoSourcedMap M G A).coupling (.ofSmall δ)).add (sourceCoupling G A P k hk))).val =
      (intoSourcedMap M G A).onIn.rTensor R ((defectEta hA hd hc g δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support, (theory G.odd A r).localClass
          (restrictOp G A (iterD G.odd (Fin.append 0 n) (O m))) ⊗ₜ[ℂ] (j m * k m n)) := by
  let σ := sourceCoupling G A P k hk
  let δ' : Coupling (sourced M G).odd A P r :=
    (intoSourcedMap M G A).letters.space (F := theory G.odd A r) δ
  have h1 (m : M) (a : (sourced M G).SpaceAt P (h+r+(t+s))) :=
    (FiniteCoupling.eta_add_last hc hA hd a δ' σ (backgroundTerm_homogeneous (dim_pos hc) m (hO m))
      (hj m) (hj' m) (h0 m)).trans (congrArg (_ + ·)
        (eta_background hA hc hd m (hj m) (hj' m) (h0 m) k hk (hO m)))
  refine (apply_add_sum (fun a => (FiniteCoupling.eta hd hc a
    ((FiniteCoupling.ofSmall δ').add σ)).val) _ _ h1 _).trans ?_
  rw [← map_sum, ← Finset.smul_sum, map_add, ← FiniteCoupling.eta_ofSmall hA hd hc g δ]
  exact congrArg (· + _) (FiniteCoupling.eta_sources hA hd hc g (.ofSmall δ) k hk)

include hA h0

/-- **The equations with backgrounds in the last order.** The bulk with the coupling
`g + ∑_m e_m O_m ⊗ j_m` and the defect with the coupling `δ + ∑_(m,n) ∂^n f_m ⊗ k_(m,n)` define a
theory with a defect if and only if `η(g) = 0` and

  `η_Y(g, δ) + (-1)^d ∑_(m,n) [∂^n O_m] ⊗ j_m k_(m,n) = 0`. -/
theorem solution_leading_iff : HTProof.Defect.Solution (sourced M G) A hd hc (sourced_compatible hG)
    P (leadingCoupling hc hO g hj hj')
      (((intoSourcedMap M G A).coupling (.ofSmall δ)).add (sourceCoupling G A P k hk)) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ (defectEta hA hd hc g δ).val + (-1 : ℂ) ^ (h+r+(t+s)) •
      ∑ m, ∑ n ∈ (k m).support, (theory G.odd A r).localClass (restrictOp G A
        (iterD G.odd (Fin.append 0 n) (O m))) ⊗ₜ[ℂ] (j m * k m n) = 0 := by
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := R) _
    (LetterMap.onIn_injective (F := G) (F' := sourced M G) (intoSourced M G) Sum.inl_injective
      fun _ => rfl)
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := R) _
    (intoSourcedMap_injective (M := M) (G := G) (A := A) (r := r))
  refine Iff.trans ⟨fun S => ⟨S.bulk, S.defect⟩, fun S => ⟨S.1, S.2⟩⟩ (and_congr ?_ ?_)
  · exact (Eq.congr (bulkEta_leading hG hc hO g hj hj' h0) rfl).trans (Subtype.ext_iff.trans
      ((map_eq_zero_iff _ h1).trans Submodule.coe_eq_zero))
  · exact Subtype.ext_iff.trans ((Eq.congr (eta_leading hA hd hc hO g δ hj hj' h0 k hk) rfl).trans
      (map_eq_zero_iff _ h2))

/-- **An anomaly of the defect in the last order is cancelled by backgrounds**, for every theory in
the bulk. Let `g` be a solution in the bulk, and let the anomaly of the defect be
`η_Y(g, δ) = ∑_m [O_m] ⊗ j_m` with `j_m 𝔪 = 0`. The operators `O_m` of the bulk are arbitrary, and
they can contain derivatives normal to the defect. Then the bulk with the coupling
`g + ∑_m e_m O_m ⊗ j_m` and the defect with the coupling `δ - (-1)^d ∑_m f_m` define a theory with a
defect. -/
theorem solution_leading (hg : bulkEta hG (dim_pos hc) g = 0) (hδ : (defectEta hA hd hc g δ).val =
      ∑ m, (theory G.odd A r).localClass (restrictOp G A (O m)) ⊗ₜ[ℂ] j m) :
    HTProof.Defect.Solution (sourced M G) A hd hc (sourced_compatible hG) P
      (leadingCoupling hc hO g hj hj') (((intoSourcedMap M G A).coupling (.ofSmall δ)).add
        (sourceCoupling G A P (fun _ => .single 0 (algebraMap ℂ R (-(-1) ^ (h+r+(t+s)))))
          fun _ n => P.parity_single 0 n (AlgHom.commutes _ _))) := by
  refine (solution_leading_iff hG hA hd hc hO g δ hj hj' h0 _ _).mpr ⟨hg, ?_⟩
  rw [hδ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  let c : ℂ := (-1) ^ (h+r+(t+s))
  have h1 : Fin.append (0 : Fin h → ℕ) (0 : Fin r → ℕ) = 0 :=
    funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))
  have h2 := Finsupp.sum_single_index (a := (0 : Fin r → ℕ)) (b := algebraMap ℂ R (-c))
    (h := fun n y => (theory G.odd A r).localClass (restrictOp G A
      (iterD G.odd (Fin.append 0 n) (O m))) ⊗ₜ[ℂ] (j m * y)) (by rw [mul_zero, tmul_zero])
  refine (congrArg (fun y => _ + c • y) h2).trans ?_
  rw [h1, iterD_zero, ← Algebra.commutes, ← Algebra.smul_def, tmul_smul, smul_smul, mul_neg,
    negOne_sq, neg_one_smul, add_neg_cancel]

end Leading

end Defect.Intrinsic

end HTProof.Pairing
end
