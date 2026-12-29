module

public import HTProof.Fields.DefectActionDescent
public import HTProof.Fields.DefectCharge
public import HTProof.Fields.EtaLastOrder
public import HTProof.Fields.FiniteCouplingValues
public import HTProof.Fields.JointWord
public import HTProof.Fields.PlaneWaveAdditive

/-!
# Couplings of the bulk in the last order

Layer D, for statement D21 of `SPEC.md`. Let `𝔪` be the ideal of the parameters. An element is in
the last order if its products with all elements of `𝔪` are zero (`Parameters.lastOrder`). For
example, if one puts the elements of `𝔪^(N+1)` to zero, the elements of `𝔪^N` are in the last order.

* Without a defect a coupling `V ⊗ x` in the last order does not change the vector field
  (`PairingData.eta_add_last`).
* Let `δ` be a small coupling on a defect, and let `σ` be a coupling on the defect as in statement
  D12: the terms with only bulk fields can have any coefficients. An example is a sum of terms with
  one restricted field of the bulk. If `V ⊗ x` is added to the coupling `g` of the bulk, the vector
  field at `δ + σ` changes by `η_Y(V ⊗ x, σ) - η_Y(0, σ)`, which does not depend on `g` and `δ`
  (`FiniteCoupling.eta_add_last`).

In a graph with a vertex `V ⊗ x` all other vertices belong to `σ`, because the product of `x` with
every small coefficient is zero (`Finite.eta_last`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord
open HTProof.Pairing.Defect (Presentation presentation_exists dim_pos)
open scoped Classical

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
coupling on the defect as in statement D12, whose terms with only bulk fields can have any
coefficients. If `V ⊗ x` is added to the coupling `g` of the bulk, the vector field at `δ + σ`
changes by `η_Y(V ⊗ x, σ) - η_Y(0, σ)`, which does not depend on `g` and `δ`. -/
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

end Defect.Intrinsic

end HTProof.Pairing
end
