module

public import HTProof.Uniform.DefectGenusOrder
public import HTProof.Uniform.MesonDefectEta
public import HTProof.Uniform.MesonOrders

/-!
# The vector field on the coupling of a defect with mesons, order by order in `ħ`

Layer D, for statements M4 (a), M6 and M9 of `SPEC.md`, section 8. Let `g` be a uniform coupling of the bulk and `δ`
one on the defect, both with mesons, with the parts `g_k` and `δ_k` of the order `k` in the variable `ħ`. For couplings
`x` of the bulk and `y` on the defect without `ħ` let `leadingDefectEta x y` be the coefficient of `ħ^0` in
`η^f_(Y,∞)(x, y)`.

* `mesonDefectEta_order_zero`: the coefficient of `ħ^0` in `η^f_(Y,∞)(g, δ)` is `leadingDefectEta g_0 δ_0`.
* `leadingDefectDerivative_hasDerivAt`: the linear map `leadingDefectDerivative x y` of the pairs of directions is the
  derivative of `leadingDefectEta` at `(x, y)`.
* `mesonDefectEta_order`: for `k > 0` the coefficient of `ħ^k` in `η^f_(Y,∞)(g, δ)` is this derivative at `(g_0, δ_0)`
  in the direction `(g_k, δ_k)`, plus the coefficient of `ħ^k` in `η^f_(Y,∞)` of the terms of an order less than `k`.
* `mesonDefectEta_eq_zero_iff_order`: the equations for both vector fields order by order.

As in D12 the products with only letters of the bulk fields can have arbitrary coefficients.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Defect (marked)
open scoped Classical

variable {ι κ C : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {f : C} {R S : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## The vector field as a polynomial map of the coefficients -/

/-- The vector of the term of one graph with vertices of both kinds, after the new words are cut into mesons. The
coefficient is the power of `ħ` and the `ν_a` for the closed index lines, times the product of the coefficients. -/
theorem exists_mesonDefectTerm {n : ℕ} (hq : Opposite q G) (hq' : Opposite q' A) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (p : Matching (owner (lists x))) :
    ∃ y : Classes (theory G.odd A r).odd h, ∀ (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R),
      toMesons (defectTypes q q' r) f (defectTerm G A D x u c p) = y ⊗ₜ[ℂ]
        (((MvPolynomial.X none ^ mesonOrder (q.sum q') f p (nextAll x) (labels (lists x)) *
          ∏ l : OtherLines (q.sum q') f p (nextAll x) (labels (lists x)),
            MvPolynomial.X (some (lineType p (nextAll x) (q.sum q') (labels (lists x)) l.1))) ⊗ₜ[ℂ] 1) *
              collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u (Coeff.fold f ∘ c) Finset.univ) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s
  · have key (a : ℂ) (T : Classes (theory G.odd A r).odd h) (k : ℕ) (m : MvPolynomial (Option C) ℂ) (c : Coeff C R) :
        a • (T ⊗ₜ[ℂ] (Coeff.loop k * ((m ⊗ₜ[ℂ] 1 : Coeff C R) * c))) =
          (a • T) ⊗ₜ[ℂ] (((MvPolynomial.X none ^ k * m) ⊗ₜ[ℂ] 1 : Coeff C R) * c) := by
      rw [smul_tmul', ← mul_assoc, Coeff.loop, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact ⟨_, fun u c => (toMesons_defectTerm D x u c p hq hq' hp).trans (key _ _ _ _ _)⟩
  · exact ⟨0, fun u c => by rw [show defectTerm G A D x u c p = 0 from dite_eq_right hp, map_zero, zero_tmul]⟩

/-- **The sum over the graphs with a defect is a polynomial map of the coefficients** of given products of words, if the
mesons at each vertex are joined to one closed word, and the new words are cut into mesons. -/
theorem TraceFamily.defectEta_mesons_polynomial (hq : Opposite q G) (hq' : Opposite q' A)
    (F : TraceFamily q (h+r) S) (F' : TraceFamily (defectTypes q q' r) h S) (N : ℕ) :
    ∃ E : PolynomialMap (MvPolynomial (Option C) ℂ) (F.Index ⊕ F'.Index) (Coeff C R)
        (Classes (theory G.odd A r).odd h),
      ∀ c : F.Index ⊕ F'.Index → Coeff C R, (∀ i, Coeff.atOne f (c i) = c i) → toMesons (defectTypes q q' r) f
        (((F.withCoeff (c ∘ Sum.inl)).join f).defectEta G A ((F'.withCoeff (c ∘ Sum.inr)).join f) N) = E.eval c := by
  obtain ⟨E₁, hE₁⟩ := F'.eta_mesons_polynomial (G := theory G.odd A r) (f := f) (R := R) (opposite_theory hq')
    (loopSign (h+t)) N
  let w : F.Index ⊕ F'.Index → TraceWord (q.sum q') (h+r) :=
    Sum.elim (fun i => bulkTrace κ q' ((F.word i).join f)) fun i => defectTrace ((F'.word i).join f)
  let a : F.Index ⊕ F'.Index → ℕ := Sum.elim F.parity F'.parity
  choose y hy using fun (k : Fin (N - 2)) (e : Fin (k + 2) → F.Index ⊕ F'.Index) =>
    exists_mesonDefectTerm (R := R) (f := f) hq hq' (marked e) (w ∘ e)
  let z {n : ℕ} (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (p : Matching (owner (lists x))) :
      MvPolynomial (Option C) ℂ :=
    MvPolynomial.X none ^ mesonOrder (q.sum q') f p (nextAll x) (labels (lists x)) *
      ∏ l : OtherLines (q.sum q') f p (nextAll x) (labels (lists x)),
        MvPolynomial.X (some (lineType p (nextAll x) (q.sum q') (labels (lists x)) l.1))
  let V (c : F.Index ⊕ F'.Index → Coeff C R) : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
    ∑ k : Fin (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → F.Index ⊕ F'.Index, ∑ p,
      y k e p ⊗ₜ[ℂ] ((z (w ∘ e) p ⊗ₜ[ℂ] 1 : Coeff C R) *
        collect (degree (Sum.elim G.odd A.odd) ∘ lists (w ∘ e)) (a ∘ e) (c ∘ e) Finset.univ)
  have hV : IsPolynomialMap (MvPolynomial (Option C) ℂ) V :=
    .sum fun k => (IsPolynomialMap.sum fun u => .sum fun p => isPolynomialMap_collect _ _ _ u _).smul _
  have hV' : IsPolynomialMap (MvPolynomial (Option C) ℂ) E₁.eval := ⟨E₁, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : IsPolynomialMap (MvPolynomial (Option C) ℂ) fun c : F.Index ⊕ F'.Index → Coeff C R =>
    E₁.eval (c ∘ Sum.inr) + (-1 : ℂ) ^ (h+t) • V c := (hV'.comp Sum.inr).add (hV.smul _)
  refine ⟨E, fun c hc => Eq.trans ?_ (hE c)⟩
  rw [TraceFamily.defectEta, map_add, map_smul, hE₁ (c ∘ Sum.inr) fun i => hc _]
  refine congrArg (fun v => E₁.eval (c ∘ Sum.inr) + (-1 : ℂ) ^ (h+t) • v) ?_
  rw [TraceFamily.mixedEta, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let F₁ := jointTraces ((F.withCoeff (c ∘ Sum.inl)).join f) ((F'.withCoeff (c ∘ Sum.inr)).join f)
  have h1 : Coeff.fold f ∘ (F₁.coeff ∘ e) = c ∘ e := funext fun v => by
    change Coeff.fold f (F₁.coeff (e v)) = c (e v)
    rcases e v with i | i
    · exact Coeff.fold_unfold (hc _)
    · exact Coeff.fold_unfold (hc _)
  have h2 := hy k e p (F₁.parity ∘ e) (F₁.coeff ∘ e)
  rw [h1] at h2
  exact h2

/-- The words of the families `F` and `F'` with the coefficients `c` present the couplings `g` of the bulk and `δ` on
the defect with mesons. -/
def TraceFamily.PresentsMesons (F : TraceFamily q (h+r) S) (F' : TraceFamily (defectTypes q q' r) h S)
    (c : F.Index ⊕ F'.Index → Coeff C R) (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) :
    Prop :=
  (F.Presents (c ∘ Sum.inl) (mesonCouplings.incl g) ∧ F'.Presents (c ∘ Sum.inr) (mesonCouplings.incl δ)) ∧
    ∀ i, Coeff.atOne f (c i) = c i

/-- **Finitely many pairs of couplings with mesons are presented by the same products** of mesons and closed words. -/
theorem exists_presentsMesons {J : Type} [Fintype J] (g : J → MesonSpace q f G P (h+r+(t+s)))
    (δ : J → MesonDefectSpace q q' f G A P) : ∃ (F : TraceFamily q (h+r) (J → Coeff C R))
      (F' : TraceFamily (defectTypes q q' r) h (J → Coeff C R)) (c : J → F.Index ⊕ F'.Index → Coeff C R),
        ((∀ i, (F.word i).Mesonic f) ∧ ∀ i, (F'.word i).Mesonic f) ∧
          ∀ j, F.PresentsMesons F' (c j) (g j) (δ j) := by
  obtain ⟨F, hF, h1⟩ := exists_mesonPresents g
  obtain ⟨F', hF', h2⟩ := exists_mesonPresents δ
  refine ⟨F, F', fun j => Sum.elim (fun i => F.coeff i j) fun i => F'.coeff i j, ⟨hF, hF'⟩,
    fun j => ⟨⟨(h1 j).1, (h2 j).1⟩, ?_⟩⟩
  rintro (i | i)
  · exact (h1 j).2 i
  · exact (h2 j).2 i

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

/-- **The vector field `η^f_(Y,∞)` is a polynomial map of the coefficients** of given products of mesons and closed
words of the bulk and on the defect. -/
theorem mesonDefectEta_polynomial (F : TraceFamily q (h+r) S) (F' : TraceFamily (defectTypes q q' r) h S)
    (hF : ∀ i, (F.word i).Mesonic f) (hF' : ∀ i, (F'.word i).Mesonic f) :
    ∃ E : PolynomialMap (MvPolynomial (Option C) ℂ) (F.Index ⊕ F'.Index) (Coeff C R)
        (Classes (theory G.odd A r).odd h),
      ∀ {c} {g : MesonSpace q f G P (h+r+(t+s))} {δ : MesonDefectSpace q q' f G A P}, F.PresentsMesons F' c g δ →
        (mesonDefectEta hd hc hA hq hq' g δ).val = E.eval c := by
  obtain ⟨E, hE⟩ := F.defectEta_mesons_polynomial (G := G) (A := A) (R := R) (f := f) hq hq' F'
    (((F.withCoeff fun _ => (0 : Coeff C R)).join f).vertexBound P)
  refine ⟨E, fun {c g δ} h1 => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have h5 : (F.withCoeff (c ∘ Sum.inl)).Mesonic f := fun i => ⟨hF i, h4 _⟩
  have h6 : (F'.withCoeff (c ∘ Sum.inr)).Mesonic f := fun i => ⟨hF' i, h4 _⟩
  exact (mesonDefectEta_eq hd hc hA hq hq' g δ h2.1.join (h5.toMesons_join.trans h2.2) h3.1.join
    (h6.toMesons_join.trans h3.2) le_rfl).trans (hE c h4)

/-! ## The vector field of the order zero and its derivative -/

variable (q q' f G A P) in
/-- **The uniform couplings on the defect with mesons without `ħ`.** -/
abbrev LeadingDefectSpace :=
  ↥(leadingCouplings (theory G.odd A r).odd (defectTypes q q' r) f h P (fun l => l.isLeft = true) (h+t))

/-- The uniform coupling `ħ^k y` on the defect, for a coupling `y` with mesons without `ħ`. -/
abbrev LeadingDefectSpace.atOrder (y : LeadingDefectSpace q q' f G A P) (k : ℕ) : MesonDefectSpace q q' f G A P :=
  mesonCouplings.atOrder k y

namespace MesonDefectSpace

variable (δ : MesonDefectSpace q q' f G A P) (k : ℕ)

/-- The part `δ_k` of the order `k` of a uniform coupling on the defect with mesons, the coefficient of `ħ^k`. -/
abbrev order : LeadingDefectSpace q q' f G A P := mesonCouplings.order k δ

/-- The terms of an order less than `k`, the sum of `ħ^j δ_j` over `j < k`. -/
abbrev truncate : MesonDefectSpace q q' f G A P := mesonCouplings.truncate k δ

end MesonDefectSpace

namespace TraceFamily.PresentsMesons

variable {F : TraceFamily q (h+r) S} {F' : TraceFamily (defectTypes q q' r) h S}
  {a b : F.Index ⊕ F'.Index → Coeff C R}

theorem order_zero {g : MesonSpace q f G P (h+r+(t+s))} {δ : MesonDefectSpace q q' f G A P}
    (h1 : F.PresentsMesons F' a g δ) (k : ℕ) : F.PresentsMesons F' (fun i => Boundary.atGenus 0 (Coeff.part k (a i)))
      ((g.order k).atOrder 0) ((δ.order k).atOrder 0) :=
  ⟨⟨h1.1.1.genus k, h1.1.2.genus k⟩, fun i => Coeff.atOne_atGenus_part 0 k (h1.2 i)⟩

theorem truncate {g : MesonSpace q f G P (h+r+(t+s))} {δ : MesonDefectSpace q q' f G A P}
    (h1 : F.PresentsMesons F' a g δ) (k : ℕ) :
    F.PresentsMesons F' (fun i => Coeff.below k (a i)) (g.truncate k) (δ.truncate k) := by
  refine ⟨⟨?_, ?_⟩, fun i => Coeff.atOne_below k (h1.2 i)⟩
  · rw [mesonCouplings.incl_truncate]
    exact h1.1.1.truncate k
  · rw [mesonCouplings.incl_truncate]
    exact h1.1.2.truncate k

variable {x x' : LeadingSpace q f G P (h+r+(t+s))} {y y' : LeadingDefectSpace q q' f G A P}

theorem add (h1 : F.PresentsMesons F' a (x.atOrder 0) (y.atOrder 0))
    (h2 : F.PresentsMesons F' b (x'.atOrder 0) (y'.atOrder 0)) :
    F.PresentsMesons F' (a + b) ((x + x').atOrder 0) ((y + y').atOrder 0) :=
  ⟨⟨h1.1.1.leading_add h2.1.1, h1.1.2.leading_add h2.1.2⟩,
    fun i => (map_add _ _ _).trans (congrArg₂ (· + ·) (h1.2 i) (h2.2 i))⟩

theorem smul (h1 : F.PresentsMesons F' a (x.atOrder 0) (y.atOrder 0)) (z : ℂ) :
    F.PresentsMesons F' (z • a) ((z • x).atOrder 0) ((z • y).atOrder 0) :=
  ⟨⟨h1.1.1.leading_smul z, h1.1.2.leading_smul z⟩, fun i => (map_smul _ _ _).trans (congrArg (z • ·) (h1.2 i))⟩

theorem add_order (h1 : F.PresentsMesons F' a (x.atOrder 0) (y.atOrder 0))
    (h2 : F.PresentsMesons F' b (x'.atOrder 0) (y'.atOrder 0)) : F.PresentsMesons F' (a + genusVariable C ^ 1 • b)
      (x.atOrder 0 + x'.atOrder 1) (y.atOrder 0 + y'.atOrder 1) :=
  ⟨⟨h1.1.1.add (h2.1.1.atOrder 1), h1.1.2.add (h2.1.2.atOrder 1)⟩,
    fun i => (map_add _ _ _).trans (congrArg₂ (· + ·) (h1.2 i) (Coeff.atOne_smul 1 (h2.2 i)))⟩

end TraceFamily.PresentsMesons

/-- The coefficient of `ħ` in `η^f_(Y,∞)(x + ħ x', y + ħ y') - η^f_(Y,∞)(x, y)`, for couplings without `ħ`. -/
theorem mesonDefectEta_sub {F : TraceFamily q (h+r) S} {F' : TraceFamily (defectTypes q q' r) h S}
    {E : PolynomialMap (MvPolynomial (Option C) ℂ) (F.Index ⊕ F'.Index) (Coeff C R) (Classes (theory G.odd A r).odd h)}
    (hE : ∀ {c} {g : MesonSpace q f G P (h+r+(t+s))} {δ : MesonDefectSpace q q' f G A P},
      F.PresentsMesons F' c g δ → (mesonDefectEta hd hc hA hq hq' g δ).val = E.eval c)
    {x x' : LeadingSpace q f G P (h+r+(t+s))} {y y' : LeadingDefectSpace q q' f G A P}
    {a b : F.Index ⊕ F'.Index → Coeff C R} (h1 : F.PresentsMesons F' a (x.atOrder 0) (y.atOrder 0))
    (h2 : F.PresentsMesons F' b (x'.atOrder 0) (y'.atOrder 0)) :
    ((mesonDefectEta hd hc hA hq hq' (x.atOrder 0 + x'.atOrder 1) (y.atOrder 0 + y'.atOrder 1)).order 1 -
      (mesonDefectEta hd hc hA hq hq' (x.atOrder 0) (y.atOrder 0)).order 1).val =
        (Coeff.part 0).lTensor _ (E.deriv a b) :=
  E.genus_one_sub (e := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' (x.atOrder 0) (y.atOrder 0)))
    (e' := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' (x.atOrder 0 + x'.atOrder 1)
      (y.atOrder 0 + y'.atOrder 1))) (hE h1) (hE (h1.add_order h2))

/-- **The vector field on the coupling of the defect of the order zero in `ħ`**: the coefficient of `ħ^0` in
`η^f_(Y,∞)(x, y)`, for couplings `x` of the bulk and `y` on the defect with mesons without `ħ`. -/
def leadingDefectEta (x : LeadingSpace q f G P (h+r+(t+s))) (y : LeadingDefectSpace q q' f G A P) :
    LeadingSpace (defectTypes q q' r) f (theory G.odd A r) P (h+t+1) :=
  (mesonDefectEta hd hc hA hq hq' (x.atOrder 0) (y.atOrder 0)).order 0

/-- **The derivative of the vector field of the order zero** at `(x, y)`, a linear map of the pairs `(x', y')` of
directions. It is defined as the coefficient of `ħ` in `η^f_(Y,∞)(x + ħ x', y + ħ y') - η^f_(Y,∞)(x, y)`. By
`leadingDefectDerivative_hasDerivAt` it is the derivative. -/
def leadingDefectDerivative (x : LeadingSpace q f G P (h+r+(t+s))) (y : LeadingDefectSpace q q' f G A P) :
    LeadingSpace q f G P (h+r+(t+s)) × LeadingDefectSpace q q' f G A P →ₗ[ℂ]
      LeadingSpace (defectTypes q q' r) f (theory G.odd A r) P (h+t+1) where
  toFun v := (mesonDefectEta hd hc hA hq hq' (x.atOrder 0 + v.1.atOrder 1) (y.atOrder 0 + v.2.atOrder 1)).order 1 -
    (mesonDefectEta hd hc hA hq hq' (x.atOrder 0) (y.atOrder 0)).order 1
  map_add' v v' := by
    obtain ⟨F, F', c, h1, h2⟩ := exists_presentsMesons ![x.atOrder 0, v.1.atOrder 0, v'.1.atOrder 0]
      ![y.atOrder 0, v.2.atOrder 0, v'.2.atOrder 0]
    obtain ⟨E, hE⟩ := mesonDefectEta_polynomial (P := P) hd hc hA hq hq' F F' h1.1 h1.2
    refine Subtype.ext ((mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (TraceFamily.PresentsMesons.add (h2 1)
      (h2 2))).trans ?_)
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) (mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (h2 1))
      (mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (h2 2))).symm
  map_smul' z v := by
    obtain ⟨F, F', c, h1, h2⟩ := exists_presentsMesons ![x.atOrder 0, v.1.atOrder 0] ![y.atOrder 0, v.2.atOrder 0]
    obtain ⟨E, hE⟩ := mesonDefectEta_polynomial (P := P) hd hc hA hq hq' F F' h1.1 h1.2
    refine Subtype.ext ((mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (TraceFamily.PresentsMesons.smul (h2 1)
      z)).trans ?_)
    rw [map_smul, map_smul]
    exact (congrArg (z • ·) (mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (h2 1))).symm

/-- **M4 (a) with a defect and mesons: the derivative.** For all couplings `x` and `x'` of the bulk and `y` and `y'` on
the defect with mesons without `ħ` and every linear functional `w` the function
`z ↦ w(leadingDefectEta (x + z x') (y + z y'))` of a complex variable has the derivative
`w(leadingDefectDerivative x y (x', y'))` at `z = 0`. -/
theorem leadingDefectDerivative_hasDerivAt (x x' : LeadingSpace q f G P (h+r+(t+s)))
    (y y' : LeadingDefectSpace q q' f G A P) (w : Module.Dual ℂ (Classes (theory G.odd A r).odd h ⊗[ℂ] Boundary C R)) :
    HasDerivAt (fun z : ℂ => w (leadingDefectEta hd hc hA hq hq' (x + z • x') (y + z • y')).val)
      (w (leadingDefectDerivative hd hc hA hq hq' x y (x', y')).val) 0 := by
  obtain ⟨F, F', c, h1, h2⟩ := exists_presentsMesons ![x.atOrder 0, x'.atOrder 0] ![y.atOrder 0, y'.atOrder 0]
  obtain ⟨E, hE⟩ := mesonDefectEta_polynomial (P := P) hd hc hA hq hq' F F' h1.1 h1.2
  have h3 : (leadingDefectDerivative hd hc hA hq hq' x y (x', y')).val = _ :=
    mesonDefectEta_sub hd hc hA hq hq' hE (h2 0) (h2 1)
  rw [h3]
  exact E.genus_hasDerivAt (e := fun z => mesonCouplings.incl (mesonDefectEta hd hc hA hq hq'
    ((x + z • x').atOrder 0) ((y + z • y').atOrder 0))) (fun z => hE (TraceFamily.PresentsMesons.add (h2 0)
      (TraceFamily.PresentsMesons.smul (h2 1) z))) w

variable (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P)

/-- **M4 (a) with a defect and mesons: the coefficient of `ħ^0`** in `η^f_(Y,∞)(g, δ)` is `leadingDefectEta g_0 δ_0`, a
function of the parts of the order zero. -/
theorem mesonDefectEta_order_zero : (mesonDefectEta hd hc hA hq hq' g δ).order 0 =
    leadingDefectEta hd hc hA hq hq' (g.order 0) (δ.order 0) := by
  obtain ⟨F, F', c, h1, h2⟩ := exists_presentsMesons (fun _ : Unit => g) fun _ => δ
  obtain ⟨E, hE⟩ := mesonDefectEta_polynomial (P := P) hd hc hA hq hq' F F' h1.1 h1.2
  exact mesonCouplings.inclLeading_injective (E.genus_zero (e := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' g
    δ)) (e' := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' ((g.order 0).atOrder 0) ((δ.order 0).atOrder 0)))
      (hE (h2 ())) (hE ((h2 ()).order_zero 0)))

/-- **M4 (a) with a defect and mesons: the coefficient of `ħ^k`** in `η^f_(Y,∞)(g, δ)` for `k > 0`. It is the derivative
of `leadingDefectEta` at `(g_0, δ_0)`, applied to `(g_k, δ_k)`, plus a function of the parts of an order less than `k`:
the coefficient of `ħ^k` in `η^f_(Y,∞)` of the terms of `g` and `δ` of an order less than `k`. -/
theorem mesonDefectEta_order {k : ℕ} (hk : 0 < k) : (mesonDefectEta hd hc hA hq hq' g δ).order k =
    leadingDefectDerivative hd hc hA hq hq' (g.order 0) (δ.order 0) (g.order k, δ.order k) +
      (mesonDefectEta hd hc hA hq hq' (g.truncate k) (δ.truncate k)).order k := by
  obtain ⟨F, F', c, h1, h2⟩ := exists_presentsMesons (fun _ : Unit => g) fun _ => δ
  obtain ⟨E, hE⟩ := mesonDefectEta_polynomial (P := P) hd hc hA hq hq' F F' h1.1 h1.2
  refine mesonCouplings.inclLeading_injective ((E.genus_pos hk
    (e := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' g δ))
    (e' := mesonCouplings.incl (mesonDefectEta hd hc hA hq hq' (g.truncate k) (δ.truncate k)))
      (hE (h2 ())) (hE ((h2 ()).truncate k)) (x := mesonCouplings.inclLeading
        (leadingDefectDerivative hd hc hA hq hq' (g.order 0) (δ.order 0) (g.order k, δ.order k))) ?_).trans rfl)
  exact mesonDefectEta_sub hd hc hA hq hq' hE ((h2 ()).order_zero 0) ((h2 ()).order_zero k)

variable (hG : G.fields.Compatible)

/-- **M4 (a) with a defect and mesons: the equations order by order.** Both vector fields are zero at `(g, δ)` if and
only if they are zero in the order zero at `(g_0, δ_0)`, and for every `k > 0` the parts `(g_k, δ_k)` are a solution of
two linear equations whose right sides are functions of the parts of an order less than `k`. -/
theorem mesonDefectEta_eq_zero_iff_order :
    mesonEta (Defect.dim_pos hc) hG hq g = 0 ∧ mesonDefectEta hd hc hA hq hq' g δ = 0 ↔
      (leadingEta (Defect.dim_pos hc) hG hq (g.order 0) = 0 ∧
        leadingDefectEta hd hc hA hq hq' (g.order 0) (δ.order 0) = 0) ∧ ∀ k, 0 < k →
          leadingDerivative (Defect.dim_pos hc) hG hq (g.order 0) (g.order k) =
            -(mesonEta (Defect.dim_pos hc) hG hq (g.truncate k)).order k ∧
          leadingDefectDerivative hd hc hA hq hq' (g.order 0) (δ.order 0) (g.order k, δ.order k) =
            -(mesonDefectEta hd hc hA hq hq' (g.truncate k) (δ.truncate k)).order k := by
  rw [← mesonDefectEta_order_zero]
  refine (and_congr (mesonEta_eq_zero_iff_order _ hG hq g)
    (mesonCouplings.eq_zero_iff _ fun k => mesonDefectEta_order hd hc hA hq hq' g δ)).trans ?_
  exact ⟨fun h1 => ⟨⟨h1.1.1, h1.2.1⟩, fun k hk => ⟨h1.1.2 k hk, h1.2.2 k hk⟩⟩,
    fun h1 => ⟨⟨h1.1.1, fun k hk => (h1.2 k hk).1⟩, h1.1.2, fun k hk => (h1.2 k hk).2⟩⟩

end HTProof.Uniform
end
