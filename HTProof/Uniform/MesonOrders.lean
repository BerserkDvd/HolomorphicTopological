module

public import HTProof.Uniform.MesonEta
public import HTProof.Uniform.SingletGenus

/-!
# The vector field with mesons, order by order in `ħ`

Layer D, statement M4 (a) of `SPEC.md`, section 8, for the uniform couplings with mesons of M9. A uniform coupling `g`
with mesons is the sum of `ħ^k g_k` over the orders `k`, where `ħ` is the variable of the coefficients, and
`g_k = g.order k` is a coupling with mesons without `ħ`. These couplings are the space `LeadingSpace q f G P d`. For a
coupling `x` without `ħ` let `leadingEta x` be the coefficient of `ħ^0` in `η^f_∞(x)`.

* `mesonEta_order_zero`: the coefficient of `ħ^0` in `η^f_∞(g)` is `leadingEta g_0`.
* `leadingDerivative_hasDerivAt`: the linear map `leadingDerivative x` is the derivative of `leadingEta` at `x`.
* `mesonEta_order`: for `k > 0` the coefficient of `ħ^k` in `η^f_∞(g)` is `leadingDerivative g_0 g_k` plus the
  coefficient of `ħ^k` in `η^f_∞(g_0 + ħ g_1 + ⋯ + ħ^(k-1) g_(k-1))`.
* `mesonEta_eq_zero_iff_order`: so `η^f_∞(g) = 0` is an equation for `g_0`, and for every `k > 0` a linear equation for
  `g_k` whose right side is a function of `g_0, …, g_(k-1)`.

As in `GenusOrder.lean` the vector field is a polynomial map of the coefficients of given words (`mesonEta_polynomial`).
The parts of a coupling (`mesonCouplings.order`) are defined also for couplings with free letters, as they are on a
defect. In the names of `GenusOrder.lean` the variable is `ħ²`, here it is `ħ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {f : A} {H T d : ℕ} {R S : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι H T} {P : Parameters R} {free : ι → Prop}

/-! ## Maps of the polynomials in `ħ` and the `ν_a` -/

/-- **Linear maps of the polynomials** which preserve the polynomials without `ν_f` respect the uniform couplings with
mesons. -/
theorem mesonCouplings_onPolynomials {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ mesonCouplings odd q f H P free d)
    {v : Coeff A R →ₗ[ℂ] Coeff A R} (hv : v ∈ Coeff.onPolynomials A R)
    (h : ∀ c, Coeff.atOne f c = c → Coeff.atOne f (v c) = v c) :
    v.lTensor _ y ∈ mesonCouplings odd q f H P free d := by
  obtain ⟨g, h1, h2, rfl⟩ := mem_mesonCouplings_iff.mp hy
  exact mem_mesonCouplings_iff.mpr ⟨g.map v, h1.onPolynomials hv, fun i => ⟨(h2 i).1, h _ (h2 i).2⟩, g.sum_map v⟩

namespace Coeff

/-- The multiplication with a power of the variable `ħ`. -/
theorem smul_eq_loop (k : ℕ) (c : Coeff A R) : genusVariable A ^ k • c = loop k * c :=
  Algebra.smul_def (A := Coeff A R) (genusVariable A ^ k) c

theorem atOne_smul (k : ℕ) {c : Coeff A R} (hc : atOne f c = c) :
    atOne f (genusVariable A ^ k • c) = genusVariable A ^ k • c := by
  rw [smul_eq_loop, map_mul, atOne_loop, hc]

theorem atOne_atGenus_part (j k : ℕ) {c : Coeff A R} (hc : atOne f c = c) :
    atOne f (Boundary.atGenus j (part k c)) = Boundary.atGenus j (part k c) := by
  rw [atOne_atGenus, ← part_atOne, hc]

theorem atOne_below (k : ℕ) {c : Coeff A R} (hc : atOne f c = c) : atOne f (below k c) = below k c := by
  rw [below, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => atOne_atGenus_part j j hc

end Coeff

/-! ## The orders of a uniform coupling with mesons -/

/-- **The uniform couplings with mesons without `ħ`.** They have coefficients in the polynomials in the `ν_a`, `a ≠ f`,
and they are uniform couplings with mesons if these are taken as polynomials in `ħ` and the `ν_a`. -/
def leadingCouplings (odd : ι → Bool) (q : Types ι A) (f : A) (H : ℕ) (P : Parameters R) (free : ι → Prop) (d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Boundary A R) :=
  (mesonCouplings odd q f H P free d).comap ((Boundary.atGenus 0).lTensor (Classes odd H))

theorem leadingCouplings_le : leadingCouplings odd q f H P free d ≤ planarCouplings odd q H P free d :=
  fun _ hx => mesonCouplings_le (f := f) hx

namespace mesonCouplings

/-- A uniform coupling with mesons as an element of the space of all products of closed words. -/
abbrev incl : ↥(mesonCouplings odd q f H P free d) →ₗ[ℂ] ↥(couplings odd q H P free d) :=
  Submodule.inclusion mesonCouplings_le

/-- A uniform coupling with mesons without `ħ` as an element of the space of all products of closed words. -/
abbrev inclLeading : ↥(leadingCouplings odd q f H P free d) →ₗ[ℂ] ↥(planarCouplings odd q H P free d) :=
  Submodule.inclusion leadingCouplings_le

/-- **The multiplication with `ħ^k`** of a coupling with mesons without `ħ`. -/
def atOrder (k : ℕ) : ↥(leadingCouplings odd q f H P free d) →ₗ[ℂ] ↥(mesonCouplings odd q f H P free d) :=
  ((Boundary.atGenus k).lTensor _).restrict fun x hx => by
    have h : Boundary.atGenus (A := A) (R := R) k =
        (Algebra.lsmul ℂ ℂ (Coeff A R) (genusVariable A ^ k) : Coeff A R →ₗ[ℂ] Coeff A R).comp (Boundary.atGenus 0) :=
      LinearMap.ext fun c => (Coeff.smul_atGenus k 0 c).symm
    rw [h, LinearMap.lTensor_comp_apply]
    exact mesonCouplings_onPolynomials hx (Coeff.smul_mem_onPolynomials _) fun c hc => Coeff.atOne_smul k hc

/-- **The part of the order `k`** of a uniform coupling with mesons, the coefficient of `ħ^k`. -/
def order (k : ℕ) : ↥(mesonCouplings odd q f H P free d) →ₗ[ℂ] ↥(leadingCouplings odd q f H P free d) :=
  ((Coeff.part k).lTensor _).restrict fun y hy => by
    rw [leadingCouplings, Submodule.mem_comap, ← LinearMap.lTensor_comp_apply]
    exact mesonCouplings_onPolynomials hy (Coeff.atGenus_part_mem 0 k) fun c hc => Coeff.atOne_atGenus_part 0 k hc

variable (k : ℕ) (g : ↥(mesonCouplings odd q f H P free d))

/-- **The term `ħ^k g_k` of the order `k`** is again a uniform coupling with mesons. -/
def orderTerm : ↥(mesonCouplings odd q f H P free d) := atOrder k (order k g)

/-- **The terms of an order less than `k`**: the sum of `ħ^j g_j` over `j < k`. -/
def truncate : ↥(mesonCouplings odd q f H P free d) := ∑ j ∈ Finset.range k, orderTerm j g

theorem incl_atOrder (x : ↥(leadingCouplings odd q f H P free d)) :
    incl (atOrder k x) = couplings.atGenus k (inclLeading x) := rfl

theorem inclLeading_order : inclLeading (order k g) = couplings.genus k (incl g) := rfl

theorem incl_truncate : incl (truncate k g) = couplings.truncate k (incl g) := by
  rw [truncate, map_sum]
  rfl

theorem inclLeading_injective : Function.Injective
    (inclLeading : ↥(leadingCouplings odd q f H P free d) → ↥(planarCouplings odd q H P free d)) :=
  Submodule.inclusion_injective _

theorem incl_injective : Function.Injective
    (incl : ↥(mesonCouplings odd q f H P free d) → ↥(couplings odd q H P free d)) := Submodule.inclusion_injective _

/-- **A uniform coupling with mesons is the sum of its terms**: it is the sum of the terms of an order less than `k`,
for all large `k`. -/
theorem exists_truncate : ∃ n, ∀ k, n ≤ k → truncate k g = g := by
  obtain ⟨n, hn⟩ := couplings.exists_truncate (incl g)
  exact ⟨n, fun k hk => incl_injective ((incl_truncate k g).trans (hn k hk))⟩

/-- The parts of the terms of an order less than `k`. -/
theorem order_truncate (j : ℕ) : order j (truncate k g) = if j < k then order j g else 0 := by
  refine inclLeading_injective ((congrArg (couplings.genus j) (incl_truncate k g)).trans ?_)
  rw [couplings.genus_truncate]
  split_ifs
  · rfl
  · rw [map_zero]

variable {k g} in
/-- The terms of an order less than `k` are a function of the parts of an order less than `k`. -/
theorem truncate_congr {g' : ↥(mesonCouplings odd q f H P free d)} (h : ∀ j < k, order j g = order j g') :
    truncate k g = truncate k g' :=
  Finset.sum_congr rfl fun j hj => congrArg (atOrder j) (h j (Finset.mem_range.mp hj))

/-- Let `x k + y k` be the part of the order `k` of a coupling with mesons for all `k > 0`. The coupling is zero if and
only if its part of the order zero is zero and `x k = -y k` for all `k > 0`. -/
theorem eq_zero_iff {x y : ℕ → ↥(leadingCouplings odd q f H P free d)} (h : ∀ k, 0 < k → order k g = x k + y k) :
    g = 0 ↔ order 0 g = 0 ∧ ∀ k, 0 < k → x k = -y k := by
  have h1 := couplings.eq_zero_iff (incl g) (x := fun k => inclLeading (x k)) (y := fun k => inclLeading (y k))
    fun k hk => (congrArg inclLeading (h k hk)).trans (map_add _ _ _)
  rw [map_eq_zero_iff _ incl_injective] at h1
  refine h1.trans (and_congr ?_ (forall₂_congr fun k _ => ?_))
  · rw [← inclLeading_order, map_eq_zero_iff _ inclLeading_injective]
  · refine ⟨fun h2 => inclLeading_injective (h2.trans (Subtype.ext rfl)), fun h2 => ?_⟩
    rw [h2]
    exact Subtype.ext rfl

end mesonCouplings

/-! ## The same words with different coefficients -/

/-- **Finitely many couplings with mesons are presented by the same products** of mesons and closed words. -/
theorem exists_mesonPresents {J : Type} [Fintype J] (g : J → ↥(mesonCouplings odd q f H P free d)) :
    ∃ F : TraceFamily q H (J → Coeff A R), (∀ i, (F.word i).Mesonic f) ∧
      ∀ j, F.Presents (fun i => F.coeff i j) (mesonCouplings.incl (g j)) ∧
        ∀ i, Coeff.atOne f (F.coeff i j) = F.coeff i j := by
  choose F hF hm hs using fun j => mem_mesonCouplings_iff.mp (g j).2
  refine ⟨⟨Σ j, (F j).Index, inferInstance, fun x => (F x.1).word x.2, fun x => (F x.1).parity x.2,
    fun x => Pi.single x.1 ((F x.1).coeff x.2)⟩, fun x => (hm x.1 x.2).1, fun j => ⟨⟨fun x => ?_, ?_⟩, fun x => ?_⟩⟩
  · obtain ⟨j', i⟩ := x
    obtain ⟨h1, h2, h3⟩ := hF j' i
    refine ⟨h1, ?_⟩
    by_cases h : j = j'
    · subst h
      simp only [TraceFamily.withCoeff, Pi.single_eq_same]
      exact ⟨h2, h3⟩
    · simp only [TraceFamily.withCoeff, Pi.single_eq_of_ne h, map_zero, smul_zero, zero_mem, true_or, and_self]
  · refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ h => ?_).trans ?_)
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [TraceFamily.withCoeff, Pi.single_eq_of_ne h.symm, tmul_zero]
    · refine Eq.trans ?_ (hs j)
      rw [TraceFamily.sum]
      simp only [TraceFamily.withCoeff, Pi.single_eq_same]
  · obtain ⟨j', i⟩ := x
    by_cases h : j = j'
    · subst h
      simp only [Pi.single_eq_same]
      exact (hm j i).2
    · simp only [Pi.single_eq_of_ne h, map_zero]

namespace TraceFamily.Presents

variable {F : TraceFamily q H S} {a b : F.Index → Coeff A R} {x y : ↥(leadingCouplings odd q f H P free d)}

theorem leading_add (h : F.Presents a (mesonCouplings.incl (mesonCouplings.atOrder 0 x)))
    (h' : F.Presents b (mesonCouplings.incl (mesonCouplings.atOrder 0 y))) :
    F.Presents (a + b) (mesonCouplings.incl (mesonCouplings.atOrder 0 (x + y))) :=
  planar_add (x := mesonCouplings.inclLeading x) (y := mesonCouplings.inclLeading y) h h'

theorem leading_smul (h : F.Presents a (mesonCouplings.incl (mesonCouplings.atOrder 0 x))) (z : ℂ) :
    F.Presents (z • a) (mesonCouplings.incl (mesonCouplings.atOrder 0 (z • x))) :=
  planar_smul (x := mesonCouplings.inclLeading x) h z

theorem atOrder (h : F.Presents a (mesonCouplings.incl (mesonCouplings.atOrder 0 x))) (k : ℕ) :
    F.Presents (genusVariable A ^ k • a) (mesonCouplings.incl (mesonCouplings.atOrder k x)) :=
  atGenus (x := mesonCouplings.inclLeading x) h k

end TraceFamily.Presents

/-! ## The vector field as a polynomial map of the coefficients -/

/-- A weight times the product of the coefficients of a tuple of words is multilinear over the polynomials in `ħ` and
the `ν_a`. -/
theorem isPolynomialMap_collect {I V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (z : MvPolynomial (Option A) ℂ)
    (s t : Fin (n + 1) → ℕ) (u : Fin (n + 1) → I) (y : V) : IsPolynomialMap (MvPolynomial (Option A) ℂ)
      fun c : I → Coeff A R => y ⊗ₜ[ℂ] ((z ⊗ₜ[ℂ] 1 : Coeff A R) * collect s t (c ∘ u) Finset.univ) := by
  let ε : ℂ := koszulPairs (fun i j => interchange (t i) (s j)) (List.ofFn id)
  obtain ⟨F, hF⟩ := IsPolynomialMap.term y ((algebraMap ℂ (MvPolynomial (Option A) ℂ) ε * z) •
    MultilinearMap.mkPiAlgebraFin (MvPolynomial (Option A) ℂ) (n + 1) (Coeff A R)) u
  refine ⟨F, fun c => Eq.trans (congrArg (y ⊗ₜ[ℂ] ·) ?_) (hF c)⟩
  rw [smul_apply, MultilinearMap.mkPiAlgebraFin_apply, mul_smul, algebraMap_smul, collect, mul_smul_comm, indices_univ,
    List.map_ofFn]
  exact congrArg (ε • ·) (Algebra.smul_def (A := Coeff A R) z _).symm

/-- **The sum over the graphs is a polynomial map of the coefficients** of given products of words, if in every graph
the mesons at each vertex are joined to one closed word, and the new words are cut into mesons. -/
theorem TraceFamily.eta_mesons_polynomial (hq : Opposite q G) (F : TraceFamily q H S) (ε : ℂ) (N : ℕ) :
    ∃ E : PolynomialMap (MvPolynomial (Option A) ℂ) F.Index (Coeff A R) (Classes G.odd H),
      ∀ a : F.Index → Coeff A R, (∀ i, Coeff.atOne f (a i) = a i) →
        toMesons q f (((F.withCoeff a).join f).eta G ε N) = E.eval a := by
  let w (i : F.Index) : TraceWord q H := (F.word i).join f
  let y {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x))) : Classes G.odd H :=
    traceClass G.odd H (labels (lists x) ∘ freeLabel p)
      (Strings.cut (rowsOf q f (labels (lists x) ∘ freeLabel p)) (newWords p (nextAll x)))
        (G.output (labels (lists x)) ε p (tensorJets (jets (lists x))))
  let z {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x))) : MvPolynomial (Option A) ℂ :=
    MvPolynomial.X none ^ mesonOrder q f p (nextAll x) (labels (lists x)) *
      ∏ l : OtherLines q f p (nextAll x) (labels (lists x)),
        MvPolynomial.X (some (lineType p (nextAll x) q (labels (lists x)) l.1))
  let V (a : F.Index → Coeff A R) : Classes G.odd H ⊗[ℂ] Coeff A R := ∑ k : Fin (N - 2),
    (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ u : Fin (k + 2) → F.Index, ∑ p, y (w ∘ u) p ⊗ₜ[ℂ]
      ((z (w ∘ u) p ⊗ₜ[ℂ] 1 : Coeff A R) * collect (degree G.odd ∘ lists (w ∘ u)) (F.parity ∘ u) (a ∘ u) Finset.univ)
  obtain ⟨E, hE⟩ : IsPolynomialMap (MvPolynomial (Option A) ℂ) V :=
    .sum fun k => (IsPolynomialMap.sum fun u => .sum fun p => isPolynomialMap_collect _ _ _ u _).smul _
  refine ⟨E, fun a ha => Eq.trans ?_ (hE a)⟩
  rw [TraceFamily.eta, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [bracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => (toMesons_bracketTerm _ _ _ _ p hq).trans ?_
  have h3 : Coeff.fold f ∘ (((F.withCoeff a).join f).coeff ∘ u) = a ∘ u :=
    funext fun v => Coeff.fold_unfold (ha (u v))
  rw [h3, ← mul_assoc, Coeff.loop, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rfl

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **The vector field `η^f_∞` is a polynomial map of the coefficients** of given products of mesons and closed words.
-/
theorem mesonEta_polynomial (F : TraceFamily q H S) (hF : ∀ i, (F.word i).Mesonic f) :
    ∃ E : PolynomialMap (MvPolynomial (Option A) ℂ) F.Index (Coeff A R) (Classes G.odd H),
      ∀ {a : F.Index → Coeff A R} {g : MesonSpace q f G P (H + T)}, F.Presents a (mesonCouplings.incl g) →
        (∀ i, Coeff.atOne f (a i) = a i) → (mesonEta hd hG hq g).val = E.eval a := by
  obtain ⟨E, hE⟩ := F.eta_mesons_polynomial (f := f) (R := R) hq (loopSign (H + T)) P.bound
  refine ⟨E, fun {a g} h ha => ?_⟩
  -- the presentation in which the mesons of each term are joined
  have h1 : (F.withCoeff a).Mesonic f := fun i => ⟨hF i, ha i⟩
  have h2 : toMesons q f (((F.withCoeff a).join f).sum G.odd) = g.val := h1.toMesons_join.trans h.2
  exact (mesonEta_eq hd hG hq g h.1.join h2 P.nil).trans (hE a ha)

/-! ## The vector field of the order zero and its derivative -/

variable (q f G P) in
/-- **The uniform couplings of the bulk with mesons without `ħ`**, of the parity `d`. -/
abbrev LeadingSpace (d : ℕ) := ↥(leadingCouplings G.odd q f H P (fun _ => False) d)

/-- The uniform coupling `ħ^k x`, for a coupling `x` with mesons without `ħ`. -/
abbrev LeadingSpace.atOrder (x : LeadingSpace q f G P d) (k : ℕ) : MesonSpace q f G P d := mesonCouplings.atOrder k x

namespace MesonSpace

variable (g : MesonSpace q f G P d) (k : ℕ)

/-- The part `g_k` of the order `k` of a uniform coupling with mesons, the coefficient of `ħ^k`. -/
abbrev order : LeadingSpace q f G P d := mesonCouplings.order k g

/-- The term `ħ^k g_k` of a uniform coupling with mesons. -/
abbrev orderTerm : MesonSpace q f G P d := mesonCouplings.orderTerm k g

/-- The terms of an order less than `k`, the sum of `ħ^j g_j` over `j < k`. -/
abbrev truncate : MesonSpace q f G P d := mesonCouplings.truncate k g

end MesonSpace

/-- The coefficient of `ħ` in `η^f_∞(x + ħ y) - η^f_∞(x)`, for couplings `x` and `y` without `ħ`. -/
theorem mesonEta_sub {F : TraceFamily q H S} {E : PolynomialMap (MvPolynomial (Option A) ℂ) F.Index (Coeff A R)
    (Classes G.odd H)} (hE : ∀ {a} {g : MesonSpace q f G P (H + T)}, F.Presents a (mesonCouplings.incl g) →
      (∀ i, Coeff.atOne f (a i) = a i) → (mesonEta hd hG hq g).val = E.eval a) {x y : LeadingSpace q f G P (H + T)}
    {a b : F.Index → Coeff A R} (hx : F.Presents a (mesonCouplings.incl (x.atOrder 0)))
    (ha : ∀ i, Coeff.atOne f (a i) = a i) (hy : F.Presents b (mesonCouplings.incl (y.atOrder 0)))
    (hb : ∀ i, Coeff.atOne f (b i) = b i) :
    ((mesonEta hd hG hq (x.atOrder 0 + y.atOrder 1)).order 1 - (mesonEta hd hG hq (x.atOrder 0)).order 1).val =
      (Coeff.part 0).lTensor _ (E.deriv a b) := by
  have h1 : F.Presents (a + genusVariable A ^ 1 • b) (mesonCouplings.incl (x.atOrder 0 + y.atOrder 1)) :=
    hx.add (hy.atOrder 1)
  exact E.genus_one_sub (e := mesonCouplings.incl (mesonEta hd hG hq (x.atOrder 0)))
    (e' := mesonCouplings.incl (mesonEta hd hG hq (x.atOrder 0 + y.atOrder 1))) (hE hx ha) (hE h1 fun i =>
      (map_add _ _ _).trans (congrArg₂ (· + ·) (ha i) (Coeff.atOne_smul 1 (hb i))))

/-- **The vector field of the order zero in `ħ`**, the function `η^(0)` of `SPEC.md` for couplings with mesons: the
coefficient of `ħ^0` in `η^f_∞(x)`, for a coupling `x` without `ħ`. -/
def leadingEta (x : LeadingSpace q f G P (H + T)) : LeadingSpace q f G P (H + T + 1) :=
  (mesonEta hd hG hq (x.atOrder 0)).order 0

/-- **The derivative of the vector field of the order zero** at `x`, a linear map of the direction `y`. It is defined as
the coefficient of `ħ` in `η^f_∞(x + ħ y) - η^f_∞(x)`. By `leadingDerivative_hasDerivAt` it is the derivative. -/
def leadingDerivative (x : LeadingSpace q f G P (H + T)) :
    LeadingSpace q f G P (H + T) →ₗ[ℂ] LeadingSpace q f G P (H + T + 1) where
  toFun y := (mesonEta hd hG hq (x.atOrder 0 + y.atOrder 1)).order 1 - (mesonEta hd hG hq (x.atOrder 0)).order 1
  map_add' y y' := by
    obtain ⟨F, hF, hf⟩ := exists_mesonPresents ![x.atOrder 0, y.atOrder 0, y'.atOrder 0]
    obtain ⟨E, hE⟩ := mesonEta_polynomial (P := P) hd hG hq F hF
    refine Subtype.ext ((mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 ((hf 1).1.leading_add (hf 2).1) fun i =>
      (map_add _ _ _).trans (congrArg₂ (· + ·) ((hf 1).2 i) ((hf 2).2 i))).trans ?_)
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) (mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 (hf 1).1 (hf 1).2)
      (mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 (hf 2).1 (hf 2).2)).symm
  map_smul' z y := by
    obtain ⟨F, hF, hf⟩ := exists_mesonPresents ![x.atOrder 0, y.atOrder 0]
    obtain ⟨E, hE⟩ := mesonEta_polynomial (P := P) hd hG hq F hF
    refine Subtype.ext ((mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 ((hf 1).1.leading_smul z) fun i =>
      (map_smul _ _ _).trans (congrArg (z • ·) ((hf 1).2 i))).trans ?_)
    rw [map_smul, map_smul]
    exact (congrArg (z • ·) (mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 (hf 1).1 (hf 1).2)).symm

/-- **M4 (a) with mesons: the derivative.** For all couplings `x` and `y` with mesons without `ħ` and every linear
functional `w` the function `z ↦ w(leadingEta (x + z y))` of a complex variable has the derivative
`w(leadingDerivative x y)` at `z = 0`. -/
theorem leadingDerivative_hasDerivAt (x y : LeadingSpace q f G P (H + T))
    (w : Module.Dual ℂ (Classes G.odd H ⊗[ℂ] Boundary A R)) :
    HasDerivAt (fun z : ℂ => w (leadingEta hd hG hq (x + z • y)).val) (w (leadingDerivative hd hG hq x y).val) 0 := by
  obtain ⟨F, hF, hf⟩ := exists_mesonPresents ![x.atOrder 0, y.atOrder 0]
  obtain ⟨E, hE⟩ := mesonEta_polynomial (P := P) hd hG hq F hF
  have h : (leadingDerivative hd hG hq x y).val = _ := mesonEta_sub hd hG hq hE (hf 0).1 (hf 0).2 (hf 1).1 (hf 1).2
  rw [h]
  exact E.genus_hasDerivAt (e := fun z => mesonCouplings.incl (mesonEta hd hG hq ((x + z • y).atOrder 0)))
    (fun z => hE ((hf 0).1.leading_add ((hf 1).1.leading_smul z)) fun i => (map_add _ _ _).trans
      (congrArg₂ (· + ·) ((hf 0).2 i) ((map_smul _ _ _).trans (congrArg (z • ·) ((hf 1).2 i))))) w

variable (g : MesonSpace q f G P (H + T))

/-- **M4 (a) with mesons: the coefficient of `ħ^0`** in `η^f_∞(g)` is `leadingEta g_0`, a function of the part of the
order zero. -/
theorem mesonEta_order_zero : (mesonEta hd hG hq g).order 0 = leadingEta hd hG hq (g.order 0) := by
  obtain ⟨F, hF, hf⟩ := exists_mesonPresents fun _ : Unit => g
  obtain ⟨E, hE⟩ := mesonEta_polynomial (P := P) hd hG hq F hF
  obtain ⟨h1, h2⟩ := hf ()
  exact mesonCouplings.inclLeading_injective (E.genus_zero (e := mesonCouplings.incl (mesonEta hd hG hq g))
    (e' := mesonCouplings.incl (mesonEta hd hG hq ((g.order 0).atOrder 0))) (hE h1 h2)
      (hE (h1.genus 0) fun i => Coeff.atOne_atGenus_part 0 0 (h2 i)))

/-- **M4 (a) with mesons: the coefficient of `ħ^k`** in `η^f_∞(g)` for `k > 0`. It is the derivative of `leadingEta` at
`g_0`, applied to `g_k`, plus a function of `g_0, …, g_(k-1)`: the coefficient of `ħ^k` in `η^f_∞` of the terms of an
order less than `k`. -/
theorem mesonEta_order {k : ℕ} (hk : 0 < k) : (mesonEta hd hG hq g).order k =
    leadingDerivative hd hG hq (g.order 0) (g.order k) + (mesonEta hd hG hq (g.truncate k)).order k := by
  obtain ⟨F, hF, hf⟩ := exists_mesonPresents fun _ : Unit => g
  obtain ⟨E, hE⟩ := mesonEta_polynomial (P := P) hd hG hq F hF
  obtain ⟨h1, h2⟩ := hf ()
  have h3 : F.Presents (fun i => Coeff.below k (F.coeff i ())) (mesonCouplings.incl (g.truncate k)) := by
    rw [mesonCouplings.incl_truncate]
    exact h1.truncate k
  refine mesonCouplings.inclLeading_injective ?_
  refine (E.genus_pos hk (e := mesonCouplings.incl (mesonEta hd hG hq g))
    (e' := mesonCouplings.incl (mesonEta hd hG hq (g.truncate k))) (hE h1 h2)
      (hE h3 fun i => Coeff.atOne_below k (h2 i))
        (x := mesonCouplings.inclLeading (leadingDerivative hd hG hq (g.order 0) (g.order k))) ?_).trans
          rfl
  exact mesonEta_sub hd hG hq hE (h1.genus 0) (fun i => Coeff.atOne_atGenus_part 0 0 (h2 i)) (h1.genus k)
    fun i => Coeff.atOne_atGenus_part 0 k (h2 i)

/-- **M4 (a) with mesons: the equation `η^f_∞(g) = 0` order by order.** It is the equation `leadingEta g_0 = 0` for
`g_0`, and for every `k > 0` a linear equation for `g_k` whose right side is a function of `g_0, …, g_(k-1)`. -/
theorem mesonEta_eq_zero_iff_order : mesonEta hd hG hq g = 0 ↔ leadingEta hd hG hq (g.order 0) = 0 ∧
    ∀ k, 0 < k → leadingDerivative hd hG hq (g.order 0) (g.order k) = -(mesonEta hd hG hq (g.truncate k)).order k := by
  rw [← mesonEta_order_zero]
  exact mesonCouplings.eq_zero_iff _ fun k => mesonEta_order hd hG hq g

end HTProof.Uniform
end
