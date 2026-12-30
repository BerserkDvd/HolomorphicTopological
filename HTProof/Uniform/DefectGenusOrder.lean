module

public import HTProof.Uniform.DefectEta
public import HTProof.Uniform.GenusOrder

/-!
# The vector field on the coupling of a defect genus by genus

Layer D, for statements M4 (a) and M6 of `SPEC.md`, section 8. Let `g` be a uniform coupling of the bulk and `δ` one on
the defect, with the parts `g_k` and `δ_k` of the genus `k`. For couplings `x` of the bulk and `y` on the defect without
`ħ²` let `planarDefectEta x y` be the coefficient of `(ħ²)^0` in `η_(Y,∞)(x, y)`.

* `defectEta_genus_zero`: the coefficient of `(ħ²)^0` in `η_(Y,∞)(g, δ)` is `planarDefectEta g_0 δ_0`.
* `planarDefectDerivative_hasDerivAt`: the linear map `planarDefectDerivative x y` of the pairs of directions is the
  derivative of `planarDefectEta` at `(x, y)`.
* `defectEta_genus`: for `k > 0` the coefficient of `(ħ²)^k` in `η_(Y,∞)(g, δ)` is `planarDefectDerivative g_0 δ_0` at
  `(g_k, δ_k)` plus the coefficient of `(ħ²)^k` in `η_(Y,∞)` of the terms of `g` and `δ` of genus less than `k`.
* `defectEta_eq_zero_iff_genus`: so the equations `η_∞(g) = 0` and `η_(Y,∞)(g, δ) = 0` are equations for `(g_0, δ_0)`,
  and for every `k > 0` linear equations for `(g_k, δ_k)` whose right sides are functions of the parts of genus less
  than `k`.

As in D12 the terms of `δ` with only letters of the bulk fields can have arbitrary coefficients. As in the bulk the
proof uses that `η_(Y,∞)` is a polynomial map of the coefficients of given words (`defectEta_polynomial`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner)
open Pairing.Defect (marked)
open scoped Classical

variable {ι κ C : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {R S : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## The vector field as a polynomial map of the coefficients -/

/-- The contribution of a matching is a polynomial map of the coefficients of the words. -/
theorem isPolynomialMap_defectTerm {I : Type} {n : ℕ} (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (v : Fin (n + 1) → ℕ) (p : Matching (owner (lists x)))
    (u : Fin (n + 1) → I) :
    IsPolynomialMap (MvPolynomial (Option C) ℂ) fun c : I → Coeff C R => defectTerm G A D x v (c ∘ u) p := by
  unfold defectTerm
  dsimp only
  split_ifs
  · exact (isPolynomialMap_surface _ _ _ p u _).smul _
  · exact .zero

/-- The vector field for the words of two families, of the bulk and on the defect, is a polynomial map of the
coefficients of both. -/
theorem TraceFamily.isPolynomialMap_defectEta (f : TraceFamily q (h+r) S) (f' : TraceFamily (defectTypes q q' r) h S)
    (N : ℕ) : IsPolynomialMap (MvPolynomial (Option C) ℂ) fun c : f.Index ⊕ f'.Index → Coeff C R =>
      (f.withCoeff (c ∘ Sum.inl)).defectEta G A (f'.withCoeff (c ∘ Sum.inr)) N := by
  have h1 (c : f.Index ⊕ f'.Index → Coeff C R) :
      (f.withCoeff (c ∘ Sum.inl)).mixedEta G A (f'.withCoeff (c ∘ Sum.inr)) N =
        ∑ k : Fin (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → f.Index ⊕ f'.Index, ∑ p,
          defectTerm G A (marked e) ((jointTraces f f').word ∘ e) ((jointTraces f f').parity ∘ e) (c ∘ e) p := by
    rw [TraceFamily.mixedEta, Finset.sum_range]
    conv_rhs => rw [← Sum.elim_comp_inl_inr c]
    rfl
  refine .add ((f'.isPolynomialMap_eta (loopSign (h+t)) N).comp Sum.inr) (.smul ?_ _)
  simp only [h1]
  exact .sum fun k => (IsPolynomialMap.sum fun e => .sum fun p => isPolynomialMap_defectTerm _ _ _ p e).smul _

/-- The words of the families `f` and `f'` with the coefficients `c` present the couplings `g` of the bulk and `δ` on
the defect. -/
def TraceFamily.PresentsPair (f : TraceFamily q (h+r) S) (f' : TraceFamily (defectTypes q q' r) h S)
    (c : f.Index ⊕ f'.Index → Coeff C R) (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) : Prop :=
  f.Presents (c ∘ Sum.inl) g ∧ f'.Presents (c ∘ Sum.inr) δ

/-- **Finitely many pairs of couplings are presented by the same words.** -/
theorem exists_presentsPair {J : Type} [Fintype J] (g : J → Space q G P (h+r+(t+s)))
    (δ : J → DefectSpace q q' G A P) : ∃ (f : TraceFamily q (h+r) (J → Coeff C R))
      (f' : TraceFamily (defectTypes q q' r) h (J → Coeff C R)) (c : J → f.Index ⊕ f'.Index → Coeff C R),
        ∀ j, f.PresentsPair f' (c j) (g j) (δ j) := by
  obtain ⟨f, hf⟩ := exists_presents g
  obtain ⟨f', hf'⟩ := exists_presents δ
  exact ⟨f, f', fun j => Sum.elim (fun i => f.coeff i j) fun i => f'.coeff i j, fun j => ⟨hf j, hf' j⟩⟩

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

/-- **The vector field `η_(Y,∞)` is a polynomial map of the coefficients** of given words of the bulk and on the
defect. -/
theorem defectEta_polynomial (f : TraceFamily q (h+r) S) (f' : TraceFamily (defectTypes q q' r) h S) :
    ∃ F : PolynomialMap (MvPolynomial (Option C) ℂ) (f.Index ⊕ f'.Index) (Coeff C R)
        (Classes (theory G.odd A r).odd h),
      ∀ {c} {g : Space q G P (h+r+(t+s))} {δ : DefectSpace q q' G A P}, f.PresentsPair f' c g δ →
        (defectEta hd hc hA hq hq' g δ).val = F.eval c := by
  obtain ⟨F, hF⟩ := f.isPolynomialMap_defectEta (G := G) (A := A) (R := R) f'
    ((f.withCoeff fun _ => (0 : Coeff C R)).vertexBound P)
  exact ⟨F, fun {c g δ} h1 =>
    (defectEta_eq hd hc hA hq hq' g δ h1.1.1 h1.1.2 h1.2.1 h1.2.2 le_rfl).trans (hF c)⟩

/-! ## The vector field in genus zero and its derivative -/

variable (q q') in
/-- **The uniform couplings on the defect without `ħ²`.** -/
abbrev PlanarDefectSpace (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (P : Parameters R) :=
  ↥(planarCouplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun l => l.isLeft = true) (h+t))

/-- The uniform coupling `(ħ²)^k y` on the defect, for a coupling `y` without `ħ²`. -/
abbrev PlanarDefectSpace.atGenus (y : PlanarDefectSpace q q' G A P) (k : ℕ) : DefectSpace q q' G A P :=
  couplings.atGenus k y

/-- The part `δ_k` of the genus `k` of a uniform coupling on the defect, the coefficient of `(ħ²)^k`. -/
abbrev DefectSpace.genus (δ : DefectSpace q q' G A P) (k : ℕ) : PlanarDefectSpace q q' G A P := couplings.genus k δ

/-- The terms of genus less than `k`, the sum of `(ħ²)^j δ_j` over `j < k`. -/
abbrev DefectSpace.truncate (δ : DefectSpace q q' G A P) (k : ℕ) : DefectSpace q q' G A P := couplings.truncate k δ

/-- The coefficient of `ħ²` in `η_(Y,∞)(x + ħ² x', y + ħ² y') - η_(Y,∞)(x, y)`, for couplings without `ħ²`. -/
theorem defectEta_sub {f : TraceFamily q (h+r) S} {f' : TraceFamily (defectTypes q q' r) h S}
    {F : PolynomialMap (MvPolynomial (Option C) ℂ) (f.Index ⊕ f'.Index) (Coeff C R) (Classes (theory G.odd A r).odd h)}
    (hF : ∀ {c} {g : Space q G P (h+r+(t+s))} {δ : DefectSpace q q' G A P}, f.PresentsPair f' c g δ →
      (defectEta hd hc hA hq hq' g δ).val = F.eval c) {x x' : PlanarSpace q G P (h+r+(t+s))}
    {y y' : PlanarDefectSpace q q' G A P} {a b : f.Index ⊕ f'.Index → Coeff C R}
    (hx : f.PresentsPair f' a (x.atGenus 0) (y.atGenus 0)) (hy : f.PresentsPair f' b (x'.atGenus 0) (y'.atGenus 0)) :
    ((defectEta hd hc hA hq hq' (x.atGenus 0 + x'.atGenus 1) (y.atGenus 0 + y'.atGenus 1)).genus 1 -
      (defectEta hd hc hA hq hq' (x.atGenus 0) (y.atGenus 0)).genus 1).val = (Coeff.part 0).lTensor _ (F.deriv a b) :=
  F.genus_one_sub (hF hx) (hF ⟨hx.1.add (hy.1.atGenus 1), hx.2.add (hy.2.atGenus 1)⟩)

/-- **The vector field on the coupling of the defect in genus zero**: the coefficient of `(ħ²)^0` in `η_(Y,∞)(x, y)`,
for couplings `x` of the bulk and `y` on the defect without `ħ²`. -/
def planarDefectEta (x : PlanarSpace q G P (h+r+(t+s))) (y : PlanarDefectSpace q q' G A P) :
    PlanarSpace (defectTypes q q' r) (theory G.odd A r) P (h+t+1) :=
  (defectEta hd hc hA hq hq' (x.atGenus 0) (y.atGenus 0)).genus 0

/-- **The derivative of the vector field in genus zero** at `(x, y)`, a linear map of the pairs `(x', y')` of
directions. It is defined as the coefficient of `ħ²` in `η_(Y,∞)(x + ħ² x', y + ħ² y') - η_(Y,∞)(x, y)`. By
`planarDefectDerivative_hasDerivAt` it is the derivative. -/
def planarDefectDerivative (x : PlanarSpace q G P (h+r+(t+s))) (y : PlanarDefectSpace q q' G A P) :
    PlanarSpace q G P (h+r+(t+s)) × PlanarDefectSpace q q' G A P →ₗ[ℂ]
      PlanarSpace (defectTypes q q' r) (theory G.odd A r) P (h+t+1) where
  toFun v := (defectEta hd hc hA hq hq' (x.atGenus 0 + v.1.atGenus 1) (y.atGenus 0 + v.2.atGenus 1)).genus 1 -
    (defectEta hd hc hA hq hq' (x.atGenus 0) (y.atGenus 0)).genus 1
  map_add' v v' := by
    obtain ⟨f, f', c, h1⟩ := exists_presentsPair ![x.atGenus 0, v.1.atGenus 0, v'.1.atGenus 0]
      ![y.atGenus 0, v.2.atGenus 0, v'.2.atGenus 0]
    obtain ⟨F, hF⟩ := defectEta_polynomial (P := P) hd hc hA hq hq' f f'
    refine Subtype.ext ((defectEta_sub hd hc hA hq hq' hF (h1 0) (b := c 1 + c 2)
      ⟨(h1 1).1.planar_add (h1 2).1, (h1 1).2.planar_add (h1 2).2⟩).trans ?_)
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) (defectEta_sub hd hc hA hq hq' hF (h1 0) (h1 1))
      (defectEta_sub hd hc hA hq hq' hF (h1 0) (h1 2))).symm
  map_smul' z v := by
    obtain ⟨f, f', c, h1⟩ := exists_presentsPair ![x.atGenus 0, v.1.atGenus 0] ![y.atGenus 0, v.2.atGenus 0]
    obtain ⟨F, hF⟩ := defectEta_polynomial (P := P) hd hc hA hq hq' f f'
    refine Subtype.ext ((defectEta_sub hd hc hA hq hq' hF (h1 0) (b := z • c 1)
      ⟨(h1 1).1.planar_smul z, (h1 1).2.planar_smul z⟩).trans ?_)
    rw [map_smul, map_smul]
    exact (congrArg (z • ·) (defectEta_sub hd hc hA hq hq' hF (h1 0) (h1 1))).symm

/-- **M4 (a) with a defect: the derivative.** For all couplings `x` and `x'` of the bulk and `y` and `y'` on the defect
without `ħ²` and every linear functional `w` the function `z ↦ w(planarDefectEta (x + z x') (y + z y'))` of a complex
variable has the derivative `w(planarDefectDerivative x y (x', y'))` at `z = 0`. -/
theorem planarDefectDerivative_hasDerivAt (x x' : PlanarSpace q G P (h+r+(t+s)))
    (y y' : PlanarDefectSpace q q' G A P) (w : Module.Dual ℂ (Classes (theory G.odd A r).odd h ⊗[ℂ] Boundary C R)) :
    HasDerivAt (fun z : ℂ => w (planarDefectEta hd hc hA hq hq' (x + z • x') (y + z • y')).val)
      (w (planarDefectDerivative hd hc hA hq hq' x y (x', y')).val) 0 := by
  obtain ⟨f, f', c, h1⟩ := exists_presentsPair ![x.atGenus 0, x'.atGenus 0] ![y.atGenus 0, y'.atGenus 0]
  obtain ⟨F, hF⟩ := defectEta_polynomial (P := P) hd hc hA hq hq' f f'
  have h2 : (planarDefectDerivative hd hc hA hq hq' x y (x', y')).val = _ :=
    defectEta_sub hd hc hA hq hq' hF (h1 0) (h1 1)
  rw [h2]
  exact F.genus_hasDerivAt (fun z => hF ⟨(h1 0).1.planar_add ((h1 1).1.planar_smul z),
    (h1 0).2.planar_add ((h1 1).2.planar_smul z)⟩) w

/-- **M4 (a) with a defect: the coefficient of `(ħ²)^0`** in `η_(Y,∞)(g, δ)` is `planarDefectEta g_0 δ_0`, a function of
the parts of genus zero. -/
theorem defectEta_genus_zero (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    (defectEta hd hc hA hq hq' g δ).genus 0 = planarDefectEta hd hc hA hq hq' (g.genus 0) (δ.genus 0) := by
  obtain ⟨f, f', c, h1⟩ := exists_presentsPair (fun _ : Unit => g) fun _ => δ
  obtain ⟨F, hF⟩ := defectEta_polynomial (P := P) hd hc hA hq hq' f f'
  exact F.genus_zero (hF (h1 ())) (hF ⟨(h1 ()).1.genus 0, (h1 ()).2.genus 0⟩)

/-- **M4 (a) with a defect: the coefficient of `(ħ²)^k`** in `η_(Y,∞)(g, δ)` for `k > 0`. It is the derivative of
`planarDefectEta` at `(g_0, δ_0)`, applied to `(g_k, δ_k)`, plus a function of the parts of genus less than `k`: the
coefficient of `(ħ²)^k` in `η_(Y,∞)` of the terms of `g` and `δ` of genus less than `k`. -/
theorem defectEta_genus (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) {k : ℕ} (hk : 0 < k) :
    (defectEta hd hc hA hq hq' g δ).genus k =
      planarDefectDerivative hd hc hA hq hq' (g.genus 0) (δ.genus 0) (g.genus k, δ.genus k) +
        (defectEta hd hc hA hq hq' (g.truncate k) (δ.truncate k)).genus k := by
  obtain ⟨f, f', c, h1⟩ := exists_presentsPair (fun _ : Unit => g) fun _ => δ
  obtain ⟨F, hF⟩ := defectEta_polynomial (P := P) hd hc hA hq hq' f f'
  exact F.genus_pos hk (hF (h1 ())) (hF ⟨(h1 ()).1.truncate k, (h1 ()).2.truncate k⟩)
    (defectEta_sub hd hc hA hq hq' hF ⟨(h1 ()).1.genus 0, (h1 ()).2.genus 0⟩ ⟨(h1 ()).1.genus k, (h1 ()).2.genus k⟩)

variable (hG : G.fields.Compatible)

/-- **M4 (a) with a defect: the equations genus by genus.** Both vector fields are zero at `(g, δ)` if and only if they
are zero in genus zero at `(g_0, δ_0)`, and for every `k > 0` the parts `(g_k, δ_k)` are a solution of two linear
equations whose right sides are functions of the parts of genus less than `k`. -/
theorem defectEta_eq_zero_iff_genus (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    eta (Defect.dim_pos hc) hG hq g = 0 ∧ defectEta hd hc hA hq hq' g δ = 0 ↔
      (planarEta (Defect.dim_pos hc) hG hq (g.genus 0) = 0 ∧
        planarDefectEta hd hc hA hq hq' (g.genus 0) (δ.genus 0) = 0) ∧ ∀ k, 0 < k →
          planarDerivative (Defect.dim_pos hc) hG hq (g.genus 0) (g.genus k) =
            -(eta (Defect.dim_pos hc) hG hq (g.truncate k)).genus k ∧
          planarDefectDerivative hd hc hA hq hq' (g.genus 0) (δ.genus 0) (g.genus k, δ.genus k) =
            -(defectEta hd hc hA hq hq' (g.truncate k) (δ.truncate k)).genus k := by
  rw [← defectEta_genus_zero]
  refine (and_congr (eta_eq_zero_iff_genus _ hG hq g)
    (couplings.eq_zero_iff _ fun k => defectEta_genus hd hc hA hq hq' g δ)).trans ?_
  exact ⟨fun h1 => ⟨⟨h1.1.1, h1.2.1⟩, fun k hk => ⟨h1.1.2 k hk, h1.2.2 k hk⟩⟩,
    fun h1 => ⟨⟨h1.1.1, fun k hk => (h1.2 k hk).1⟩, h1.1.2, fun k hk => (h1.2 k hk).2⟩⟩

end HTProof.Uniform
end
