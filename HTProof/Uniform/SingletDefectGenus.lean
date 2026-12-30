module

public import HTProof.Uniform.DefectGenusOrder
public import HTProof.Uniform.DefectSpectators
public import HTProof.Uniform.SingletDefectEta
public import HTProof.Uniform.SingletGenus

/-!
# The vector field on the coupling of a defect with fields without indices, genus by genus

Layer D, for statements M4 (a) and (b), M6 and M8 of `SPEC.md`, section 8. Let `g` be a uniform coupling of the bulk
and `δ` one on the defect, both with singlets, with the parts `g_k` and `δ_k` of the genus `k`. The terms `(ħ²)^k δ_k`
are again uniform couplings with singlets on the defect (`SingletDefectSpace.genusTerm`). For couplings `x` of the
bulk and `y` on the defect without `ħ²` let `singletPlanarDefectEta x y` be the coefficient of `(ħ²)^0` in
`η_(Y,∞)(x, y)`, at `ν_o = 1`.

* `singletDefectEta_genus_zero`: the coefficient of `(ħ²)^0` in `η^o_(Y,∞)(g, δ)` is `singletPlanarDefectEta g_0 δ_0`.
* `singletPlanarDefectDerivative_hasDerivAt`: the linear map `singletPlanarDefectDerivative x y` of the pairs of
  directions is the derivative of `singletPlanarDefectEta` at `(x, y)`.
* `singletDefectEta_genus`: for `k > 0` the coefficient of `(ħ²)^k` in `η^o_(Y,∞)(g, δ)` is this derivative at
  `(g_0, δ_0)` in the direction `(g_k, δ_k)`, plus the coefficient of `(ħ²)^k` in `η^o_(Y,∞)` of the terms of genus
  less than `k`.
* `singletDefectEta_eq_zero_iff_genus`: the equations for both vector fields genus by genus.
* `singlet_spectators_defect`, `singlet_spectators_single`, `singlet_spectators_defectTerm`: the bound for the number
  of words with letters in pairs, where a singlet counts as a word. It holds at the vertices on the defect of a tight
  graph, at all vertices if only one is on the defect, and at all vertices of the graphs with vertices of both kinds
  which contribute to the vector field if there are at least two topological directions normal to the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels)
open scoped Classical

variable {ι ι' C : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types ι' C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t} {P : Parameters R} {o : C}

/-! ## The terms of a uniform coupling on the defect -/

namespace SingletDefectSpace

variable (δ : SingletDefectSpace q q' o G A P) (k : ℕ)

/-- **The term of the genus `k`** of a uniform coupling with singlets on the defect, that is, `(ħ²)^k` times the
coefficient of `(ħ²)^k`. -/
def genusTerm : SingletDefectSpace q q' o G A P := ⟨_, singletCouplings_part k δ.2⟩

/-- The coefficient of `(ħ²)^k` in a uniform coupling with singlets on the defect. -/
abbrev genus : PlanarDefectSpace q q' G A P := δ.toSpace.genus k

theorem genusTerm_toSpace : (δ.genusTerm k).toSpace = (δ.genus k).atGenus k :=
  Subtype.ext (LinearMap.lTensor_comp_apply _ _ _ _)

/-- The terms of genus less than `k`, the sum of `(ħ²)^j δ_j` over `j < k`. -/
def truncate : SingletDefectSpace q q' o G A P := ∑ j ∈ Finset.range k, δ.genusTerm j

theorem truncate_toSpace : (δ.truncate k).toSpace = δ.toSpace.truncate k := by
  refine Subtype.ext ?_
  change (∑ j ∈ Finset.range k, δ.genusTerm j : SingletDefectSpace q q' o G A P).val =
    (∑ j ∈ Finset.range k, _ : DefectSpace q q' G A P).val
  rw [Submodule.coe_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Subtype.val (δ.genusTerm_toSpace j)

end SingletDefectSpace

/-! ## The vector field genus by genus -/

section Genus

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)
  (hs : SingletType q o) (hs' : SingletType q' o)

variable (o) in
/-- **The vector field on the coupling of the defect in genus zero with singlets**: the coefficient of `(ħ²)^0` in
`η_(Y,∞)(x, y)` at `ν_o = 1`, for couplings `x` of the bulk and `y` on the defect without `ħ²`. -/
def singletPlanarDefectEta (x : PlanarSpace q G P (h+r+(t+s))) (y : PlanarDefectSpace q q' G A P) :
    PlanarSpace (defectTypes q q' r) (theory G.odd A r) P (h+t+1) :=
  PlanarSpace.atOne o (planarDefectEta hd hc hA hq hq' x y)

variable (o) in
/-- **The derivative of the vector field in genus zero with singlets** at `(x, y)`, a linear map of the pairs of
directions. By `singletPlanarDefectDerivative_hasDerivAt` it is the derivative. -/
def singletPlanarDefectDerivative (x : PlanarSpace q G P (h+r+(t+s))) (y : PlanarDefectSpace q q' G A P) :
    PlanarSpace q G P (h+r+(t+s)) × PlanarDefectSpace q q' G A P →ₗ[ℂ]
      PlanarSpace (defectTypes q q' r) (theory G.odd A r) P (h+t+1) :=
  (PlanarSpace.atOne o).comp (planarDefectDerivative hd hc hA hq hq' x y)

variable (o) in
/-- **M4 (a) with a defect and singlets: the derivative.** For all couplings `x` and `x'` of the bulk and `y` and `y'`
on the defect without `ħ²` and every linear functional `w` the function
`z ↦ w(singletPlanarDefectEta (x + z x') (y + z y'))` of a complex variable has the derivative
`w(singletPlanarDefectDerivative x y (x', y'))` at `z = 0`. -/
theorem singletPlanarDefectDerivative_hasDerivAt (x x' : PlanarSpace q G P (h+r+(t+s)))
    (y y' : PlanarDefectSpace q q' G A P) (w : Module.Dual ℂ (Classes (theory G.odd A r).odd h ⊗[ℂ] Boundary C R)) :
    HasDerivAt (fun z : ℂ => w (singletPlanarDefectEta o hd hc hA hq hq' (x + z • x') (y + z • y')).val)
      (w (singletPlanarDefectDerivative o hd hc hA hq hq' x y (x', y')).val) 0 :=
  planarDefectDerivative_hasDerivAt hd hc hA hq hq' x x' y y' (w.comp ((Boundary.atOne o).toLinearMap.lTensor _))

variable (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P)

theorem singletDefectEta_toSpace : (singletDefectEta hd hc hA hq hq' hs hs' g δ).toSpace =
    (defectEta hd hc hA hq hq' g.toSpace δ.toSpace).atOne o := rfl

/-- **M4 (a) with a defect and singlets: the coefficient of `(ħ²)^0`** in `η^o_(Y,∞)(g, δ)` is
`singletPlanarDefectEta g_0 δ_0`, a function of the parts of genus zero. -/
theorem singletDefectEta_genus_zero : (singletDefectEta hd hc hA hq hq' hs hs' g δ).genus 0 =
    singletPlanarDefectEta o hd hc hA hq hq' (g.genus 0) (δ.genus 0) := by
  rw [SingletSpace.genus, singletDefectEta_toSpace, Space.genus_atOne, defectEta_genus_zero]
  rfl

/-- **M4 (a) with a defect and singlets: the coefficient of `(ħ²)^k`** in `η^o_(Y,∞)(g, δ)` for `k > 0`. It is the
derivative of `singletPlanarDefectEta` at `(g_0, δ_0)`, applied to `(g_k, δ_k)`, plus a function of the parts of genus
less than `k`: the coefficient of `(ħ²)^k` in `η^o_(Y,∞)` of the terms of `g` and `δ` of genus less than `k`. -/
theorem singletDefectEta_genus {k : ℕ} (hk : 0 < k) : (singletDefectEta hd hc hA hq hq' hs hs' g δ).genus k =
    singletPlanarDefectDerivative o hd hc hA hq hq' (g.genus 0) (δ.genus 0) (g.genus k, δ.genus k) +
      (singletDefectEta hd hc hA hq hq' hs hs' (g.truncate k) (δ.truncate k)).genus k := by
  have h1 : (singletDefectEta hd hc hA hq hq' hs hs' (g.truncate k) (δ.truncate k)).genus k = PlanarSpace.atOne o
      ((defectEta hd hc hA hq hq' (g.toSpace.truncate k) (δ.toSpace.truncate k)).genus k) := by
    rw [SingletSpace.genus, singletDefectEta_toSpace, Space.genus_atOne, SingletSpace.truncate_toSpace,
      SingletDefectSpace.truncate_toSpace]
  rw [h1, SingletSpace.genus, singletDefectEta_toSpace, Space.genus_atOne,
    defectEta_genus hd hc hA hq hq' g.toSpace δ.toSpace hk, map_add]
  rfl

variable (hG : G.fields.Compatible)

/-- **M4 (a) with a defect and singlets: the equations genus by genus.** Both vector fields are zero at `(g, δ)` if
and only if they are zero in genus zero at `(g_0, δ_0)`, and for every `k > 0` the parts `(g_k, δ_k)` are a solution
of two linear equations whose right sides are functions of the parts of genus less than `k`. -/
theorem singletDefectEta_eq_zero_iff_genus : singletEta (Defect.dim_pos hc) hG hq hs g = 0 ∧
    singletDefectEta hd hc hA hq hq' hs hs' g δ = 0 ↔
      (singletPlanarEta o (Defect.dim_pos hc) hG hq (g.genus 0) = 0 ∧
        singletPlanarDefectEta o hd hc hA hq hq' (g.genus 0) (δ.genus 0) = 0) ∧ ∀ k, 0 < k →
          singletPlanarDerivative o (Defect.dim_pos hc) hG hq (g.genus 0) (g.genus k) =
            -(singletEta (Defect.dim_pos hc) hG hq hs (g.truncate k)).genus k ∧
          singletPlanarDefectDerivative o hd hc hA hq hq' (g.genus 0) (δ.genus 0) (g.genus k, δ.genus k) =
            -(singletDefectEta hd hc hA hq hq' hs hs' (g.truncate k) (δ.truncate k)).genus k := by
  have h1 : singletDefectEta hd hc hA hq hq' hs hs' g δ = 0 ↔
      (singletDefectEta hd hc hA hq hq' hs hs' g δ).val = 0 := Subtype.ext_iff
  have h2 : (singletDefectEta hd hc hA hq hq' hs hs' g δ).toSpace = 0 ↔
      (singletDefectEta hd hc hA hq hq' hs hs' g δ).val = 0 := Subtype.ext_iff
  rw [← singletDefectEta_genus_zero hd hc hA hq hq' hs hs']
  refine (and_congr (singletEta_eq_zero_iff_genus _ hG hq hs g) ((h1.trans h2.symm).trans
    (couplings.eq_zero_iff (singletDefectEta hd hc hA hq hq' hs hs' g δ).toSpace fun k =>
      singletDefectEta_genus hd hc hA hq hq' hs hs' g δ))).trans ?_
  exact ⟨fun h1 => ⟨⟨h1.1.1, h1.2.1⟩, fun k hk => ⟨h1.1.2 k hk, h1.2.2 k hk⟩⟩,
    fun h1 => ⟨⟨h1.1.1, fun k hk => (h1.2 k hk).1⟩, h1.1.2, fun k hk => (h1.2 k hk).2⟩⟩

end Genus

/-! ## Spectators -/

section Spectators

variable {n K : ℕ} {ν : Type} {q₀ : Types ν C} (x : Fin (n + 1) → TraceWord q₀ K) {p : Matching (owner (lists x))}
  (hx : ∀ v, (x v).Alone o) {D : Finset (Fin (n + 1))} {E : Finset (Fin p.val.card)}
include hx

/-- **M4 (b) with a defect and singlets.** Let the graph of the matching be connected and tight, and let every singlet
be a word of its own. At each vertex on the defect the number of the singlets in pairs and the number of the words in
the other letters with letters in pairs add up to at most the genus plus one. -/
theorem singlet_spectators_defect (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) E h t r s) {v : Fin (n + 1)} (hv : v ∈ D) :
    activeSinglets o p (q₀.src ∘ labels (lists x)) v + activeOthers o p (nextAll x) (q₀.src ∘ labels (lists x)) v ≤
      Uniform.genus p (nextAll x) + 1 :=
  (activeSinglets_add (alone_nextAll hx) v).trans_le (activeWords_nextAll_le_defect x hg hl hv)

/-- The bound for every vertex if exactly one vertex is on the defect. -/
theorem singlet_spectators_single (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) E h t r s) (hd : D.card = 1) (v : Fin (n + 1)) :
    activeSinglets o p (q₀.src ∘ labels (lists x)) v + activeOthers o p (nextAll x) (q₀.src ∘ labels (lists x)) v ≤
      Uniform.genus p (nextAll x) + 1 :=
  (activeSinglets_add (alone_nextAll hx) v).trans_le (activeWords_nextAll_le_single x hg hl hd v)

omit hx

/-- **M4 (b) with a defect and singlets for `s ≥ 2`.** Let the defect have at least two topological directions normal
to it. Then the bound holds at all vertices, also at those in the bulk, for every matching with vertices of both kinds
which contributes to the vector field on the coupling of the defect. For the graphs with all vertices on the defect it
is `singlet_spectators` for the theory on the defect. -/
theorem singlet_spectators_defectTerm (hs : 2 ≤ s) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (hx : ∀ v, (x v).Alone o) (u : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) (h0 : defectTerm G A D x u c p ≠ 0)
    (v : Fin (n + 1)) : activeSinglets o p ((q.sum q').src ∘ labels (lists x)) v +
      activeOthers o p (nextAll x) ((q.sum q').src ∘ labels (lists x)) v ≤ Uniform.genus p (nextAll x) + 1 :=
  (activeSinglets_add (alone_nextAll hx) v).trans_le (activeWords_le_of_defectTerm hs D x u c p h0 v)

end Spectators

end HTProof.Uniform
end
