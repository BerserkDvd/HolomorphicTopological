module

public import HTProof.Uniform.GenusOrder
public import HTProof.Uniform.SingletEta
public import HTProof.Uniform.Spectators

/-!
# The vector field with fields without indices, genus by genus

Layer D, statements M4 (a) and (b) of `SPEC.md`, section 8, for the uniform couplings with singlets of M8. A uniform
coupling `g` with singlets is the sum of `(ħ²)^k g_k` over the genus `k`, and all these terms are again uniform
couplings with singlets (`SingletSpace.genusTerm`). For a coupling `x` without `ħ²` let `singletPlanarEta x` be the
coefficient of `(ħ²)^0` in `η_∞(x)`, at `ν_o = 1`.

* `singletEta_genus_zero`: the coefficient of `(ħ²)^0` in `η^o_∞(g)` is `singletPlanarEta g_0`.
* `singletPlanarDerivative_hasDerivAt`: the linear map `singletPlanarDerivative x` is the derivative of
  `singletPlanarEta` at `x`.
* `singletEta_genus`: for `k > 0` the coefficient of `(ħ²)^k` in `η^o_∞(g)` is `singletPlanarDerivative g_0 g_k` plus
  the coefficient of `(ħ²)^k` in `η^o_∞(g_0 + ħ² g_1 + ⋯ + (ħ²)^(k-1) g_(k-1))`.
* `singletEta_eq_zero_iff_genus`: the equation `η^o_∞(g) = 0` genus by genus.
* `singlet_spectators`: for a Laman graph the number of the singlets in pairs and the number of the other words with
  letters in pairs at one vertex add up to at most the genus plus one. So a singlet counts as a word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {H T d : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι H T} {P : Parameters R} {o : A} {free : ι → Prop}

/-! ## The powers of `ħ²` at `ν_o = 1` -/

variable (o) in
/-- The value of a polynomial in the `ν_a` at `ν_o = 1`. -/
def Boundary.atOne : Boundary A R →ₐ[ℂ] Boundary A R := Algebra.TensorProduct.map
  (MvPolynomial.aeval fun a => if a = o then 1 else MvPolynomial.X a) (AlgHom.id ℂ R)

theorem Coeff.atOne_atGenus (k : ℕ) (x : Boundary A R) :
    Coeff.atOne o (Boundary.atGenus k x) = Boundary.atGenus k (Boundary.atOne o x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r =>
    rw [Boundary.atGenus_tmul, Coeff.atOne_tmul, Boundary.atOne, Algebra.TensorProduct.map_tmul,
      Boundary.atGenus_tmul, map_mul, map_pow, MvPolynomial.aeval_X, ite_eq_right (by simp)]
    refine congrArg (fun y => (_ * y) ⊗ₜ[ℂ] r) ?_
    have h : (Coeff.oneAt o).comp (MvPolynomial.rename some) =
        (MvPolynomial.rename some).comp (MvPolynomial.aeval fun a => if a = o then 1 else MvPolynomial.X a) :=
      MvPolynomial.algHom_ext fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        by_cases ha : a = o
        · rw [ite_eq_left (congrArg some ha), ite_eq_left ha, map_one]
        · rw [ite_eq_right fun h => ha (Option.some_injective _ h), ite_eq_right ha, MvPolynomial.rename_X]
    exact DFunLike.congr_fun h f

theorem Coeff.part_atOne (k : ℕ) (c : Coeff A R) :
    Coeff.part k (Coeff.atOne o c) = Boundary.atOne o (Coeff.part k c) := by
  refine LinearMap.congr_fun (f := (Coeff.part k).comp (Coeff.atOne o).toLinearMap)
    (g := (Boundary.atOne o).toLinearMap.comp (Coeff.part k)) (Coeff.ext_genus fun j f r => ?_) c
  change Coeff.part k (Coeff.atOne o (Boundary.atGenus j (f ⊗ₜ[ℂ] r))) =
    Boundary.atOne o (Coeff.part k (Boundary.atGenus j (f ⊗ₜ[ℂ] r)))
  rw [Coeff.atOne_atGenus, Coeff.part_atGenus, Coeff.part_atGenus]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The part of a polynomial with the factor `(ħ²)^k` has the constant term zero, if this holds for the polynomial. -/
theorem Coeff.constant_part (k : ℕ) {c : Coeff A R} (hc : Coeff.constant c = 0) :
    Coeff.constant (Boundary.atGenus k (Coeff.part k c)) = 0 := by
  have h (j : ℕ) (hj : j ≠ 0) (x : Boundary A R) : Coeff.constant (Boundary.atGenus j x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul f r => rw [Boundary.atGenus_tmul, Coeff.constant_tmul, map_mul, map_pow, MvPolynomial.aeval_X, zero_pow hj,
        zero_mul, zero_smul]
  by_cases hk : k = 0
  · subst hk
    refine Eq.trans ?_ hc
    refine LinearMap.congr_fun (f := (Coeff.constant (A := A) (R := R)).toLinearMap.comp ((Boundary.atGenus 0).comp
      (Coeff.part 0))) (g := (Coeff.constant (A := A) (R := R)).toLinearMap) (Coeff.ext_genus fun j f r => ?_) c
    change Coeff.constant (Boundary.atGenus 0 (Coeff.part 0 (Boundary.atGenus j (f ⊗ₜ[ℂ] r)))) =
      Coeff.constant (Boundary.atGenus j (f ⊗ₜ[ℂ] r))
    rw [Coeff.part_atGenus]
    split_ifs with hj
    · rw [hj]
    · rw [map_zero, map_zero, h j hj]
  · exact h k hk _

/-! ## The terms of a uniform coupling with singlets -/

/-- **The terms with a power of `ħ²`** of a uniform coupling with singlets are uniform couplings with singlets. -/
theorem singletCouplings_part (k : ℕ) {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ singletCouplings odd q o H P free d) :
    ((Boundary.atGenus k).comp (Coeff.part k)).lTensor _ y ∈ singletCouplings odd q o H P free d := by
  obtain ⟨f, h1, h2, h3, rfl⟩ := mem_singletCouplings_iff.mp hy
  let v : Coeff A R →ₗ[ℂ] Coeff A R := (Boundary.atGenus k).comp (Coeff.part k)
  have h4 (i) : Coeff.atOne o (v (f.coeff i)) = v (f.coeff i) := by
    change Coeff.atOne o (Boundary.atGenus k (Coeff.part k (f.coeff i))) = _
    rw [Coeff.atOne_atGenus, ← Coeff.part_atOne, h3]
    rfl
  have h5 (i) (h : (f.word i).exponent o = 1) : Coeff.constant (Coeff.atOne o (v (f.coeff i))) = 0 := by
    rw [h4]
    exact Coeff.constant_part k (by rw [← h3]; exact (h2 i).2.2 h)
  exact mem_singletCouplings_iff.mpr ⟨f.map v, h1.onPolynomials (Coeff.atGenus_part_mem k k), fun i =>
    ⟨(h2 i).1, (h2 i).2.1, h5 i⟩, h4, f.sum_map v⟩

/-- The value of a coupling without `ħ²` at `ν_o = 1`. -/
def PlanarSpace.atOne (o : A) : PlanarSpace q G P d →ₗ[ℂ] PlanarSpace q G P d :=
  ((Boundary.atOne (R := R) o).toLinearMap.lTensor _).restrict fun x hx => by
    have h : (Boundary.atGenus 0).comp (Boundary.atOne o).toLinearMap =
        (Coeff.atOne (R := R) o).toLinearMap.comp (Boundary.atGenus 0) :=
      LinearMap.ext fun x => (Coeff.atOne_atGenus 0 x).symm
    rw [planarCouplings, Submodule.mem_comap, ← LinearMap.lTensor_comp_apply, h, LinearMap.lTensor_comp_apply]
    exact specializeBy_mem (Coeff.oneAt o) hx

/-- The parts of a coupling at `ν_o = 1`. -/
theorem Space.genus_atOne (g : Space q G P d) (k : ℕ) : (g.atOne o).genus k = PlanarSpace.atOne o (g.genus k) := by
  refine Subtype.ext ?_
  change (Coeff.part k).lTensor _ (mapAtOne o g.val) =
    (Boundary.atOne o).toLinearMap.lTensor _ ((Coeff.part k).lTensor _ g.val)
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.part_atOne k c)) g.val

namespace SingletSpace

variable (g : SingletSpace q o G P d) (k : ℕ)

/-- **The term of the genus `k`** of a uniform coupling with singlets, that is, `(ħ²)^k` times the coefficient of
`(ħ²)^k`. -/
def genusTerm : SingletSpace q o G P d := ⟨_, singletCouplings_part k g.2⟩

/-- The coefficient of `(ħ²)^k` in a uniform coupling with singlets. -/
abbrev genus : PlanarSpace q G P d := g.toSpace.genus k

theorem genusTerm_toSpace : (g.genusTerm k).toSpace = (g.genus k).atGenus k :=
  Subtype.ext (LinearMap.lTensor_comp_apply _ _ _ _)

/-- The terms of genus less than `k`, the sum of `(ħ²)^j g_j` over `j < k`. -/
def truncate : SingletSpace q o G P d := ∑ j ∈ Finset.range k, g.genusTerm j

theorem truncate_toSpace : (g.truncate k).toSpace = g.toSpace.truncate k := by
  refine Subtype.ext ?_
  change (∑ j ∈ Finset.range k, g.genusTerm j : SingletSpace q o G P d).val =
    (∑ j ∈ Finset.range k, _ : Space q G P d).val
  rw [Submodule.coe_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Subtype.val (g.genusTerm_toSpace j)

end SingletSpace

/-! ## The vector field genus by genus -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hs : SingletType q o)

variable (o) in
/-- **The vector field in genus zero with singlets**: the coefficient of `(ħ²)^0` in `η_∞(x)` at `ν_o = 1`, for a
coupling `x` without `ħ²`. -/
def singletPlanarEta (x : PlanarSpace q G P (H + T)) : PlanarSpace q G P (H + T + 1) :=
  PlanarSpace.atOne o (planarEta hd hG hq x)

variable (o) in
/-- **The derivative of the vector field in genus zero with singlets** at `x`, a linear map of the direction. By
`singletPlanarDerivative_hasDerivAt` it is the derivative. -/
def singletPlanarDerivative (x : PlanarSpace q G P (H + T)) :
    PlanarSpace q G P (H + T) →ₗ[ℂ] PlanarSpace q G P (H + T + 1) :=
  (PlanarSpace.atOne o).comp (planarDerivative hd hG hq x)

variable (o) in
/-- **M4 (a) with singlets: the derivative.** For all couplings `x` and `y` without `ħ²` and every linear functional `w`
the function `z ↦ w(singletPlanarEta (x + z y))` of a complex variable has the derivative
`w(singletPlanarDerivative x y)` at `z = 0`. -/
theorem singletPlanarDerivative_hasDerivAt (x y : PlanarSpace q G P (H + T))
    (w : Module.Dual ℂ (Classes G.odd H ⊗[ℂ] Boundary A R)) :
    HasDerivAt (fun z : ℂ => w (singletPlanarEta o hd hG hq (x + z • y)).val)
      (w (singletPlanarDerivative o hd hG hq x y).val) 0 :=
  planarDerivative_hasDerivAt hd hG hq x y (w.comp ((Boundary.atOne o).toLinearMap.lTensor _))

variable (g : SingletSpace q o G P (H + T))

/-- **M4 (a) with singlets: the coefficient of `(ħ²)^0`** in `η^o_∞(g)` is `singletPlanarEta g_0`, a function of the
part of genus zero. -/
theorem singletEta_genus_zero :
    (singletEta hd hG hq hs g).genus 0 = singletPlanarEta o hd hG hq (g.genus 0) := by
  rw [SingletSpace.genus, singletEta_toSpace, Space.genus_atOne, eta_genus_zero]
  rfl

/-- **M4 (a) with singlets: the coefficient of `(ħ²)^k`** in `η^o_∞(g)` for `k > 0`. It is the derivative of
`singletPlanarEta` at `g_0`, applied to `g_k`, plus a function of `g_0, …, g_(k-1)`: the coefficient of `(ħ²)^k` in
`η^o_∞` of the terms of genus less than `k`. -/
theorem singletEta_genus {k : ℕ} (hk : 0 < k) : (singletEta hd hG hq hs g).genus k =
    singletPlanarDerivative o hd hG hq (g.genus 0) (g.genus k) + (singletEta hd hG hq hs (g.truncate k)).genus k := by
  have h : (singletEta hd hG hq hs (g.truncate k)).genus k =
      PlanarSpace.atOne o ((eta hd hG hq (g.toSpace.truncate k)).genus k) := by
    rw [SingletSpace.genus, singletEta_toSpace, Space.genus_atOne, SingletSpace.truncate_toSpace]
  rw [h, SingletSpace.genus, singletEta_toSpace, Space.genus_atOne, eta_genus hd hG hq g.toSpace hk, map_add]
  rfl

/-- **M4 (a) with singlets: the equation `η^o_∞(g) = 0` genus by genus.** It is the equation
`singletPlanarEta g_0 = 0` for `g_0`, and for every `k > 0` a linear equation for `g_k` whose right side is a function
of `g_0, …, g_(k-1)`. -/
theorem singletEta_eq_zero_iff_genus : singletEta hd hG hq hs g = 0 ↔ singletPlanarEta o hd hG hq (g.genus 0) = 0 ∧
    ∀ k, 0 < k → singletPlanarDerivative o hd hG hq (g.genus 0) (g.genus k) =
      -(singletEta hd hG hq hs (g.truncate k)).genus k := by
  rw [← singletEta_genus_zero hd hG hq hs]
  have h1 : singletEta hd hG hq hs g = 0 ↔ (singletEta hd hG hq hs g).val = 0 := Subtype.ext_iff
  have h2 : (singletEta hd hG hq hs g).toSpace = 0 ↔ (singletEta hd hG hq hs g).val = 0 := Subtype.ext_iff
  exact (h1.trans h2.symm).trans
    (couplings.eq_zero_iff (singletEta hd hG hq hs g).toSpace fun k => singletEta_genus hd hG hq hs g)

/-! ## Spectators -/

section Spectators

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) (o) (c : Fin l → A)

/-- The number of the singlets at the vertex `v` which are in pairs. Here the letter `i` has the type `c i`. -/
def activeSinglets (v : Fin (n + 1)) : ℕ := Nat.card {i : Fin l // c i = o ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}

/-- The number of the words at the vertex `v` which have letters of other types than `o` in pairs. -/
def activeOthers (v : Fin (n + 1)) : ℕ := Nat.card {z : Quot fun i j => j = σ i //
  ∃ i, Quot.mk _ i = z ∧ c i ≠ o ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}

variable {p σ o c}

/-- If every singlet is a word of its own, the words with letters in pairs are the singlets in pairs and the other words
with letters in pairs. -/
theorem activeSinglets_add (h : Alone o c σ) (v : Fin (n + 1)) :
    activeSinglets o p c v + activeOthers o p σ c v = activeWords p σ v := by
  let f : {i : Fin l // c i = o ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e} ⊕ {z : Quot fun i j => j = σ i //
      ∃ i, Quot.mk _ i = z ∧ c i ≠ o ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e} → {z : Quot fun i j => j = σ i //
        ∃ i, Quot.mk _ i = z ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e} :=
    Sum.elim (fun i => ⟨Quot.mk _ i.1, i.1, rfl, i.2.2⟩)
      fun z => ⟨z.1, z.2.imp fun i hi => ⟨hi.1, hi.2.2⟩⟩
  rw [activeSinglets, activeOthers, activeWords, ← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro (⟨i, hi⟩ | ⟨z, hz⟩) (⟨i', hi'⟩ | ⟨z', hz'⟩) hff
    · exact congrArg Sum.inl (Subtype.ext (h.eq_of_mk hi'.1 (congrArg Subtype.val hff).symm))
    · have h2 : Quot.mk _ i = z' := congrArg (fun y => y.1) hff
      obtain ⟨j, hj, hj', -⟩ := hz'
      exact absurd ((congrArg c (h.eq_of_mk hi.1 (h2.trans hj.symm))).trans hi.1) hj'
    · have h2 : z = Quot.mk _ i' := congrArg (fun y => y.1) hff
      obtain ⟨j, hj, hj', -⟩ := hz
      exact absurd ((congrArg c (h.eq_of_mk hi'.1 (h2.symm.trans hj.symm))).trans hi'.1) hj'
    · have h2 : z = z' := congrArg (fun y => y.1) hff
      exact congrArg Sum.inr (Subtype.ext h2)
  · rintro ⟨z, i, hi, hiv⟩
    by_cases hc : c i = o
    · exact ⟨.inl ⟨i, hc, hiv⟩, Subtype.ext hi⟩
    · exact ⟨.inr ⟨z, i, hi, hc, hiv⟩, rfl⟩

/-- **M4 (b) with singlets.** Let the graph of the matching be a Laman graph, and let every singlet at the vertices be
a word of its own. At each vertex the number of the singlets in pairs and the number of the words in the other letters
with letters in pairs add up to at most the genus plus one. -/
theorem singlet_spectators (x : Fin (n + 1) → TraceWord q H) {p : Matching (owner (lists x))}
    (hx : ∀ v, (x v).Alone o) {T : ℕ} (hl : (graph p).Laman H T) (v : Fin (n + 1)) :
    activeSinglets o p (q.src ∘ labels (lists x)) v + activeOthers o p (nextAll x) (q.src ∘ labels (lists x)) v ≤
      Uniform.genus p (nextAll x) + 1 :=
  (activeSinglets_add (alone_nextAll hx) v).trans_le (activeWords_nextAll_le x hl v)

end Spectators

end HTProof.Uniform
end
