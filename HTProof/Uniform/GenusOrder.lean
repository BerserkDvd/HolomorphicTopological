module

public import HTProof.Uniform.Eta
public import HTProof.Uniform.PolynomialMaps

/-!
# The vector field genus by genus

Layer D, statement M4 (a) of `SPEC.md`, section 8. A uniform coupling `g` is the sum of `(ħ²)^k g_k` over the genus
`k`, where `g_k = g.genus k` is a uniform coupling without `ħ²` (`PlanarSpace`). For a coupling `x` without `ħ²` let
`planarEta x` be the coefficient of `(ħ²)^0` in `η_∞(x)`. This is the function `η^(0)` of `SPEC.md`.

* `eta_genus_zero`: the coefficient of `(ħ²)^0` in `η_∞(g)` is `planarEta g_0`.
* `planarDerivative_hasDerivAt`: the linear map `planarDerivative x` is the derivative of `planarEta` at `x`.
* `eta_genus`: for `k > 0` the coefficient of `(ħ²)^k` in `η_∞(g)` is `planarDerivative g_0 g_k` plus the coefficient of
  `(ħ²)^k` in `η_∞(g_0 + ħ² g_1 + ⋯ + (ħ²)^(k-1) g_(k-1))`.
* `eta_eq_zero_iff_genus`: so `η_∞(g) = 0` is an equation for `g_0`, and for every `k > 0` a linear equation for `g_k`
  whose right side is a function of `g_0, …, g_(k-1)`.

For the proof couplings are written as sums of the same products of words with different coefficients
(`TraceFamily.Presents`). Then `η_∞` is a polynomial map of the coefficients (`eta_polynomial`). The parts of a coupling
(`couplings.genus`) and the presentations are defined also for couplings with free letters. They are used for a defect
in `DefectGenusOrder.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {H T d : ℕ} {R S : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι H T} {P : Parameters R} {free : ι → Prop}

/-! ## Linear maps of the polynomials in `ħ²` and the `ν_a` -/

variable (A R) in
/-- **The linear maps which act only on the polynomials** in `ħ²` and the `ν_a`, and not on the parameters. -/
def Coeff.onPolynomials : Submodule ℂ (Coeff A R →ₗ[ℂ] Coeff A R) := LinearMap.range (LinearMap.rTensorHom R)

theorem Coeff.smul_mem_onPolynomials (f : MvPolynomial (Option A) ℂ) :
    (Algebra.lsmul ℂ ℂ (Coeff A R) f : Coeff A R →ₗ[ℂ] Coeff A R) ∈ Coeff.onPolynomials A R :=
  ⟨LinearMap.mulLeft ℂ f, TensorProduct.ext' fun _ _ => rfl⟩

theorem Coeff.part_eq (k : ℕ) :
    Coeff.part (A := A) (R := R) k = ((Finsupp.lapply k).comp (genusPolynomial A).toLinearMap).rTensor R := by
  refine TensorProduct.ext' fun f r => ?_
  change Coeff.genusParts (f ⊗ₜ[ℂ] r) k = _
  rw [Coeff.genusParts, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact TensorProduct.finsuppLeft_apply_tmul_apply _ _ _

theorem Coeff.atGenus_part_mem (j k : ℕ) : (Boundary.atGenus j).comp (Coeff.part k) ∈ Coeff.onPolynomials A R :=
  ⟨_, (LinearMap.rTensor_comp _ _ _).trans (congrArg _ (Coeff.part_eq k).symm)⟩

/-- Such maps respect the parities and the ideal of the parameters. -/
theorem TraceFamily.Good.onPolynomials {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d)
    {v : Coeff A R →ₗ[ℂ] Coeff A R} (hv : v ∈ Coeff.onPolynomials A R) : (f.map v).Good odd P free d := by
  obtain ⟨u, rfl⟩ := hv
  intro i
  obtain ⟨h1, h2, h3⟩ := hf i
  refine ⟨h1, ?_, h3.imp_left ?_⟩
  · change Coeff.parity A P (u.rTensor R (f.coeff i)) = (-1 : ℂ) ^ f.parity i • u.rTensor R (f.coeff i)
    rw [← map_smul, ← h2]
    generalize f.coeff i = c
    induction c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul g r => rw [LinearMap.rTensor_tmul, Coeff.parity_tmul, Coeff.parity_tmul, LinearMap.rTensor_tmul]
  · rintro ⟨x, hx⟩
    change u.rTensor R (f.coeff i) ∈ _
    rw [← hx]
    refine ⟨u.rTensor _ x, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- **Such maps respect the uniform couplings.** -/
theorem couplings_onPolynomials {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P free d)
    {v : Coeff A R →ₗ[ℂ] Coeff A R} (hv : v ∈ Coeff.onPolynomials A R) :
    v.lTensor _ y ∈ couplings odd q H P free d := by
  obtain ⟨f, hf, rfl⟩ := mem_couplings_iff.mp hy
  exact mem_couplings_iff.mpr ⟨_, hf.onPolynomials hv, f.sum_map _⟩

/-! ## The parts of a uniform coupling -/

/-- **The uniform couplings without `ħ²`.** They have coefficients in the polynomials in the `ν_a`, and they are uniform
couplings if these are taken as polynomials in `ħ²` and the `ν_a`. -/
def planarCouplings (odd : ι → Bool) (q : Types ι A) (H : ℕ) (P : Parameters R) (free : ι → Prop) (d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Boundary A R) :=
  (couplings odd q H P free d).comap ((Boundary.atGenus 0).lTensor (Classes odd H))

namespace couplings

/-- **The multiplication with `(ħ²)^k`** of a coupling without `ħ²`. -/
def atGenus (k : ℕ) : ↥(planarCouplings odd q H P free d) →ₗ[ℂ] ↥(couplings odd q H P free d) :=
  ((Boundary.atGenus k).lTensor _).restrict fun x hx => by
    have h : Boundary.atGenus (A := A) (R := R) k =
        (Algebra.lsmul ℂ ℂ (Coeff A R) (genusVariable A ^ k) : Coeff A R →ₗ[ℂ] Coeff A R).comp (Boundary.atGenus 0) :=
      LinearMap.ext fun c => (Coeff.smul_atGenus k 0 c).symm
    rw [h, LinearMap.lTensor_comp_apply]
    exact couplings_onPolynomials hx (Coeff.smul_mem_onPolynomials _)

/-- **The part of the genus `k`** of a uniform coupling, the coefficient of `(ħ²)^k`. -/
def genus (k : ℕ) : ↥(couplings odd q H P free d) →ₗ[ℂ] ↥(planarCouplings odd q H P free d) :=
  ((Coeff.part k).lTensor _).restrict fun y hy => by
    rw [planarCouplings, Submodule.mem_comap, ← LinearMap.lTensor_comp_apply]
    exact couplings_onPolynomials hy (Coeff.atGenus_part_mem 0 k)

variable (k : ℕ) (g : ↥(couplings odd q H P free d))

/-- **The terms of genus less than `k`**: the sum over `j < k` of `(ħ²)^j` times the part of the genus `j`. -/
def truncate : ↥(couplings odd q H P free d) := ∑ j ∈ Finset.range k, atGenus j (genus j g)

theorem genus_val : (genus k g).val = genusExpansion g.val k := (genusExpansion_eq _ _).symm

theorem truncate_val : (truncate k g).val = (Coeff.below k).lTensor _ g.val := by
  rw [truncate, Submodule.coe_sum]
  refine (Finset.sum_congr rfl fun j _ => (LinearMap.lTensor_comp_apply _ _ _ _).symm).trans ?_
  exact (LinearMap.sum_apply _ _ _).symm.trans
    (LinearMap.congr_fun (map_sum (LinearMap.lTensorHom (Classes odd H)) _ _).symm g.val)

variable {g} in
/-- A uniform coupling is determined by its parts. -/
theorem ext_genus {g' : ↥(couplings odd q H P free d)} (h : ∀ k, genus k g = genus k g') : g = g' :=
  Subtype.ext (genusExpansion.injective (Finsupp.ext fun k => by rw [← genus_val, ← genus_val, h]))

/-- Let `x k + y k` be the part of the genus `k` of a coupling for all `k > 0`. The coupling is zero if and only if its
part of genus zero is zero and `x k = -y k` for all `k > 0`. -/
theorem eq_zero_iff {x y : ℕ → ↥(planarCouplings odd q H P free d)} (h : ∀ k, 0 < k → genus k g = x k + y k) :
    g = 0 ↔ genus 0 g = 0 ∧ ∀ k, 0 < k → x k = -y k := by
  have h1 (k : ℕ) : x k = -y k ↔ x k + y k = 0 := eq_neg_iff_add_eq_zero (G := ↥(planarCouplings odd q H P free d))
  simp only [h1]
  constructor
  · rintro rfl
    exact ⟨map_zero _, fun k hk => (h k hk).symm.trans (map_zero _)⟩
  · rintro ⟨h2, h3⟩
    refine ext_genus fun k => Eq.trans ?_ (map_zero _).symm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    exacts [h2, (h k hk).trans (h3 k hk)]

/-- The parts of `(ħ²)^k x`. -/
theorem genus_atGenus (j : ℕ) (x : ↥(planarCouplings odd q H P free d)) :
    genus j (atGenus k x) = if k = j then x else 0 := by
  have h : (Coeff.part (A := A) (R := R) j).comp (Boundary.atGenus k) = if k = j then LinearMap.id else 0 :=
    LinearMap.ext fun c => (Coeff.part_atGenus j k c).trans (by split_ifs <;> rfl)
  refine Subtype.ext ((LinearMap.lTensor_comp_apply _ _ _ _).symm.trans ?_)
  rw [h]
  split_ifs
  · rw [LinearMap.lTensor_id]
    rfl
  · rw [LinearMap.lTensor_zero]
    rfl

/-- The parts of the terms of genus less than `k`. -/
theorem genus_truncate (j : ℕ) : genus j (truncate k g) = if j < k then genus j g else 0 := by
  rw [truncate, map_sum]
  simp only [genus_atGenus, Finset.sum_ite_eq', Finset.mem_range]

variable {k g} in
/-- The terms of genus less than `k` are a function of the parts of genus less than `k`. -/
theorem truncate_congr {g' : ↥(couplings odd q H P free d)} (h : ∀ j < k, genus j g = genus j g') :
    truncate k g = truncate k g' :=
  Finset.sum_congr rfl fun j hj => congrArg (atGenus j) (h j (Finset.mem_range.mp hj))

/-- **A uniform coupling is the sum of its parts**: it is the sum of the terms of genus less than `k`, for all large
`k`. -/
theorem exists_truncate : ∃ n, ∀ k, n ≤ k → truncate k g = g := by
  refine ⟨(genusExpansion g.val).support.sup id + 1, fun k hk => ext_genus fun j => ?_⟩
  rw [genus_truncate]
  split_ifs with h
  · rfl
  · refine Subtype.ext (Eq.trans ?_ (genus_val j g).symm)
    refine (Finsupp.notMem_support_iff.mp fun hj => h ?_).symm
    exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)).trans_le hk

end couplings

/-! ## The same words with different coefficients -/

/-- The words of a family with other coefficients. -/
def TraceFamily.withCoeff {S' : Type} (f : TraceFamily q H S) (c : f.Index → S') : TraceFamily q H S' :=
  ⟨f.Index, f.finite, f.word, f.parity, c⟩

/-- **The words of the family `f` with the coefficients `c` present the coupling `g`**: it is their sum, and they have
the parities and coefficients of `TraceFamily.Good`. -/
def TraceFamily.Presents (f : TraceFamily q H S) (c : f.Index → Coeff A R) (g : ↥(couplings odd q H P free d)) : Prop :=
  (f.withCoeff c).Good odd P free d ∧ (f.withCoeff c).sum odd = g.val

/-- **Finitely many couplings are presented by the same words.** -/
theorem exists_presents {J : Type} [Fintype J] (g : J → ↥(couplings odd q H P free d)) :
    ∃ f : TraceFamily q H (J → Coeff A R), ∀ j, f.Presents (fun i => f.coeff i j) (g j) := by
  choose f hf hs using fun j => mem_couplings_iff.mp (g j).2
  refine ⟨⟨Σ j, (f j).Index, inferInstance, fun x => (f x.1).word x.2, fun x => (f x.1).parity x.2,
    fun x => Pi.single x.1 ((f x.1).coeff x.2)⟩, fun j => ⟨fun x => ?_, ?_⟩⟩
  · obtain ⟨j', i⟩ := x
    obtain ⟨h1, h2, h3⟩ := hf j' i
    refine ⟨h1, ?_⟩
    by_cases h : j = j'
    · subst h
      simp only [TraceFamily.withCoeff, Pi.single_eq_same]
      exact ⟨h2, h3⟩
    · simp only [TraceFamily.withCoeff, Pi.single_eq_of_ne h, map_zero, smul_zero, zero_mem, true_or, and_self]
  · refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ h => ?_).trans ?_)
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [TraceFamily.withCoeff, Pi.single_eq_of_ne h.symm, tmul_zero]
    · rw [← hs j, TraceFamily.sum]
      simp only [TraceFamily.withCoeff, Pi.single_eq_same]

namespace TraceFamily.Presents

variable {f : TraceFamily q H S} {a b : f.Index → Coeff A R} {g g' : ↥(couplings odd q H P free d)}

theorem add (h : f.Presents a g) (h' : f.Presents b g') : f.Presents (a + b) (g + g') := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.1 i
    obtain ⟨-, h4, h5⟩ := h'.1 i
    refine ⟨h1, ?_, h3.elim (fun h3 => h5.imp_left (add_mem h3)) .inr⟩
    change Coeff.parity A P (a i + b i) = (-1 : ℂ) ^ f.parity i • (a i + b i)
    rw [map_add, smul_add]
    exact congrArg₂ _ h2 h4
  · refine Eq.trans ?_ (congrArg₂ (· + ·) h.2 h'.2)
    exact (Finset.sum_congr rfl fun i _ => tmul_add _ _ _).trans Finset.sum_add_distrib

theorem onPolynomials (h : f.Presents a g) {v : Coeff A R →ₗ[ℂ] Coeff A R} (hv : v ∈ Coeff.onPolynomials A R)
    (hg : v.lTensor _ g.val = g'.val) : f.Presents (v ∘ a) g' :=
  ⟨h.1.onPolynomials hv, by rw [← hg, ← h.2, ← TraceFamily.sum_map]; rfl⟩

theorem smul (h : f.Presents a g) (z : ℂ) : f.Presents (z • a) (z • g) :=
  h.onPolynomials (v := z • LinearMap.id) (Submodule.smul_mem _ z ⟨LinearMap.id, LinearMap.rTensor_id _ _⟩) (by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
    rfl)

variable {x y : ↥(planarCouplings odd q H P free d)}

theorem planar_add (h : f.Presents a (couplings.atGenus 0 x)) (h' : f.Presents b (couplings.atGenus 0 y)) :
    f.Presents (a + b) (couplings.atGenus 0 (x + y)) := by
  rw [map_add]
  exact h.add h'

theorem planar_smul (h : f.Presents a (couplings.atGenus 0 x)) (z : ℂ) :
    f.Presents (z • a) (couplings.atGenus 0 (z • x)) := by
  rw [map_smul]
  exact h.smul z

theorem atGenus (h : f.Presents a (couplings.atGenus 0 x)) (k : ℕ) :
    f.Presents (genusVariable A ^ k • a) (couplings.atGenus k x) := by
  refine h.onPolynomials (Coeff.smul_mem_onPolynomials _) ((LinearMap.lTensor_comp_apply _ _ _ _).symm.trans ?_)
  exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.smul_atGenus k 0 c)) x.val

theorem genus (h : f.Presents a g) (k : ℕ) : f.Presents (fun i => Boundary.atGenus 0 (Coeff.part k (a i)))
    (couplings.atGenus 0 (couplings.genus k g)) :=
  h.onPolynomials (Coeff.atGenus_part_mem 0 k) (LinearMap.lTensor_comp_apply _ _ _ _)

theorem truncate (h : f.Presents a g) (k : ℕ) :
    f.Presents (fun i => Coeff.below k (a i)) (couplings.truncate k g) :=
  h.onPolynomials (Submodule.sum_mem _ fun j _ => Coeff.atGenus_part_mem j j) (couplings.truncate_val k g).symm

end TraceFamily.Presents

/-! ## Couplings which are values of polynomial maps -/

namespace PolynomialMap

variable {I : Type} (F : PolynomialMap (MvPolynomial (Option A) ℂ) I (Coeff A R) (Classes odd H))
  {e e' : ↥(couplings odd q H P free d)} {a b : I → Coeff A R}

/-- **The part of genus zero** of the value at `a` depends only on the coefficients of `(ħ²)^0` in `a`. -/
theorem genus_zero (h : e.val = F.eval a) (h' : e'.val = F.eval fun i => Boundary.atGenus 0 (Coeff.part 0 (a i))) :
    couplings.genus 0 e = couplings.genus 0 e' := by
  refine Subtype.ext ?_
  change (Coeff.part 0).lTensor _ e.val = (Coeff.part 0).lTensor _ e'.val
  rw [h, h']
  exact F.eval_congr fun i => by rw [Coeff.part_atGenus, ite_eq_left rfl]

/-- The coefficient of `ħ²` in `F(a + ħ² b) - F(a)` is that of `(ħ²)^0` in the derivative at `a` in the direction
`b`. -/
theorem genus_one_sub (h : e.val = F.eval a) (h' : e'.val = F.eval (a + genusVariable A ^ 1 • b)) :
    (couplings.genus 1 e' - couplings.genus 1 e).val = (Coeff.part 0).lTensor _ (F.deriv a b) := by
  change (Coeff.part 1).lTensor _ e'.val - (Coeff.part 1).lTensor _ e.val = _
  rw [h, h', F.eval_add one_pos, add_sub_cancel_left]

/-- **The part of the genus `k > 0`** of the value at `a` is the derivative at the coefficients of `(ħ²)^0` in the
direction of those of `(ħ²)^k`, plus a function of the coefficients of `(ħ²)^j` for `j < k`. -/
theorem genus_pos {k : ℕ} (hk : 0 < k) (h : e.val = F.eval a) (h' : e'.val = F.eval fun i => Coeff.below k (a i))
    {x : ↥(planarCouplings odd q H P free d)} (hx : x.val = (Coeff.part 0).lTensor _ (F.deriv
      (fun i => Boundary.atGenus 0 (Coeff.part 0 (a i))) fun i => Boundary.atGenus 0 (Coeff.part k (a i)))) :
    couplings.genus k e = x + couplings.genus k e' := by
  refine Subtype.ext ?_
  change (Coeff.part k).lTensor _ e.val = x.val + (Coeff.part k).lTensor _ e'.val
  rw [h, h', hx, F.eval_genus hk]

/-- The derivative of the part of genus zero of the values at `a + z b` for complex `z`. -/
theorem genus_hasDerivAt {e : ℂ → ↥(couplings odd q H P free d)} (h : ∀ z, (e z).val = F.eval (a + z • b))
    (w : Module.Dual ℂ (Classes odd H ⊗[ℂ] Boundary A R)) : HasDerivAt (fun z => w (couplings.genus 0 (e z)).val)
      (w ((Coeff.part 0).lTensor _ (F.deriv a b))) 0 :=
  (F.hasDerivAt (w.comp ((Coeff.part 0).lTensor _)) a b).congr_of_eventuallyEq
    (.of_forall fun z => congrArg (fun y => w ((Coeff.part 0).lTensor _ y)) (h z))

end PolynomialMap

/-! ## The vector field as a polynomial map of the coefficients -/

/-- The weight of the surface of a matching times the product of the coefficients of a tuple of words is multilinear
over the polynomials in `ħ²` and the `ν_a`. -/
theorem isPolynomialMap_surface {I V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (x : Fin (n + 1) → TraceWord q H)
    (s t : Fin (n + 1) → ℕ) (p : Matching (owner (lists x))) (u : Fin (n + 1) → I) (y : V) :
    IsPolynomialMap (MvPolynomial (Option A) ℂ) fun c : I → Coeff A R =>
      y ⊗ₜ[ℂ] (tupleSurface x p R * collect s t (c ∘ u) Finset.univ) := by
  let z : MvPolynomial (Option A) ℂ := genusVariable A ^ Uniform.genus p (nextAll x) *
    ∏ l : ClosedLine p (nextAll x), MvPolynomial.X (some (lineType p (nextAll x) q (labels (lists x)) l))
  let ε : ℂ := koszulPairs (fun i j => interchange (t i) (s j)) (List.ofFn id)
  obtain ⟨F, hF⟩ := IsPolynomialMap.term y ((algebraMap ℂ (MvPolynomial (Option A) ℂ) ε * z) •
    MultilinearMap.mkPiAlgebraFin (MvPolynomial (Option A) ℂ) (n + 1) (Coeff A R)) u
  refine ⟨F, fun c => Eq.trans (congrArg (y ⊗ₜ[ℂ] ·) ?_) (hF c)⟩
  rw [smul_apply, MultilinearMap.mkPiAlgebraFin_apply, mul_smul, algebraMap_smul, collect, mul_smul_comm, indices_univ,
    List.map_ofFn]
  exact congrArg (ε • ·) (Algebra.smul_def (A := Coeff A R) z _).symm

/-- The vector field for the words of a family is a polynomial map of their coefficients. -/
theorem TraceFamily.isPolynomialMap_eta (f : TraceFamily q H S) (ε : ℂ) (N : ℕ) :
    IsPolynomialMap (MvPolynomial (Option A) ℂ) fun c : f.Index → Coeff A R => (f.withCoeff c).eta G ε N := by
  have h (c : f.Index → Coeff A R) : (f.withCoeff c).eta G ε N = ∑ k : Fin (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ •
      ∑ u : Fin (k + 2) → f.Index, ∑ p, bracketTerm G ε (f.word ∘ u) (f.parity ∘ u) (c ∘ u) p := Finset.sum_range _
  simp only [h]
  exact .sum fun k => (IsPolynomialMap.sum fun u => .sum fun p => isPolynomialMap_surface _ _ _ p u _).smul _

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **The vector field `η_∞` is a polynomial map of the coefficients** of given words. -/
theorem eta_polynomial (f : TraceFamily q H S) :
    ∃ F : PolynomialMap (MvPolynomial (Option A) ℂ) f.Index (Coeff A R) (Classes G.odd H),
      ∀ {a : f.Index → Coeff A R} {g : Space q G P (H + T)}, f.Presents a g → (eta hd hG hq g).val = F.eval a := by
  obtain ⟨F, hF⟩ := f.isPolynomialMap_eta (G := G) (R := R) (loopSign (H + T)) P.bound
  exact ⟨F, fun {a g} h => (eta_eq hd hG hq g h.1 h.2 P.nil).trans (hF a)⟩

/-! ## The vector field in genus zero and its derivative -/

variable (q G P) in
/-- **The uniform couplings of the bulk without `ħ²`**, of the parity `d`. -/
abbrev PlanarSpace (d : ℕ) := ↥(planarCouplings G.odd q H P (fun _ => False) d)

/-- The uniform coupling `(ħ²)^k x`, for a coupling `x` without `ħ²`. -/
abbrev PlanarSpace.atGenus (x : PlanarSpace q G P d) (k : ℕ) : Space q G P d := couplings.atGenus k x

/-- The part `g_k` of the genus `k` of a uniform coupling, the coefficient of `(ħ²)^k`. -/
abbrev Space.genus (g : Space q G P d) (k : ℕ) : PlanarSpace q G P d := couplings.genus k g

/-- The terms of genus less than `k`, the sum of `(ħ²)^j g_j` over `j < k`. -/
abbrev Space.truncate (g : Space q G P d) (k : ℕ) : Space q G P d := couplings.truncate k g

/-- The coefficient of `ħ²` in `η_∞(x + ħ² y) - η_∞(x)`, for couplings `x` and `y` without `ħ²`. -/
theorem eta_sub {f : TraceFamily q H S} {F : PolynomialMap (MvPolynomial (Option A) ℂ) f.Index (Coeff A R)
    (Classes G.odd H)} (hF : ∀ {a} {g : Space q G P (H + T)}, f.Presents a g → (eta hd hG hq g).val = F.eval a)
    {x y : PlanarSpace q G P (H + T)} {a b : f.Index → Coeff A R} (hx : f.Presents a (x.atGenus 0))
    (hy : f.Presents b (y.atGenus 0)) :
    ((eta hd hG hq (x.atGenus 0 + y.atGenus 1)).genus 1 - (eta hd hG hq (x.atGenus 0)).genus 1).val =
      (Coeff.part 0).lTensor _ (F.deriv a b) :=
  F.genus_one_sub (hF hx) (hF (hx.add (hy.atGenus 1)))

/-- **The vector field in genus zero**, the function `η^(0)` of `SPEC.md`: the coefficient of `(ħ²)^0` in `η_∞(x)`, for
a coupling `x` without `ħ²`. -/
def planarEta (x : PlanarSpace q G P (H + T)) : PlanarSpace q G P (H + T + 1) := (eta hd hG hq (x.atGenus 0)).genus 0

/-- **The derivative of the vector field in genus zero** at `x`, a linear map of the direction `y`. It is defined as the
coefficient of `ħ²` in `η_∞(x + ħ² y) - η_∞(x)`. By `planarDerivative_hasDerivAt` it is the derivative. -/
def planarDerivative (x : PlanarSpace q G P (H + T)) :
    PlanarSpace q G P (H + T) →ₗ[ℂ] PlanarSpace q G P (H + T + 1) where
  toFun y := (eta hd hG hq (x.atGenus 0 + y.atGenus 1)).genus 1 - (eta hd hG hq (x.atGenus 0)).genus 1
  map_add' y y' := by
    obtain ⟨f, hf⟩ := exists_presents ![x.atGenus 0, y.atGenus 0, y'.atGenus 0]
    obtain ⟨F, hF⟩ := eta_polynomial (P := P) hd hG hq f
    refine Subtype.ext ((eta_sub hd hG hq hF (hf 0) ((hf 1).planar_add (hf 2))).trans ?_)
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) (eta_sub hd hG hq hF (hf 0) (hf 1)) (eta_sub hd hG hq hF (hf 0) (hf 2))).symm
  map_smul' z y := by
    obtain ⟨f, hf⟩ := exists_presents ![x.atGenus 0, y.atGenus 0]
    obtain ⟨F, hF⟩ := eta_polynomial (P := P) hd hG hq f
    refine Subtype.ext ((eta_sub hd hG hq hF (hf 0) ((hf 1).planar_smul z)).trans ?_)
    rw [map_smul, map_smul]
    exact (congrArg (z • ·) (eta_sub hd hG hq hF (hf 0) (hf 1))).symm

/-- **M4 (a): the derivative.** For all couplings `x` and `y` without `ħ²` and every linear functional `w` the function
`z ↦ w(planarEta (x + z y))` of a complex variable has the derivative `w(planarDerivative x y)` at `z = 0`. -/
theorem planarDerivative_hasDerivAt (x y : PlanarSpace q G P (H + T))
    (w : Module.Dual ℂ (Classes G.odd H ⊗[ℂ] Boundary A R)) :
    HasDerivAt (fun z : ℂ => w (planarEta hd hG hq (x + z • y)).val) (w (planarDerivative hd hG hq x y).val) 0 := by
  obtain ⟨f, hf⟩ := exists_presents ![x.atGenus 0, y.atGenus 0]
  obtain ⟨F, hF⟩ := eta_polynomial (P := P) hd hG hq f
  have h : (planarDerivative hd hG hq x y).val = _ := eta_sub hd hG hq hF (hf 0) (hf 1)
  rw [h]
  exact F.genus_hasDerivAt (fun z => hF ((hf 0).planar_add ((hf 1).planar_smul z))) w

/-- **M4 (a): the coefficient of `(ħ²)^0`** in `η_∞(g)` is `planarEta g_0`, a function of the part of genus zero. -/
theorem eta_genus_zero (g : Space q G P (H + T)) : (eta hd hG hq g).genus 0 = planarEta hd hG hq (g.genus 0) := by
  obtain ⟨f, hf⟩ := exists_presents fun _ : Unit => g
  obtain ⟨F, hF⟩ := eta_polynomial (P := P) hd hG hq f
  exact F.genus_zero (hF (hf ())) (hF ((hf ()).genus 0))

/-- **M4 (a): the coefficient of `(ħ²)^k`** in `η_∞(g)` for `k > 0`. It is the derivative of `planarEta` at `g_0`,
applied to `g_k`, plus a function of `g_0, …, g_(k-1)`: the coefficient of `(ħ²)^k` in `η_∞` of the terms of genus less
than `k`. -/
theorem eta_genus (g : Space q G P (H + T)) {k : ℕ} (hk : 0 < k) : (eta hd hG hq g).genus k =
    planarDerivative hd hG hq (g.genus 0) (g.genus k) + (eta hd hG hq (g.truncate k)).genus k := by
  obtain ⟨f, hf⟩ := exists_presents fun _ : Unit => g
  obtain ⟨F, hF⟩ := eta_polynomial (P := P) hd hG hq f
  exact F.genus_pos hk (hF (hf ())) (hF ((hf ()).truncate k))
    (eta_sub hd hG hq hF ((hf ()).genus 0) ((hf ()).genus k))

/-- **M4 (a): the equation `η_∞(g) = 0` genus by genus.** It is the equation `planarEta g_0 = 0` for `g_0`, and for
every `k > 0` a linear equation for `g_k` whose right side is a function of `g_0, …, g_(k-1)`. -/
theorem eta_eq_zero_iff_genus (g : Space q G P (H + T)) : eta hd hG hq g = 0 ↔ planarEta hd hG hq (g.genus 0) = 0 ∧
    ∀ k, 0 < k → planarDerivative hd hG hq (g.genus 0) (g.genus k) = -(eta hd hG hq (g.truncate k)).genus k := by
  rw [← eta_genus_zero]
  exact couplings.eq_zero_iff _ fun k => eta_genus hd hG hq g

end HTProof.Uniform
end
