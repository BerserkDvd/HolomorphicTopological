module

public import HTProof.Uniform.MesonBlocks

/-!
# The sums over connected graphs with mesons

Layer F, for statements M3 and M9 of `SPEC.md`, section 8. For a family of products of closed words
`TraceFamily.mesonExpansion` is the formal sum over the connected graphs, as a finitely supported function of the number
`m` of the new words, after they are cut into mesons, and of the number `n` of the mesons among them. Its terms are
those of `TraceFamily.expansion`. The coefficients are written with the variable `ħ`, with the additional factor
`ħ^(b_f - 1)` if `b_f ≥ 1` of the new words contain the type `f` (`foldAt`).

* `mesonExpansion_eq`: for a finite set of indices with one index of the type `f` and for an even `ħ` the sum over the
  graphs for the words in the entries of the matrices is the sum over `m` and `n` of the values of the coefficients
  (`mesonSum`).
* `mesonExpansion_colour`: on the test field for block matrices in which the index of the type `f` is not repeated, with
  the factor `z` for letters with rows of the type `f`, the part with `b` words without the type `f` and `n` mesons gets
  the factor `c^b z^n` for `c` blocks. So the parts can be separated, see `eq_zero_of_colours`.
* `sortedMesons`: what holds for all these sums. The mesons are among the words, there is at least one word, and `ν_f`
  does not occur.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {f : A} {R : Type} [Ring R] [Algebra ℂ R]

/-! ## The numbers of words and mesons, and the coefficients -/

variable (q f) in
/-- **The numbers of the words and of the mesons**, after the words along `π` are cut into mesons. -/
def mesonKey {l : ℕ} (i : Fin l → ι) (π : Perm (Fin l)) : ℕ × ℕ :=
  (cycleCount (cut (rowsOf q f i) π), stops (rowsOf q f i))

theorem mesonKey_snd {l : ℕ} (i : Fin l → ι) (π : Perm (Fin l)) : (mesonKey q f i π).2 = stops (rowsOf q f i) := rfl

theorem mesonKey_eq {l : ℕ} (i : Fin l → ι) (π : Perm (Fin l)) :
    (mesonKey q f i π).1 = withoutStop (rowsOf q f i) π + stops (rowsOf q f i) := by
  have h := withoutStop_add (rowsOf q f i) (cut (rowsOf q f i) π)
  rw [oneStop_cut.withStop_eq, same_cut.withoutStop] at h
  exact h.symm

/-- The number of the words without the type `f`. -/
theorem mesonKey_sub {l : ℕ} (i : Fin l → ι) (π : Perm (Fin l)) :
    (mesonKey q f i π).1 - (mesonKey q f i π).2 = withoutStop (rowsOf q f i) π := by
  rw [mesonKey_eq]
  exact Nat.add_sub_cancel _ _

variable (f) in
/-- The coefficient with the variable `ħ`, times `ħ^j`. -/
def foldAt (j : ℕ) : Coeff A R →ₗ[ℂ] Coeff A R := LinearMap.mulLeft ℂ (Coeff.loop j) ∘ₗ (Coeff.fold f).toLinearMap

theorem foldAt_apply (j : ℕ) (c : Coeff A R) : foldAt f j c = Coeff.loop j * Coeff.fold f c := rfl

theorem atOne_foldAt (j : ℕ) : (Coeff.atOne f).toLinearMap ∘ₗ foldAt (R := R) f j = foldAt f j :=
  LinearMap.ext fun c => by
    change Coeff.atOne f (Coeff.loop j * Coeff.fold f c) = _
    rw [map_mul, Coeff.atOne_loop, Coeff.atOne_fold]
    rfl

/-- **The values fit together**: for one index of the type `f` the value of the folded coefficient for the mesons is the
value of the coefficient for the words before they are cut. -/
theorem mesonWeight_foldAt (P : Parameters R) {N : A → ℕ} (hN : N f = 1) {l : ℕ} (hl : 0 < l) (i : Fin l → ι)
    (π : Perm (Fin l)) : (mesonWeight f P N (mesonKey q f i π).1 (mesonKey q f i π).2).comp
      (foldAt f (withStop (rowsOf q f i) π - 1)) = boundaryValue P N (cycleCount π) := LinearMap.ext fun c => by
  rw [LinearMap.comp_apply, foldAt_apply, mesonWeight_apply, Coeff.loopValue_loop, Coeff.loopValue_fold P hN,
    ← mul_assoc, ← pow_add, boundaryValue_apply]
  exact congrArg (fun j => P.hbar ^ j * _) (mesonExponent_cut hl (rowsOf q f i) π)

/-! ## The sums over the graphs -/

section Expansion

variable {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {H T n : ℕ} {G : PairingData ι H T} {τ : I → A}
  [Fintype I]

variable (f) in
/-- **The formal sum over the connected graphs**, as a function of the number of the new words, after they are cut into
mesons, and of the number of the mesons among them. The factors are those of `TraceFamily.expansion`. -/
def TraceFamily.mesonExpansion {o : ν → Bool} (e : Names q τ G.odd o) (φ : TestField o H T σ J)
    (F : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) : ℕ × ℕ →₀ Expansion H T σ (Coeff A R) :=
  s 0 • ∑ i, Finsupp.single (mesonKey q f (F.word i).label (F.word i).next)
    (mapSum (foldAt f ((F.word i).flavourWords f - 1)) (vertexSum e φ (F.word i) (F.coeff i))) +
    ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ u : Fin (k + 2) → F.Index,
      ∑ p : Matching (owner (lists (F.word ∘ u))), Finsupp.single
        (mesonKey q f (labels (lists (F.word ∘ u)) ∘ freeLabel p) (newWords p (nextAll (F.word ∘ u))))
          (s p.val.card • mapSum (foldAt f (withStop (rowsOf q f (labels (lists (F.word ∘ u)) ∘ freeLabel p))
            (newWords p (nextAll (F.word ∘ u))) - 1))
              (surfaceTerm G e φ (F.word ∘ u) (F.parity ∘ u) (F.coeff ∘ u) p))

/-- There is no term if no letter remains. -/
theorem surfaceTerm_empty {o : ν → Bool} (e : Names q τ G.odd o) (φ : TestField o H T σ J)
    (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    {p : Matching (owner (lists x))} (hk : ¬0 < (unused p).card) : surfaceTerm G e φ x t c p = 0 :=
  dite_eq_right fun h => hk h.2

/-! ### Values -/

variable {D : Type}

variable (f) in
/-- The sum over the numbers `m` of words and `n` of mesons of the values of the coefficients, for formal sums of
integrals. -/
def mesonSum (P : Parameters R) (N : A → ℕ) :
    (ℕ × ℕ →₀ D →₀ Response σ (Coeff A R)) →ₗ[ℂ] (D →₀ Response σ R) :=
  Finsupp.lsum ℂ fun x => mapSum (mesonWeight f P N x.1 x.2)

omit [LinearOrder σ] [Fintype σ] in
theorem mesonSum_single (P : Parameters R) (N : A → ℕ) (x : ℕ × ℕ) (y : D →₀ Response σ (Coeff A R)) :
    mesonSum f P N (Finsupp.single x y) = mapSum (mesonWeight f P N x.1 x.2) y := by
  rw [mesonSum, Finsupp.lsum_single]

omit [LinearOrder σ] [Fintype σ] in
theorem value_mesonSum (P : Parameters R) (N : A → ℕ) (v : TestIntegral H T → ℂ)
    (y : ℕ × ℕ →₀ Expansion H T σ (Coeff A R)) :
    IntegralSum.value v (mesonSum f P N y) = mesonTotal f P N (evaluateParts (IntegralSum.value v) y) := by
  refine LinearMap.congr_fun (f := (IntegralSum.value v).comp (mesonSum f P N))
    (g := (mesonTotal f P N).comp (evaluateParts (IntegralSum.value v))) (Finsupp.lhom_ext fun x s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateParts_single, mesonSum, mesonTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, value_mapSum]

omit [LinearOrder σ] [Fintype σ] in
/-- **The value of the part for given new words**, for one index of the type `f`: it does not matter whether they are
cut into mesons. -/
theorem mesonSum_foldAt (P : Parameters R) {N : A → ℕ} (hN : N f = 1) {l : ℕ} (hl : 0 < l) (i : Fin l → ι)
    (π : Perm (Fin l)) (y : D →₀ Response σ (Coeff A R)) :
    mesonSum f P N (Finsupp.single (mesonKey q f i π) (mapSum (foldAt f (withStop (rowsOf q f i) π - 1)) y)) =
      boundarySum P N (Finsupp.single (cycleCount π) y) := by
  rw [mesonSum_single, mapSum_mapSum, mesonWeight_foldAt P hN hl, boundarySum, Finsupp.lsum_single]

variable {F : PairingData ν H T} (e : Names q τ G.odd F.odd) (φ : TestField F.odd H T σ J)

/-- **M3 with mesons: the sum over all graphs.** For every family of products of closed words with the values of M2, for
every finite set of indices with one index of the type `f` and for every even `ħ` the formal sum for the words in the
entries of the matrices is the sum over the numbers of words and mesons of the values of the coefficients. -/
theorem TraceFamily.mesonExpansion_eq (he : e.Respects) (hq : Opposite q G) (hτ : sizes τ f = 1) (P : Parameters R)
    (F' : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    F.weightedExpansion φ P.hbar (F'.expand e P).word (F'.expand e P).parity (F'.expand e P).coeff s N =
      mesonSum f P (sizes τ) (F'.mesonExpansion f e φ s N) := by
  rw [F'.expansion_eq e φ he hq P s N, TraceFamily.expansion, TraceFamily.mesonExpansion]
  simp only [map_add, map_smul, map_sum]
  refine congrArg₂ (· + ·) (congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => ?_)) (Finset.sum_congr rfl fun k _ =>
    congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_))
  · exact (mesonSum_foldAt P hτ (F'.word i).pos _ _ _).symm
  · rw [← Finsupp.smul_single, ← Finsupp.smul_single, map_smul, map_smul]
    refine congrArg (_ • ·) ?_
    by_cases hk : 0 < (unused p).card
    · exact (mesonSum_foldAt P hτ hk _ _ _).symm
    · rw [surfaceTerm_empty e φ _ _ _ hk, map_zero, Finsupp.single_zero, Finsupp.single_zero, map_zero, map_zero]

end Expansion

/-! ## What holds for all sums -/

section Sorted

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (f R V) in
/-- **The functions of the numbers `m` of words and `n` of mesons** which are zero unless `n ≤ m` and `0 < m`, and whose
coefficients do not contain `ν_f`. -/
def sortedMesons : Submodule ℂ (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) where
  carrier := {y | (∀ x, ¬(x.2 ≤ x.1 ∧ 0 < x.1) → y x = 0) ∧ ∀ x, (Coeff.atOne f).toLinearMap.lTensor V (y x) = y x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => map_zero _⟩
  add_mem' hy hy' := ⟨fun x hx => by rw [Finsupp.add_apply, hy.1 x hx, hy'.1 x hx, add_zero], fun x => by
    rw [Finsupp.add_apply, map_add, hy.2, hy'.2]⟩
  smul_mem' z y hy := ⟨fun x hx => by rw [Finsupp.smul_apply, hy.1 x hx, smul_zero], fun x => by
    rw [Finsupp.smul_apply, map_smul, hy.2]⟩

theorem sortedMesons_le {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R} (hy : y ∈ sortedMesons f R V) (x : ℕ × ℕ) (hx : y x ≠ 0) :
    x.2 ≤ x.1 ∧ 0 < x.1 := by
  by_contra h
  exact hx (hy.1 x h)

theorem sortedMesons_sub {y y' : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R} (hy : y ∈ sortedMesons f R V)
    (hy' : y' ∈ sortedMesons f R V) : y - y' ∈ sortedMesons f R V :=
  ⟨fun x hx => by rw [Finsupp.sub_apply, hy.1 x hx, hy'.1 x hx, sub_zero], fun x => by
    rw [Finsupp.sub_apply, map_sub, hy.2, hy'.2]⟩

theorem sortedMesons_neg {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R} (hy : y ∈ sortedMesons f R V) :
    -y ∈ sortedMesons f R V :=
  ⟨fun x hx => by rw [Finsupp.neg_apply, hy.1 x hx, neg_zero], fun x => by rw [Finsupp.neg_apply, map_neg, hy.2]⟩

/-- The part for given new words. -/
theorem single_mem_sortedMesons {l : ℕ} (hl : 0 < l) (i : Fin l → ι) (π : Perm (Fin l)) {y : V ⊗[ℂ] Coeff A R}
    (hy : (Coeff.atOne f).toLinearMap.lTensor V y = y) :
    Finsupp.single (mesonKey q f i π) y ∈ sortedMesons f R V := by
  refine ⟨fun x hx => Finsupp.single_eq_of_ne fun h => hx ?_, fun x => ?_⟩
  · rw [h]
    refine ⟨?_, cycleCount_pos hl _⟩
    rw [mesonKey_eq]
    exact Nat.le_add_left _ _
  · rw [Finsupp.single_apply]
    split_ifs
    · exact hy
    · exact map_zero _

variable {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {H T : ℕ} {G : PairingData ι H T} {τ : I → A} [Fintype I]
  {o : ν → Bool} (e : Names q τ G.odd o) (φ : TestField o H T σ J)

omit [LinearOrder σ] [Fintype σ] in
theorem atOne_value (v : TestIntegral H T → ℂ) (j : ℕ) (y : Expansion H T σ (Coeff A R)) :
    (Coeff.atOne f).toLinearMap.lTensor _ (IntegralSum.value v (mapSum (foldAt f j) y)) =
      IntegralSum.value v (mapSum (foldAt f j) y) := by
  rw [value_mapSum, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, atOne_foldAt]

/-- **The sums over the graphs** have these properties, for every function of the graphs. -/
theorem TraceFamily.mesonExpansion_sorted (F : TraceFamily q H (Coeff A R)) (v : TestIntegral H T → ℂ) (s : ℕ → ℂ)
    (N : ℕ) : evaluateParts (IntegralSum.value v) (F.mesonExpansion f e φ s N) ∈ sortedMesons f R (Grassmann σ) := by
  unfold TraceFamily.mesonExpansion
  simp only [map_add, map_smul, map_sum, evaluateParts_single]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => single_mem_sortedMesons (F.word i).pos _ _
    (atOne_value v _ _))) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ =>
      Submodule.sum_mem _ fun p _ => ?_))
  by_cases hk : 0 < (unused p).card
  · refine single_mem_sortedMesons hk _ _ ?_
    rw [map_smul, atOne_value]
  · rw [surfaceTerm_empty e φ _ _ _ hk, map_zero, map_zero, smul_zero, Finsupp.single_zero]
    exact zero_mem _

end Sorted

/-! ## Block matrices and multiples of the components -/

section Colour

variable {ν' K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {H T n l : ℕ} {G : PairingData ι H T} {τ : I → A}
  [Fintype I] {κ : K → A} [Fintype K] {o : ν → Bool} {o' : ν' → Bool} (e : Names q τ G.odd o)
  (e' : Names q (colourTypes f τ κ n) G.odd o') {φ : TestField o H T σ J} {φ' : TestField o' H T σ J}
  {u : ν' → Option ν} (hφ : φ'.ExtendsByZero φ u) (hn : ∀ x, u (e'.name x) = (unblockColour x).map e.name)
  {v : TestIntegral H T → ℂ} (hv : TestIntegral.IsLinear v)
include hφ hn hv

/-- The factor for one graph: the number of the blocks for every new word without the type `f`. -/
theorem surfaceTerm_colour (x : Fin (l + 1) → TraceWord q H) (t : Fin (l + 1) → ℕ) (c : Fin (l + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : IntegralSum.value v (surfaceTerm G e' φ' x t c p) =
      ((n + 1 : ℕ) : ℂ) ^ withoutStop (rowsOf q f (labels (lists x) ∘ freeLabel p)) (newWords p (nextAll x)) •
        IntegralSum.value v (surfaceTerm G e φ x t c p) := by
  unfold surfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).symm))
  refine traceSum_colour _ _ _ _ (fun y' y h => ?_) fun y' s h => ?_
  · have h1 (s) : u ((e'.name ∘ y') s) = some ((e.name ∘ y) s) := by
      rw [Function.comp_apply, hn, h]
      rfl
    have h2 := edgePolynomial_extends hφ h1 (freeOwner p) (graph p)
      (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ) hp.2 hp.1
    exact congrArg (IntegralSum.value v) (LinearMap.congr_fun h2 _)
  · have h1 : u ((e'.name ∘ y') s) = none := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact value_edgePolynomial_zero hv φ' (hφ.zero _ h1) _ _ _ _ _ _

theorem vertexSum_colour (X : TraceWord q H) (c : Coeff A R) : IntegralSum.value v (vertexSum e' φ' X c) =
    ((n + 1 : ℕ) : ℂ) ^ withoutStop (rowsOf q f X.label) X.next • IntegralSum.value v (vertexSum e φ X c) := by
  refine (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value v).toAddMonoidHom _).symm))
  refine traceSum_colour _ _ _ _ (fun y' y h => ?_) fun y' s h => ?_
  · have h1 (s) : u ((e'.name ∘ y') s) = some ((e.name ∘ y) s) := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact congrArg (IntegralSum.value v) (vertexTerm_extends hφ X.pos h1 X.jet c)
  · have h1 : u ((e'.name ∘ y') s) = none := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact value_vertexTerm_zero hv φ' ⟨X.len, X.pos, e'.name ∘ y', X.jet⟩ (i := s) (hφ.zero _ h1) c

end Colour

section Multiples

variable {ν' K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {H T n : ℕ} {G : PairingData ι H T} {τ : I → A}
  [Fintype I] {κ : K → A} [Fintype K] {o : ν → Bool} {o' : ν' → Bool} (e : Names q τ G.odd o)
  (e' : Names q (colourTypes f τ κ n) G.odd o') {φ : TestField o H T σ J} {φ' : TestField o' H T σ J} {z : ν → ℂ}
  {t : ℂ} (hz : ∀ y : Entry q τ, z (e.name y) = if q.src y.1.1 = f then t else 1) {u : ν' → Option ν}
  (hφ : φ'.ExtendsByZero (φ.scale z) u) (hn : ∀ x, u (e'.name x) = (unblockColour x).map e.name)
  {v : TestIntegral H T → ℂ} (hv : TestIntegral.IsLinear v)
include hz hφ hn hv

/-- **The factor `c^b t^m`** for `b` words without the type `f` and `m` mesons, on the test field for the block matrices
with `c = n + 1` blocks, in which the index of the type `f` is not repeated, and with the factor `t` for the letters
with rows of the type `f`. -/
theorem TraceFamily.mesonExpansion_colour (F : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateParts (IntegralSum.value v) (F.mesonExpansion f e' φ' s N) =
      scaleMesons (n + 1) t (evaluateParts (IntegralSum.value v) (F.mesonExpansion f e φ s N)) := by
  have h0 {l : ℕ} (i : Fin l → ι) (π : Perm (Fin l)) (w : ℂ) (x : Response σ (Coeff A R)) :
      Finsupp.single (mesonKey q f i π) (w • ((n + 1 : ℕ) : ℂ) ^ withoutStop (rowsOf q f i) π •
        t ^ stops (rowsOf q f i) • x) = scaleMesons (n + 1) t (Finsupp.single (mesonKey q f i π) (w • x)) := by
    rw [scaleMesons_single, mesonKey_sub, mesonKey_snd, Finsupp.smul_single, smul_smul, smul_smul, smul_smul]
    exact congrArg (fun y : ℂ => Finsupp.single _ (y • x)) (by ring)
  have h1 {l : ℕ} (x : Fin (l + 1) → TraceWord q H) (a c) (p : Matching (owner (lists x))) :
      IntegralSum.value v (surfaceTerm (R := R) G e (φ.scale z) x a c p) =
        t ^ stops (rowsOf q f (labels (lists x) ∘ freeLabel p)) • IntegralSum.value v (surfaceTerm G e φ x a c p) := by
    rw [surfaceTerm_scale hz hv, ← singlets_rowsOf]
  have h2 (X : TraceWord q H) (c : Coeff A R) : IntegralSum.value v (vertexSum e (φ.scale z) X c) =
      t ^ stops (rowsOf q f X.label) • IntegralSum.value v (vertexSum e φ X c) := by
    rw [vertexSum_scale hz hv, singlets_rowsOf]
  unfold TraceFamily.mesonExpansion
  simp only [map_add, map_smul, map_sum, evaluateParts_single, value_mapSum, vertexSum_colour e e' hφ hn hv,
    surfaceTerm_colour e e' hφ hn hv, h1, h2]
  refine congrArg₂ (· + ·) (congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => ?_)) (Finset.sum_congr rfl fun k _ =>
    congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_))
  · have h3 := h0 (F.word i).label (F.word i).next 1 ((foldAt f ((F.word i).flavourWords f - 1)).lTensor _
      (IntegralSum.value v (vertexSum e φ (F.word i) (F.coeff i))))
    rwa [one_smul, one_smul] at h3
  · exact h0 (labels (lists (F.word ∘ j)) ∘ freeLabel p) (newWords p (nextAll (F.word ∘ j))) (s p.val.card) _

end Multiples

section Matrices

variable {σ J : Type} [LinearOrder σ] {H T : ℕ} {G : PairingData ι H T} {τ : I → A} {K : Type} (κ : K → A) (n : ℕ)
  (t : ℂ) (φ : TestField (G.matrices q τ).odd H T σ J)

variable (f) in
/-- **The test field for block matrices in which the index of the type `f` is not repeated.** It is `φ` in the diagonal
blocks, where the components for letters with rows of the type `f` are multiplied by `t`, and zero for all other
entries. -/
def colourField : TestField (G.matrices q (colourTypes f τ κ n)).odd H T σ J :=
  (φ.scale fun y => if q.src y.1.1 = f then t else 1).pull unblockColour
    fun _ _ h => congrArg G.odd (unblockColour_field h)

theorem colourField_extends : (colourField f κ n t φ).ExtendsByZero
    (φ.scale fun y => if q.src y.1.1 = f then t else 1) unblockColour := pull_extends _ unblockColour _

theorem mesonExpansion_colourField [Fintype σ] [Fintype J] [Fintype I] [Fintype K] {v : TestIntegral H T → ℂ}
    (hv : TestIntegral.IsLinear v) (F : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateParts (IntegralSum.value v) (F.mesonExpansion f (Names.self G) (colourField f κ n t φ) s N) =
      scaleMesons (n + 1) t (evaluateParts (IntegralSum.value v) (F.mesonExpansion f (Names.self G) φ s N)) :=
  F.mesonExpansion_colour (Names.self G) (Names.self G) (fun _ => rfl) (colourField_extends κ n t φ) (fun x => by
    change unblockColour x = (unblockColour x).map id
    rw [Option.map_id]
    rfl) hv s N

end Matrices

end HTProof.Uniform
end
