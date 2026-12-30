module

public import HTProof.Uniform.AddedField
public import HTProof.Uniform.SingletGenus

/-!
# The operator on local operators with fields without indices

Layer D, statement M4 (c) of `SPEC.md`, section 8, for the uniform couplings with singlets of M8. The local operators
are the combinations of products of singlets and closed words in the other letters (`singletOperators`). For a uniform
coupling `g` with singlets let `Q^o = singletDifferential g` be the operator of `LocalDifferential.lean` at `ν_o = 1`.

* `singletDifferential_operator`: `Q^o(O)` is the sum over the graphs with `O` at the last vertex.
* `singletDifferential_mem`, `singletDifferential_mem_operators`: the coefficients are in the ideal of the parameters,
  and the values are again combinations of products of singlets and closed words.
* `singletDifferential_genus_zero`: in genus zero `Q^o` is an odd derivation.
* `coeff_singletEta_lift`: `Q^o` is the linear part of `η^o_∞` in the presence of an additional even field `s` without
  pairing. In the direction `∫ O [s] c` the linear part is `∫ Q^o(O) [s] c`, up to a sign.
* `singletVariation_lift`: this is true for the theories of the matrix entries, for all finite sets of indices with one
  index of the type `o` and all even `κ`. So `Q^o` is the operator of these theories.
* `singletDifferential_square`: if `η^o_∞(g) = 0`, the operator `Q^o` squares to zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {odd : ι → Bool} {q : Types ι A} {H T : ℕ} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S]
  [Algebra ℂ S] {o : A}

/-! ## Local operators with singlets -/

variable (q H o) in
/-- **The local operators with singlets**: the combinations of products of singlets and closed words in the other
letters, as elements of the algebra of cyclic words. The product of zero words is `1`. -/
def singletOperators (odd : ι → Bool) : Submodule ℂ (Words odd H) :=
  Submodule.span ℂ (insert 1 {x | ∃ O : TraceWord q H, O.Alone o ∧ O.operator odd = x})

theorem singletOperators_le : singletOperators q H o odd ≤ localOperators q H odd :=
  Submodule.span_mono (Set.insert_subset_insert fun _ ⟨O, _, h⟩ => ⟨O, h⟩)

/-- The words along a permutation which fixes the singlets are local operators with singlets. -/
theorem traces_mem_singletOperators {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (ho : Alone o (q.src ∘ i) π) (Q : Jets (Fin k) H) : traces odd H i π Q ∈ singletOperators q H o odd := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add]; exact add_mem hQ hQ'
  | monomial p c =>
    rw [show MvPolynomial.monomial p c = c • MvPolynomial.monomial p (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    cases k with
    | zero => exact .inl ((traces_monomial i π p 1).trans (one_smul ℂ _))
    | succ k =>
      refine .inr ⟨⟨⟨k + 1, Nat.succ_pos k, i, separate p⟩, π, h⟩, ho, ?_⟩
      exact congrArg (traces odd H i π) (tensor_separate p)

/-! ## The operator -/

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  (hs : SingletType q o) (g : SingletSpace q o G P (H + T))

/-- **The operator `Q^o` of a uniform coupling with singlets** on the local operators: the operator `Q` at `ν_o = 1`. -/
def singletDifferential : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  (mapAtOne o).comp (localDifferential hd hG hq g.toSpace)

/-- **M4 (c) with singlets: the sum over the graphs.** For a product `O` of closed words and every presentation of `g`
as a sum of products of closed words `Q^o(O)` is the sum over the graphs with `O` at the last vertex, at `ν_o = 1`. -/
theorem singletDifferential_operator {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) (O : TraceWord q H) :
    singletDifferential hd hG hq g (O.operator G.odd) = mapAtOne o (f.localOperator G (loopSign (H + T)) N O) :=
  congrArg (mapAtOne o) (localDifferential_operator hd hG hq g.toSpace hf hg hN O)

theorem singletDifferential_one : singletDifferential hd hG hq g 1 = 0 :=
  (congrArg (mapAtOne o) (localDifferential_one hd hG hq g.toSpace)).trans (map_zero _)

/-- The coefficients of `Q^o(x)` are in the ideal of the parameters. -/
theorem singletDifferential_mem {x : Words G.odd H} (hx : x ∈ localOperators q H G.odd) :
    singletDifferential hd hG hq g x ∈ (Coeff.ideal A P).baseChange (Words G.odd H) := by
  have h := localDifferential_mem hd hG hq g.toSpace hx
  change mapAtOne o (localDifferential hd hG hq g.toSpace x) ∈ _
  generalize localDifferential hd hG hq g.toSpace x = y at h ⊢
  obtain ⟨y, rfl⟩ := h
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add]; exact add_mem hy hy'
  | tmul v c => exact Submodule.tmul_mem_baseChange_of_mem v (Coeff.atOne_mem_ideal P o c.2)

/-- **The values of `Q^o` are local operators with singlets**, with coefficients: a singlet which remains is a word of
its own. -/
theorem singletDifferential_mem_operators {x : Words G.odd H} (hx : x ∈ singletOperators q H o G.odd) :
    singletDifferential hd hG hq g x ∈
      LinearMap.range ((singletOperators q H o G.odd).subtype.rTensor (Coeff A R)) := by
  obtain ⟨f, hf, hf', -, hg⟩ := g.exists_family
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx
  | mem x hx =>
    rcases hx with rfl | ⟨O, hO, rfl⟩
    · rw [singletDifferential_one]
      exact zero_mem _
    rw [singletDifferential_operator hd hG hq g hf hg P.nil, TraceFamily.localOperator, map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [map_smul, map_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ => ?_)
    rw [map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    let y := finalWord (f.word ∘ u) O
    have hy (v) : (y v).Alone o := by
      have h {X Y : TraceWord q H} (hX : X = Y) (hY : Y.Alone o) : X.Alone o := hX ▸ hY
      induction v using Fin.lastCases with
      | last => exact h (finalWord_last (f.word ∘ u) O) hO
      | cast v => exact h (finalWord_cast (f.word ∘ u) O v) (hf' (u v)).1
    rw [operatorTerm]
    by_cases h1 : ∏ e ∈ p.val, G.fields.coeff (labels (lists y)) e = 0
    · rw [operatorJet_eq_zero _ h1, LinearMap.zero_apply, map_zero, zero_tmul, map_zero]
      exact zero_mem _
    have h2 (e) (he : e ∈ p.val) : G.pair (labels (lists y) (ofLex e).1) (labels (lists y) (ofLex e).2) ≠ 0 := by
      have h := Finset.prod_ne_zero_iff.mp h1 e he
      rwa [show G.fields.coeff (labels (lists y)) e =
        G.pair (labels (lists y) (ofLex e).1) (labels (lists y) (ofLex e).2) from
          ite_eq_right (p.prop.ordered e he).ne] at h
    exact ⟨⟨_, traces_mem_singletOperators (closed_newWords (closed_nextAll y) fun e he => hq _ _ (h2 e he))
      (alone_newWords p (nextAll y) (alone_nextAll hy)) _⟩ ⊗ₜ _, rfl⟩

/-! ## Genus zero -/

/-- A derivation with other coefficients. -/
theorem isDerivation_lTensor {odd : ι → Bool} {B B' : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup B']
    [Module ℂ B'] {θ : B →ₗ[ℂ] B} {θ' : B' →ₗ[ℂ] B'} (β : B →ₗ[ℂ] B') (hβ : ∀ b, β (θ b) = θ' (β b)) {k : ℕ}
    {D : Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B} (h : IsDerivation θ k D) : IsDerivation θ' k ((β.lTensor _).comp D) where
  mul x y := by
    have h1 (m : Str odd ⊗[ℂ] B) : β.lTensor _ (rightMul θ y m) = rightMul θ' y (β.lTensor _ m) := by
      induction m using TensorProduct.inductionOn with
      | add m m' hm hm' => simp only [map_add, hm, hm']
      | tmul v c => simp only [rightMul_apply, map_smul, map_add, LinearMap.lTensor_tmul, hβ]
    have h2 (z : Str odd) (m : Str odd ⊗[ℂ] B) : β.lTensor _ (z • m) = z • β.lTensor _ m := by
      induction m using TensorProduct.inductionOn with
      | add m m' hm hm' => simp only [smul_add, map_add, hm, hm']
      | tmul v c => rfl
    rw [LinearMap.comp_apply, h.mul, map_add, h1, h2]
    rfl
  parity x := by
    have h1 (m : Str odd ⊗[ℂ] B) : totalTwist θ' (β.lTensor _ m) = β.lTensor _ (totalTwist θ m) := by
      induction m using TensorProduct.inductionOn with
      | add m m' hm hm' => simp only [map_add, hm, hm']
      | tmul v c => exact congrArg (_ ⊗ₜ[ℂ] ·) (hβ c).symm
    rw [LinearMap.comp_apply, h1, h.parity, map_smul]
    rfl

/-- **M4 (c) with singlets.** In genus zero `Q^o` is an odd derivation of the algebra of cyclic words. -/
theorem singletDifferential_genus_zero : ∃ Q₀ : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R,
    IsDerivation (coeffSign P) 1 Q₀ ∧ ∀ x ∈ singletOperators q H o G.odd,
      genusExpansion (singletDifferential hd hG hq g x) 0 = Q₀ x := by
  obtain ⟨Q₀, h1, h2⟩ := localDifferential_genus_zero hd hG hq g.toSpace
  refine ⟨_, isDerivation_lTensor (Boundary.atOne o).toLinearMap (fun b => ?_) h1, fun x hx => ?_⟩
  · induction b using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul f r => rfl
  · rw [LinearMap.comp_apply, ← h2 x (singletOperators_le hx), genusExpansion_eq, genusExpansion_eq]
    change (Coeff.part 0).lTensor _ (mapAtOne o _) = _
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => Coeff.part_atOne 0 c)) _

/-! ## Values and maps of the parameters -/

section Values

variable {u : R →ₗ[ℂ] S} {κ : Subalgebra.center ℂ R} {κ' : Subalgebra.center ℂ S}
  (hu : ∀ r, u ((κ : R) * r) = (κ' : S) * u r) (N : A → ℕ)
include hu

variable (o) in
/-- The values of the coefficients commute with a linear map of the parameters which respects the multiplication with
`κ`. -/
theorem singletWeight_mapBy (j : ℕ) (c : Coeff A R) :
    singletWeight κ' N o j (Coeff.mapBy u c) = u (singletWeight κ N o j c) := by
  have h1 (f : Polynomial ℂ) (r : R) : powersAt κ' (f ⊗ₜ[ℂ] u r) = u (powersAt κ (f ⊗ₜ[ℂ] r)) := by
    induction f using Polynomial.induction_on' with
    | add f f' hf hf' => rw [add_tmul, add_tmul, map_add, map_add, map_add, hf, hf']
    | monomial m z =>
      have h2 : u ((κ : R) ^ m * r) = (κ' : S) ^ m * u r := by
        induction m with
        | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
        | succ m ih => rw [pow_succ', pow_succ', mul_assoc, hu, ih, mul_assoc]
      have h3 (Q : Type) [Ring Q] [Algebra ℂ Q] (κ : Subalgebra.center ℂ Q) (r : Q) :
          powersAt κ (Polynomial.monomial m z ⊗ₜ[ℂ] r) = z • ((κ : Q) ^ m * r) := by
        rw [powersAt_tmul, Polynomial.aeval_monomial, Subalgebra.coe_mul, ← smul_mul_assoc, Algebra.smul_def]
        rfl
      rw [h3, h3, ← h2, map_smul]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r =>
    rw [Coeff.mapBy_tmul, singletWeight_apply, singletWeight_apply, powersMap_tmul, powersMap_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h1]

variable (o) in
/-- The value of a coupling commutes with a linear map of the parameters which respects the multiplication with `κ`. -/
theorem singletValue_mapBy {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (y : Classes odd H ⊗[ℂ] Coeff A R) : singletValue o F e κ' N ((Coeff.mapBy u).lTensor _ y) =
      u.lTensor _ (singletValue o F e κ N y) := by
  refine LinearMap.congr_fun (f := singletValue o F e κ' N ∘ₗ (Coeff.mapBy u).lTensor _)
    (g := u.lTensor _ ∘ₗ singletValue o F e κ N) (TensorProduct.ext' fun x c => ?_) y
  obtain ⟨x, rfl⟩ : ∃ y, wordClass odd H y = x := Submodule.mkQ_surjective _ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, singletValue_tmul, singletValue_tmul,
    singletWords_apply, singletWords_apply, map_sortedWords]
  simp only [singletWeight_mapBy o hu]
  rfl

end Values

section Shift

open OddExtension (base coeff gen)

/-- An even parameter in the parameters with one more odd parameter. -/
theorem base_even {κ : R} (hκ : P.parity κ = κ) : P.extend.parity (base P.parity κ) = base P.parity κ :=
  (OddExtension.parity_base P.parity κ).trans (congrArg _ hκ)

/-- The square of the parameter `κ` in the parameters with one more odd parameter. -/
theorem atLoop_extend {κ : R} (hκ : P.parity κ = κ) : P.extend.atLoop (base P.parity κ ^ 2) (P.extend.parity_sq
    (base_even hκ)) = (P.atLoop (κ ^ 2) (P.parity_sq hκ)).extend := by
  have h : base P.parity κ ^ 2 = base P.parity (κ ^ 2) := (map_pow _ _ _).symm
  simp only [h]
  rfl

variable (z : SingletSpace q o G P (H + T + 1)) (τ : I → A) [Fintype I] (κ : R) (hκ : P.parity κ = κ)

/-- **The value of `g + θ z`** is the shift of the values. -/
theorem singletValue_shift : ((g.shift z).ev τ (base P.parity κ) (base_even hκ)).val =
    ((G.matrices q τ).shiftCoupling (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ) (z.ev τ κ hκ)).val := by
  let F := G.matrices q τ
  let W := singletValue o F (Names.self G) (P.extend.evenCentral (base P.parity κ) (base_even hκ)) (sizes τ)
  have h1 : W ((Coeff.mapBy (base P.parity).toLinearMap).lTensor _ g.val) =
      (base P.parity).toLinearMap.lTensor _ (g.ev τ κ hκ).val :=
    singletValue_mapBy o (κ := P.evenCentral κ hκ) (fun r => map_mul (base P.parity) κ r) _ F (Names.self G) _
  have h2 : W ((Coeff.mapBy (timesTheta P)).lTensor _ z.val) = (timesTheta P).lTensor _ (z.ev τ κ hκ).val := by
    refine singletValue_mapBy o (κ := P.evenCentral κ hκ) (fun r => ?_) _ F (Names.self G) _
    change base P.parity (κ * r) * _ = base P.parity κ * (base P.parity r * _)
    rw [map_mul, mul_assoc]
  have h3 := moveTheta_eq (P := P.atLoop (κ ^ 2) (P.parity_sq hκ)) F (z.ev τ κ hκ).2
  exact (map_add W _ _).trans (congrArg₂ (· + ·) h1
    ((map_smul W _ _).trans ((congrArg ((-1 : ℂ) ^ (H + T + 1) • ·) h2).trans h3.symm)))

include hs in
/-- **The linear part and the values.** For every finite set of indices with one index of the type `o` and every even
`κ` the value of the coefficient of `θ` in `η^o_∞(g + θ z)` is the coefficient of `θ` in the vector field of the
theory of the matrix entries at `ev(g) + θ ev(z)`. -/
theorem singletValue_coeff_eta (hτ : sizes τ o = 1) :
    singletValue o (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) (sizes τ)
      ((Coeff.mapBy (coeff P.parity)).lTensor _ (singletEta hd hG hq hs (g.shift z)).val) =
        (G.matrices q τ).variation hd (matrices_compatible q τ hG)
          (Bulk.signed H T (P.atLoop (κ ^ 2) (P.parity_sq hκ))) (g.ev τ κ hκ) (z.ev τ κ hκ) := by
  let F := G.matrices q τ
  let hF := matrices_compatible q τ hG
  refine (singletValue_mapBy o (κ := P.extend.evenCentral (base P.parity κ) (base_even hκ)) (fun x => ?_) _ F
    (Names.self G) _).trans ?_
  · change coeff P.parity (base P.parity κ * x) = κ * coeff P.parity x
    rw [OddExtension.coeff_mul, OddExtension.coeff_base, OddExtension.body_base, zero_mul, add_zero]
  refine congrArg ((coeff P.parity).lTensor _) ?_
  refine (congrArg Subtype.val (singletEta_ev (P := P.extend) hd hG hq hs (g.shift z) τ hτ (base P.parity κ)
    (base_even hκ))).trans ?_
  refine eta_parameters F hd hF ?_ _ _ (singletValue_shift g z τ κ hκ)
  exact (congrArg (fun P => P.withLoop (loopSign (H + T))) (atLoop_extend hκ)).trans
    (Parameters.withLoop_extend _ _).symm

end Shift

/-! ## The linear part of the vector field -/

section Linear

/-- An additional field whose rows and columns have the same type. If this is the type `o`, it is a singlet. -/
theorem addType_singlet (hs : SingletType q o) (a : A) : SingletType (addType q a) o := fun i => by
  cases i with
  | none => exact Iff.rfl
  | some i => exact hs i

variable (o) in
/-- The value at `ν_o = 1` of a product with a coefficient without `ν_o`. -/
theorem mapAtOne_mulRight {V : Type} [AddCommGroup V] [Module ℂ V] {c : Coeff A R} (hc : Coeff.atOne o c = c)
    (y : V ⊗[ℂ] Coeff A R) : mapAtOne o ((LinearMap.mulRight ℂ c).lTensor V y) =
      (LinearMap.mulRight ℂ c).lTensor V (mapAtOne o y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v b =>
    refine congrArg (v ⊗ₜ[ℂ] ·) ?_
    change Coeff.atOne o (b * c) = Coeff.atOne o b * c
    rw [map_mul, hc]

variable (o) in
/-- The value at `ν_o = 1` commutes with the maps of the other factor. -/
theorem mapAtOne_rTensor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (u : V →ₗ[ℂ] W)
    (y : V ⊗[ℂ] Coeff A R) : mapAtOne o (u.rTensor _ y) = u.rTensor _ (mapAtOne o y) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]

/-- A uniform coupling with singlets as a coupling of the theory with one more field. -/
theorem SingletSpace.exists_lift (a : A) : ∃ (f : TraceFamily q H (Coeff A R))
    (g' : SingletSpace (addType q a) o (addField G) P (H + T)), f.Good G.odd P (fun _ => False) (H + T) ∧
      f.sum G.odd = g.val ∧ (f.lift a).sum (addField G).odd = g'.val := by
  obtain ⟨f, h1, h2, h3, h4⟩ := g.exists_family
  exact ⟨f, ⟨_, mem_singletCouplings_iff.mpr ⟨f.lift a, h1, h2, h3, rfl⟩⟩, h1, h4, rfl⟩

variable (a : A) {g : SingletSpace q o G P (H + T)} {g' : SingletSpace (addType q a) o (addField G) P (H + T)}
  {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  (hg' : (f.lift a).sum (addField G).odd = g'.val) {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
  (u : Fin k → MvPolynomial (Fin H) ℂ) {t : ℕ} {c : Coeff A R}
  (h1 : (-1 : ℂ) ^ ((oddPlaces G.odd i).card + t) = (-1) ^ (H + T + 1)) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
  (h3 : Coeff.atOne o c = c)
include hf hg hg' h h1 h2 h3

/-- **M4 (c) with singlets: `Q^o` is the linear part of the vector field in the presence of a field `s` without
pairing.** To any theory let an even field `s` be added, which has no pairing. It can be a singlet or a matrix. Let
`O` be a product of closed words of the theory, or `O = 1`. The coefficient of `θ` in the vector field `η^o_∞` at
`g + θ ∫ O [s] c` is `(-1)^(H+T+1)` times `∫ Q^o(O) [s] c`, where `Q^o` is the operator of the coupling `g` of the
given theory. Here `∫` is the class modulo total derivatives, and `θ` is written to the right of all other factors.
The coefficient `c` does not contain `ν_o` and has the right parity. It need not be in the ideal of the parameters. Here
`g + θ ∫ O [s] c` has to be a uniform coupling with singlets: every singlet in `O` is a word of its own, and if `O = 1`
and `s` is a singlet, `c` has no constant term. -/
theorem coeff_singletEta_lift {g'' : SingletSpace (addType q a) o (addField G) P.extend (H + T)}
    (hg'' : g''.val = (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ g'.val +
      (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _
        (wordClass _ H (liftWords G (traces G.odd H i π (tensorJets u)) *
          word _ [((none, 0) : Jet (Option ι) H)]) ⊗ₜ[ℂ] c)) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _
        (singletEta hd (addField_compatible hG) (addField_opposite hq a) (addType_singlet hs a) g'').val =
      (-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass _ H).rTensor _
        ((LinearMap.mulRight ℂ (word _ [((none, 0) : Jet (Option ι) H)])).rTensor _
          ((liftWords G).toLinearMap.rTensor _
            (singletDifferential hd hG hq g (traces G.odd H i π (tensorJets u)))))) := by
  have h4 := coeff_eta_lift hd hG hq a (g := g.toSpace) (g' := g'.toSpace) hf hg hg' h u h1 h2 (g'' := g''.toSpace) hg''
  refine (mapAtOne_mapBy o _ _).symm.trans ((congrArg (mapAtOne o) h4).trans ?_)
  rw [map_smul, mapAtOne_mulRight o h3, mapAtOne_rTensor, mapAtOne_rTensor, mapAtOne_rTensor]
  rfl

include hs in
/-- **M4 (c) with singlets: `Q^o` is the operator of the theory for all sizes of the matrices.** To any theory let an
even field `s` without pairing be added, and let `∫ O [s] c` be a uniform coupling with singlets. Let `I` be a finite
set of indices with one index of the type `o`, and let `κ` be even. In the theory of the matrix entries with the loop
parameter `κ²` the coefficient of `θ` in the vector field at `ev(g) + θ ev(∫ O [s] c)` is `(-1)^(H+T+1)` times the value
of `∫ Q^o(O) [s] c`. -/
theorem singletVariation_lift (z : SingletSpace (addType q a) o (addField G) P (H + T + 1))
    (hz : z.val = wordClass _ H (liftWords G (traces G.odd H i π (tensorJets u)) *
      word _ [((none, 0) : Jet (Option ι) H)]) ⊗ₜ[ℂ] c) {I : Type} [Fintype I] (τ : I → A) (hτ : sizes τ o = 1) (κ : R)
    (hκ : P.parity κ = κ) :
    ((addField G).matrices (addType q a) τ).variation hd
        (matrices_compatible (addType q a) τ (addField_compatible hG))
        (Bulk.signed H T (P.atLoop (κ ^ 2) (P.parity_sq hκ))) (g'.ev τ κ hκ) (z.ev τ κ hκ) =
      singletValue o ((addField G).matrices (addType q a) τ) (Names.self (addField G)) (P.evenCentral κ hκ) (sizes τ)
        ((-1 : ℂ) ^ (H + T + 1) • (LinearMap.mulRight ℂ c).lTensor _ ((wordClass _ H).rTensor _
          ((LinearMap.mulRight ℂ (word _ [((none, 0) : Jet (Option ι) H)])).rTensor _
            ((liftWords G).toLinearMap.rTensor _
              (singletDifferential hd hG hq g (traces G.odd H i π (tensorJets u))))))) := by
  rw [← singletValue_coeff_eta hd (addField_compatible hG) (addField_opposite hq a) (addType_singlet hs a) g' z τ κ
    hκ hτ]
  exact congrArg _ (coeff_singletEta_lift hd hG hq hs a hf hg hg' h u h1 h2 h3 (by rw [← hz]; rfl))

end Linear

/-! ## The square -/

/-- The value at `ν_o = 1` of the extension to elements with coefficients. -/
theorem withCoefficients_atOne {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (Q : V →ₗ[ℂ] W ⊗[ℂ] Coeff A R) (y : V ⊗[ℂ] Coeff A R) :
    withCoefficients ((mapAtOne o).comp Q) (mapAtOne o y) = mapAtOne o (withCoefficients Q y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c =>
    rw [LinearMap.lTensor_tmul, withCoefficients_tmul, withCoefficients_tmul, LinearMap.comp_apply]
    generalize Q v = m
    induction m using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w b => exact congrArg (w ⊗ₜ[ℂ] ·) (map_mul (Coeff.atOne o) b c).symm

/-- **M4 (c) with singlets: the operator `Q^o` squares to zero at a zero of the vector field.** Let `g` be a uniform
coupling with singlets and `η^o_∞(g) = 0`, that is, a theory for all sizes of the matrices. Then `Q^o(Q^o(x)) = 0` for
every local operator `x`, with nothing divided out. Here `Q^o(y c) = Q^o(y) c` for coefficients `c`. -/
theorem singletDifferential_square (h0 : singletEta hd hG hq hs g = 0) {x : Words G.odd H}
    (hx : x ∈ localOperators q H G.odd) :
    withCoefficients (singletDifferential hd hG hq g) (singletDifferential hd hG hq g x) = 0 :=
  (withCoefficients_atOne _ _).trans
    (specialize_square hd hG hq (Coeff.oneAt_oneAt o) (congrArg Subtype.val h0) hx)

end HTProof.Uniform
end
