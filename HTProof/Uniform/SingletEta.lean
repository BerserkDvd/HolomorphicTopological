module

public import HTProof.Uniform.SingletCouplings
public import HTProof.Uniform.SpecialValues

/-!
# The vector field on uniform couplings with fields without indices

Layer D, for statement M8 of `SPEC.md`, section 8. Let `o` be the type of the fields without indices. The uniform
couplings with singlets over the parameters `P` are the space `SingletSpace q o G P d`, a subspace of the uniform
couplings of `Eta.lean`. For a finite set of indices with one index of the type `o` and for an even `κ` the value of
such a coupling `g` is `g.ev τ κ hκ`, a coupling of the theory of the matrix entries for the loop parameter `κ²`. The
vector field `singletEta g` is `η_∞(g)` at `ν_o = 1`.

* `singletEta_eq`: it is the sum over the graphs for every presentation of `g` by words.
* `singletEta_ev`, `singletEta_unique`: its values are the vector fields of the theories of the matrix entries, and it
  is the only map with these values.
* `singletEta_square`: it squares to zero.
* `singletSolution_iff`: it is zero at `g` if and only if the values of `g` are theories for all finite sets of indices
  with one index of the type `o` and all even `κ`.
* `SingletSpace.ext_ev`: the values determine `g`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {H T : ℕ} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

/-! ## Uniform couplings at `ν_o = 1` -/

section AtOne

variable (o : A)

theorem Coeff.atOne_mapBy (u : R →ₗ[ℂ] S) (c : Coeff A R) :
    Coeff.atOne o (Coeff.mapBy u c) = Coeff.mapBy u (Coeff.atOne o c) := Coeff.specialize_mapBy (Coeff.oneAt o) u c

theorem Coeff.constant_mapBy (u : R →ₗ[ℂ] S) (c : Coeff A R) :
    Coeff.constant (Coeff.mapBy u c) = u (Coeff.constant c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => rw [Coeff.mapBy_tmul, Coeff.constant_tmul, Coeff.constant_tmul, map_smul]

/-- An element with coefficients in the polynomials, at `ν_o = 1`. -/
abbrev mapAtOne {V : Type} [AddCommGroup V] [Module ℂ V] : V ⊗[ℂ] Coeff A R →ₗ[ℂ] V ⊗[ℂ] Coeff A R :=
  (Coeff.atOne o).toLinearMap.lTensor V

theorem mapAtOne_mapAtOne {V : Type} [AddCommGroup V] [Module ℂ V] (y : V ⊗[ℂ] Coeff A R) :
    mapAtOne o (mapAtOne o y) = mapAtOne o y := specializeBy_specializeBy (Coeff.oneAt_oneAt o) y

theorem mapAtOne_mapBy {V : Type} [AddCommGroup V] [Module ℂ V] (u : R →ₗ[ℂ] S) (y : V ⊗[ℂ] Coeff A R) :
    mapAtOne o ((Coeff.mapBy u).lTensor V y) = (Coeff.mapBy u).lTensor V (mapAtOne o y) :=
  specializeBy_mapBy (Coeff.oneAt o) u y

variable {odd : ι → Bool} {P : Parameters R} {free : ι → Prop} {d : ℕ}

theorem TraceFamily.Good.atOne {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) :
    (f.map (Coeff.atOne o)).Good odd P free d := hf.specialize (Coeff.oneAt o)

variable {G : PairingData ι H T}

/-- **The value of a uniform coupling at `ν_o = 1`.** -/
abbrev Space.atOne (g : Space q G P d) : Space q G P d := g.specialize (Coeff.oneAt o)

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **The vector field at `ν_o = 1`** depends only on the coupling at `ν_o = 1`. -/
theorem atOne_eta (g : Space q G P (H + T)) : (eta hd hG hq (g.atOne o)).atOne o = (eta hd hG hq g).atOne o :=
  specialize_eta (Coeff.oneAt_oneAt o) hd hG hq g

theorem Space.atOne_shift (g : Space q G P (H + T)) (z : Space q G P (H + T + 1)) :
    (g.shift z).atOne o = (g.atOne o).shift (z.atOne o) := Space.specialize_shift (Coeff.oneAt o) g z

end AtOne

/-! ## Uniform couplings with singlets -/

variable {o : A} {G : PairingData ι H T} {P : Parameters R}

variable (q o G P) in
/-- **The uniform couplings with fields without indices** of the parity `d` over the parameters `P`. The fields of the
type `o` are the singlets. For `d = H + T` this is the space `𝔤^o_∞(R)` of `SPEC.md`. -/
abbrev SingletSpace (d : ℕ) := ↥(singletCouplings G.odd q o H P (fun _ => False) d)

namespace SingletSpace

variable {d : ℕ} (g : SingletSpace q o G P d)

/-- A uniform coupling with singlets as a uniform coupling. -/
def toSpace : Space q G P d := ⟨g.val, singletCouplings_le g.2⟩

/-- A uniform coupling with singlets is the sum of a family of products of words, in which every singlet is a word of
its own. -/
theorem exists_family : ∃ f : TraceFamily q H (Coeff A R), f.Good G.odd P (fun _ => False) d ∧ f.Singlet o ∧
    (∀ i, Coeff.atOne o (f.coeff i) = f.coeff i) ∧ f.sum G.odd = g.val := mem_singletCouplings_iff.mp g.2

/-- The coefficients do not contain `ν_o`. -/
theorem toSpace_atOne : g.toSpace.atOne o = g.toSpace := by
  obtain ⟨f, -, -, h, hg⟩ := g.exists_family
  refine Subtype.ext ?_
  change mapAtOne o g.val = g.val
  rw [← hg, ← f.sum_map (Coeff.atOne o).toLinearMap]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ[ℂ] ·) (h i)

/-- **The value** `ev_{I,κ}(g)` for the finite set `I` of indices with the types `τ` and for an even `κ`. It is a
coupling of the theory of the matrix entries for the loop parameter `κ²`. -/
def ev (τ : I → A) [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    (G.matrices q τ).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) d :=
  ⟨singletValue o (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) (sizes τ) g.val,
    singletValue_mem _ _ (singletCouplings_le g.2) _ hκ⟩

/-- The value for a complex number `κ`. -/
abbrev evNumber (τ : I → A) [Fintype I] (κ : ℂ) :
    (G.matrices q τ).SpaceAt (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) d :=
  g.ev τ (algebraMap ℂ R κ) (P.parity.commutes κ)

variable {g}

/-- **M5 with singlets: the values determine a uniform coupling.** It is enough to know them for complex `κ ≠ 0` and for
the finite sets of indices with one index of the type `o`. -/
theorem ext_ev (hs : SingletType q o) {g' : SingletSpace q o G P d} (h : ∀ (I : Type) [Fintype I] (τ : I → A) (κ : ℂ),
    sizes τ o = 1 → κ ≠ 0 → g.evNumber τ κ = g'.evNumber τ κ) : g = g' := by
  refine Subtype.ext (sub_eq_zero.mp (singlet_eq_zero_of_values (sub_mem g.2 g'.2) hs fun I _ τ hτ =>
    ⟨_, T, G.matrices q τ, Names.self G, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ κ hτ h0)

end SingletSpace

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hs : SingletType q o)

include hq hs in
/-- The values of the sum over the graphs for a family. -/
theorem TraceFamily.Singlet.eta_value {f : TraceFamily q H (Coeff A R)} (hf' : f.Singlet o)
    (hf : f.Good G.odd P (fun _ => False) (H + T)) {τ : I → A} [Fintype I] (hτ : sizes τ o = 1) {F : PairingData ν H T}
    (hF : F.fields.Compatible) (e : Names q τ G.odd F.odd) (he : e.Respects) (ε : ℂ) {κ : R} (hκ : P.parity κ = κ)
    {N : ℕ} (hN : P.ideal ^ N = ⊥) (g : F.SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (H + T))
    (hg : g.val = singletValue o F e (P.evenCentral κ hκ) (sizes τ) (f.sum G.odd)) :
    singletValue o F e (P.evenCentral κ hκ) (sizes τ) (f.eta G ε N) =
      (F.eta hd hF ((P.atLoop (κ ^ 2) (P.parity_sq hκ)).withLoop ε) g).val := by
  obtain ⟨h1, h2⟩ := hf.expand_singlet (o := o) F e (sizes τ) hκ (P.parity_sq hκ)
  rw [f.singletValue_eta ε e he hq hs hτ (P.evenCentral κ hκ) hd hf']
  refine (F.eta_eq hd hF ((P.atLoop (κ ^ 2) (P.parity_sq hκ)).withLoop ε) g _ _ _ hN (fun i => (h1 i).1)
    (fun i => (h2 i).resolve_right fun h => ?_) (fun i => (h1 i).2) ?_).symm
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expandWith e _).word i).pos⟩
    exact hx
  · rw [hg, f.singletValue_sum]
    rfl

/-- **The vector field `η^o_∞`** on the uniform couplings with singlets: the value of `η_∞` at `ν_o = 1`. -/
def singletEta (g : SingletSpace q o G P (H + T)) : SingletSpace q o G P (H + T + 1) :=
  ⟨mapAtOne o (eta hd hG hq g.toSpace).val, by
    obtain ⟨f, h1, h2, -, hg⟩ := g.exists_family
    rw [eta_eq hd hG hq g.toSpace h1 hg P.nil]
    exact h2.eta_mem hs h1 hd hq (fun _ _ _ => id) _ _⟩

theorem singletEta_toSpace (g : SingletSpace q o G P (H + T)) :
    (singletEta hd hG hq hs g).toSpace = (eta hd hG hq g.toSpace).atOne o := rfl

/-- **M2 with singlets: the sum over the graphs.** For every presentation of `g` as a sum of products of closed words
the vector field is the sum over the graphs of M2, with the weights of the surfaces at `ν_o = 1`. -/
theorem singletEta_eq (g : SingletSpace q o G P (H + T)) {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) :
    (singletEta hd hG hq hs g).val = mapAtOne o (f.eta G (loopSign (H + T)) N) :=
  congrArg (mapAtOne o) (eta_eq hd hG hq g.toSpace hf hg hN)

/-- **The values in a theory with other names**: a theory `F` in which the entries of the matrices have the names `e`.
-/
theorem singletEta_value (g : SingletSpace q o G P (H + T)) {τ : I → A} [Fintype I] (hτ : sizes τ o = 1)
    {F : PairingData ν H T} (hF : F.fields.Compatible) (e : Names q τ G.odd F.odd) (he : e.Respects) {κ : R}
    (hκ : P.parity κ = κ) (g' : F.SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (H + T))
    (hg : g'.val = singletValue o F e (P.evenCentral κ hκ) (sizes τ) g.val) :
    singletValue o F e (P.evenCentral κ hκ) (sizes τ) (singletEta hd hG hq hs g).val =
      (F.eta hd hF ((P.atLoop (κ ^ 2) (P.parity_sq hκ)).withLoop (loopSign (H + T))) g').val := by
  obtain ⟨f, h1, h2, -, hf⟩ := g.exists_family
  rw [singletEta_eq hd hG hq hs g h1 hf P.nil, singletValue_atOne]
  exact h2.eta_value hd hq hs h1 hτ hF e he _ hκ P.nil g' (by rw [hg, hf])

/-- **M2 with singlets: the values.** For every finite set of indices with one index of the type `o` and every even `κ`
the value of `η^o_∞(g)` is the vector field of the theory of the matrix entries at the value of `g`, for the loop
parameter `κ²`. -/
theorem singletEta_ev (g : SingletSpace q o G P (H + T)) (τ : I → A) [Fintype I] (hτ : sizes τ o = 1) (κ : R)
    (hκ : P.parity κ = κ) : (singletEta hd hG hq hs g).ev τ κ hκ = (G.matrices q τ).eta hd
      (matrices_compatible q τ hG) (Bulk.signed H T (P.atLoop (κ ^ 2) (P.parity_sq hκ))) (g.ev τ κ hκ) :=
  Subtype.ext (singletEta_value hd hG hq hs g hτ (matrices_compatible q τ hG) (Names.self G)
    (Names.self_respects G τ) hκ (g.ev τ κ hκ) rfl)

/-- **M2 with singlets: uniqueness.** There is only one map with these values. It is enough to know them for complex
`κ ≠ 0`. -/
theorem singletEta_unique (η : SingletSpace q o G P (H + T) → SingletSpace q o G P (H + T + 1))
    (h : ∀ g (I : Type) [Fintype I] (τ : I → A) (κ : ℂ), sizes τ o = 1 → κ ≠ 0 → (η g).evNumber τ κ =
      (G.matrices q τ).eta hd (matrices_compatible q τ hG)
        (Bulk.signed H T (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ)))) (g.evNumber τ κ)) :
    η = singletEta hd hG hq hs :=
  funext fun g => SingletSpace.ext_ev hs fun I _ τ κ hτ h0 =>
    (h g I τ κ hτ h0).trans (singletEta_ev hd hG hq hs g τ hτ (algebraMap ℂ R κ) (P.parity.commutes κ)).symm

/-- It is enough that the values are theories for complex `κ ≠ 0`. -/
theorem singletSolution_iff_complex (g : SingletSpace q o G P (H + T)) : singletEta hd hG hq hs g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (κ : ℂ), sizes τ o = 1 → κ ≠ 0 → Bulk.Solution (G.matrices q τ) hd
      (matrices_compatible q τ hG) (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ)))
        (g.evNumber τ κ) := by
  constructor
  · intro h I _ τ κ hτ _
    refine Bulk.solve _ hd _ _ _ (Eq.trans (singletEta_ev hd hG hq hs g τ hτ _ (P.parity.commutes κ)).symm ?_)
    rw [h]
    exact Subtype.ext (map_zero _)
  · intro h
    refine SingletSpace.ext_ev hs fun I _ τ κ hτ h0 => ?_
    refine (singletEta_ev hd hG hq hs g τ hτ _ (P.parity.commutes κ)).trans ((h I τ κ hτ h0).zero.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-- **M2 with singlets: theories for all sizes.** `η^o_∞(g) = 0` if and only if the value of `g` is a solution, that is,
defines a theory, for all finite sets of indices with one index of the type `o` and all even `κ`. -/
theorem singletSolution_iff (g : SingletSpace q o G P (H + T)) : singletEta hd hG hq hs g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (κ : R) (hκ : P.parity κ = κ), sizes τ o = 1 →
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
        (g.ev τ κ hκ) := by
  constructor
  · intro h I _ τ κ hκ hτ
    refine Bulk.solve _ hd _ _ _ (Eq.trans (singletEta_ev hd hG hq hs g τ hτ κ hκ).symm ?_)
    rw [h]
    exact Subtype.ext (map_zero _)
  · intro h
    exact (singletSolution_iff_complex hd hG hq hs g).mpr fun I _ τ κ hτ _ => h I τ _ (P.parity.commutes κ) hτ

/-! ## The square of the vector field -/

open OddExtension (base coeff gen)

/-- Maps of the parameters and uniform couplings with singlets, as in `couplings_mapBy`. -/
theorem singletCouplings_mapBy {odd : ι → Bool} {P' : Parameters S} {u : R →ₗ[ℂ] S} {s d : ℕ} {free : ι → Prop}
    (hp : ∀ r, P'.parity (u r) = (-1 : ℂ) ^ s • u (P.parity r)) (hi : (∀ r ∈ P.ideal, u r ∈ P'.ideal) ∨ ∀ i, free i)
    {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ singletCouplings odd q o H P free d) :
    (Coeff.mapBy u).lTensor _ y ∈ singletCouplings odd q o H P' free (d + s) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, t, c, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := hy
    have h8 (c : Coeff A R) (hc : c ∈ Coeff.ideal A P) (hi : ∀ r ∈ P.ideal, u r ∈ P'.ideal) :
        Coeff.mapBy u c ∈ Coeff.ideal A P' := by
      obtain ⟨x, rfl⟩ := hc
      induction x using TensorProduct.inductionOn with
      | tmul f r =>
        rw [LinearMap.lTensor_tmul, Coeff.mapBy_tmul]
        exact Coeff.tmul_mem_ideal P' _ (hi _ r.2)
      | add x x' hx hx' => rw [map_add, map_add]; exact add_mem hx hx'
    have h9 (c : Coeff A R) : Coeff.parity A P' (Coeff.mapBy u c) =
        (-1 : ℂ) ^ s • Coeff.mapBy u (Coeff.parity A P c) := by
      induction c using TensorProduct.inductionOn with
      | tmul f r => rw [Coeff.mapBy_tmul, Coeff.parity_tmul, Coeff.parity_tmul, Coeff.mapBy_tmul, hp, tmul_smul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
    rw [LinearMap.lTensor_tmul]
    refine Submodule.subset_span ⟨L, t + s, _, h0, h1, h2, ?_, fun j hj hj' => ?_, ?_, ?_, ?_, rfl⟩
    · rw [Coeff.atOne_mapBy, h3]
    · rw [Coeff.constant_mapBy, h4 j hj hj', map_zero]
    · rcases hi with hi | hi
      · exact h5.imp_left fun h => h8 c h hi
      · exact .inr fun _ _ _ _ => hi _
    · rw [h9, h6, map_smul, smul_smul, ← pow_add, add_comm]
    · rw [← add_assoc, pow_add, h7, ← pow_add]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

/-- **The coupling `g + θ z`** with a new odd parameter `θ`, for uniform couplings with singlets. -/
def SingletSpace.shift (g : SingletSpace q o G P (H + T)) (z : SingletSpace q o G P (H + T + 1)) :
    SingletSpace q o G P.extend (H + T) :=
  ⟨(g.toSpace.shift z.toSpace).val, by
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · refine singletCouplings_mapBy (s := 0) (fun r => ?_) (.inl fun r hr => ?_) g.2
      · rw [pow_zero, one_smul]
        exact OddExtension.parity_base P.parity r
      · change OddExtension.body P.parity (base P.parity r) ∈ P.ideal
        rwa [OddExtension.body_base]
    · have h := singletCouplings_mapBy (s := 1) (timesTheta_parity P) (.inl fun r _ => timesTheta_mem P r) z.2
      rw [add_assoc] at h
      have h1 : singletCouplings G.odd q o H P.extend (fun _ => False) (H + T + (1 + 1)) =
          singletCouplings G.odd q o H P.extend (fun _ => False) (H + T) := by
        unfold singletCouplings
        rw [show (-1 : ℂ) ^ (H + T + (1 + 1)) = (-1 : ℂ) ^ (H + T) by
          rw [pow_add, one_add_one_eq_two, neg_one_sq, mul_one]]
      rwa [h1] at h⟩

/-- **M2 with singlets: the vector field squares to zero.** The coefficient of `θ` in `η^o_∞(g + θ η^o_∞(g))` is
zero. -/
theorem singletEta_square (g : SingletSpace q o G P (H + T)) : (Coeff.mapBy (coeff P.parity)).lTensor _
    (singletEta hd hG hq hs (g.shift (singletEta hd hG hq hs g))).val = 0 := by
  have h1 : (g.shift (singletEta hd hG hq hs g)).toSpace =
      (g.toSpace.shift (eta hd hG hq g.toSpace)).atOne o := by
    rw [Space.atOne_shift, g.toSpace_atOne]
    rfl
  have h2 : (singletEta hd hG hq hs (g.shift (singletEta hd hG hq hs g))).val =
      mapAtOne o (eta hd hG hq (g.toSpace.shift (eta hd hG hq g.toSpace))).val := by
    change mapAtOne o (eta hd hG hq (g.shift (singletEta hd hG hq hs g)).toSpace).val = _
    rw [h1]
    exact congrArg Subtype.val (atOne_eta o hd hG hq (g.toSpace.shift (eta hd hG hq g.toSpace)))
  rw [h2, ← mapAtOne_mapBy, eta_square, map_zero]

end HTProof.Uniform
end
