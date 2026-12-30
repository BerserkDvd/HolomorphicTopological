module

public import HTProof.Uniform.SingletEta
public import HTProof.Uniform.SuperEta

/-!
# Supermatrices and fields without indices

Layer D, statements M7 and M8 of `SPEC.md`, section 8, together. Let `o` be the type of the fields without indices, and
let the types of the indices be divided into even and odd types by `r : B → A` and `ϖ : B → Bool`, such that there is
exactly one type `o'` with `r o' = o`, and it is even (`OneOver`). Then a singlet has only one block, which is again a
singlet. The map `S` of M7, which replaces every word by its supertrace, maps the uniform couplings with singlets to
those for the blocks (`SingletSpace.super`), and it commutes with the vector field at `ν_o = 1` (`singletEta_super`).
So a zero of this vector field gives theories with singlets and supermatrices of all sizes (`singletSolution_super`).
For `𝔤𝔩(N|M)` a closed index line has the value `κ² (N - M)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {q : Types ι A} {H T d : ℕ} {r : B → A} {ϖ : B → Bool}
  {o : A} {o' : B}

variable (r ϖ o o') in
/-- **The type `o` is not divided**: there is exactly one type `o'` with `r o' = o`, and it is even. -/
structure OneOver : Prop where
  /-- The type `o'` is the only one over `o`. -/
  iff : ∀ β, r β = o ↔ β = o'
  /-- The type `o'` is even. -/
  even : ϖ o' = false

omit [Fintype B] in
/-- To every division of the types one can add one type `none` for the singlets. For `𝔤𝔩(N|M)` with singlets `A` has the
elements `none` and `some ()`, and `B` has `none`, `some false` and `some true`. -/
theorem oneOver_none (r : B → A) (ϖ : B → Bool) : OneOver (Option.map r) (fun β => β.elim false ϖ) none none :=
  ⟨fun β => by cases β <;> simp, rfl⟩

/-! ## The coefficients -/

/-- The map of the variables and the value at `ν_o = 1`. -/
theorem superCoeff_atOne (ho : OneOver r ϖ o o') (c : Coeff A R) :
    Coeff.atOne o' (superCoeff R r ϖ c) = superCoeff R r ϖ (Coeff.atOne o c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f x =>
    rw [superCoeff_tmul, Coeff.atOne_tmul, Coeff.atOne_tmul, superCoeff_tmul]
    refine congrArg (· ⊗ₜ[ℂ] x) ?_
    have h : (MvPolynomial.aeval fun v : Option B => if v = some o' then (1 : MvPolynomial (Option B) ℂ)
        else MvPolynomial.X v).comp (superVariables r ϖ) = (superVariables r ϖ).comp
          (MvPolynomial.aeval fun v => if v = some o then 1 else MvPolynomial.X v) := by
      refine MvPolynomial.algHom_ext fun v => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, superVariables, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases v with
      | none =>
        rw [ite_eq_right (by simp), MvPolynomial.aeval_X, Option.elim_none, MvPolynomial.aeval_X,
          ite_eq_right (by simp)]
      | some a =>
        rw [Option.elim_some, map_sum]
        by_cases ha : a = o
        · subst ha
          rw [ite_eq_left rfl, map_one, Finset.sum_eq_single_of_mem o' (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (ho.iff o').mpr rfl⟩)
              fun β hβ h => absurd ((ho.iff β).mp (Finset.mem_filter.mp hβ).2) h, map_smul, MvPolynomial.aeval_X,
            ite_eq_left rfl, ho.even]
          simp [parityBit, paritySign]
        · rw [ite_eq_right fun h => ha (Option.some_injective _ h), MvPolynomial.aeval_X, Option.elim_some]
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [map_smul, MvPolynomial.aeval_X, ite_eq_right fun h => ha ?_]
          rw [← (Finset.mem_filter.mp hβ).2, (ho.iff β).mpr (Option.some_injective _ h)]
    exact DFunLike.congr_fun h f

/-- The map of the variables does not change the constant term. -/
theorem superCoeff_constant (c : Coeff A R) : Coeff.constant (superCoeff R r ϖ c) = Coeff.constant c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f x =>
    rw [superCoeff_tmul, Coeff.constant_tmul, Coeff.constant_tmul]
    refine congrArg (· • x) ?_
    have h : (MvPolynomial.aeval fun _ : Option B => (0 : ℂ)).comp (superVariables r ϖ) =
        (MvPolynomial.aeval fun _ => (0 : ℂ) : MvPolynomial (Option A) ℂ →ₐ[ℂ] ℂ) := by
      refine MvPolynomial.algHom_ext fun v => ?_
      rw [AlgHom.comp_apply, superVariables, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases v with
      | none => rw [Option.elim_none, MvPolynomial.aeval_X]
      | some a =>
        rw [Option.elim_some, map_sum]
        exact Finset.sum_eq_zero fun β _ => by rw [map_smul, MvPolynomial.aeval_X, smul_zero]
    exact DFunLike.congr_fun h f

/-! ## Couplings with singlets -/

section Couplings

variable {odd : ι → Bool} {o₁ : ν → Bool} {q' : Types ν B} (e : SuperNames q r ϖ odd o₁ q') (ho : OneOver r ϖ o o')
include ho

omit [Fintype B] in
/-- The blocks of the singlets are the singlets among the blocks. -/
theorem super_src (X : TraceWord q H) (p : Typed r (q.src ∘ X.label)) (s : Fin X.len) :
    q'.src ((X.super e p).label s) = o' ↔ q.src (X.label s) = o := by
  rw [← ho.iff]
  exact iff_of_eq (congrArg (· = o) ((congrArg r (e.src_eq _)).trans (p.2 s)))

/-- For a family of words with singlets the words in the blocks are again words with singlets. -/
theorem TraceFamily.Singlet.super {f : TraceFamily q H (Coeff A R)} (hf : f.Singlet o) :
    (f.super e).Singlet o' := fun x => by
  obtain ⟨h1, h2, h3⟩ := hf x.1
  have h4 : ((f.super e).word x).exponent o' = (f.word x.1).exponent o := by
    refine congrArg (fun n => 2 * Strings.cycleCount (f.word x.1).next - n) (congrArg Finset.card ?_)
    exact Finset.filter_congr fun s _ => super_src e ho (f.word x.1) x.2 s
  refine ⟨fun s hs => h1 s ((super_src e ho (f.word x.1) x.2 s).mp hs), h4 ▸ h2, fun h => ?_⟩
  change Coeff.constant (Coeff.atOne o' (_ • superCoeff R r ϖ (f.coeff x.1))) = 0
  rw [map_smul, map_smul, superCoeff_atOne ho, superCoeff_constant, h3 (h4 ▸ h), smul_zero]

variable {P : Parameters R} {free : ι → Prop} {free' : ν → Prop}
  (hfree : ∀ x : Entry q r, free x.1.1 → free' (e.name x))
include hfree

/-- **`S` maps uniform couplings with singlets to uniform couplings with singlets.** -/
theorem superMap_singlets {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ singletCouplings odd q o H P free d) :
    superMap R e y ∈ singletCouplings o₁ q' o' H P free' d := by
  obtain ⟨f, h1, h2, h3, rfl⟩ := mem_singletCouplings_iff.mp hy
  refine mem_singletCouplings_iff.mpr ⟨f.super e, h1.super e hfree, h2.super e ho, fun x => ?_, f.sum_super e⟩
  change Coeff.atOne o' (_ • superCoeff R r ϖ (f.coeff x.1)) = _ • superCoeff R r ϖ (f.coeff x.1)
  rw [map_smul, superCoeff_atOne ho, h3]

omit hfree in
/-- The map `S` commutes with the value at `ν_o = 1`. -/
theorem mapAtOne_superMap (y : Classes odd H ⊗[ℂ] Coeff A R) :
    mapAtOne o' (superMap R e y) = superMap R e (mapAtOne o y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c => exact congrArg (superClass H e x ⊗ₜ[ℂ] ·) (superCoeff_atOne ho c)

end Couplings

variable {G : PairingData ι H T} {P : Parameters R} (ho : OneOver r ϖ o o')

omit [Fintype B] in
include ho in
/-- A block is a singlet if and only if the field is one. -/
theorem super_singletType (hs : SingletType q o) : SingletType (superTypes q r) o' := fun x => by
  change x.1.2.1 = o' ↔ x.1.2.2 = o'
  rw [← ho.iff, ← ho.iff, x.2.1, x.2.2]
  exact hs x.1.1

/-- **The uniform coupling `S(g)`** with singlets for the theory of the blocks, for a uniform coupling `g` with
singlets. -/
def SingletSpace.super (g : SingletSpace q o G P d) : SingletSpace (superTypes q r) o' (G.supermatrices q r ϖ) P d :=
  ⟨superMap R (SuperNames.self ϖ G) g.val, superMap_singlets _ ho (fun _ h => h) g.2⟩

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (hs : SingletType q o)

/-- **M7 and M8: the vector field for supermatrices and singlets.** The vector field `η^o_∞` of the theory of the blocks
at `S(g)` is `S(η^o_∞(g))`. -/
theorem singletEta_super (g : SingletSpace q o G P (H + T)) :
    singletEta hd (super_compatible ϖ hG) (super_opposite ϖ) (super_singletType ho hs) (g.super ho) =
      (singletEta hd hG hq hs g).super ho := by
  refine Subtype.ext ?_
  have h : (eta hd (super_compatible ϖ hG) (super_opposite ϖ) (g.super ho).toSpace).val =
      superMap R (SuperNames.self ϖ G) (eta hd hG hq g.toSpace).val :=
    congrArg Subtype.val (eta_super r ϖ hd hG hq g.toSpace)
  exact (congrArg (mapAtOne o') h).trans (mapAtOne_superMap _ ho _)

/-- **M7 and M8: theories with singlets and supermatrices of all sizes.** Let `g` be a uniform coupling with singlets
and `η^o_∞(g) = 0`. Then the values of `S(g)` are theories for all finite sets of indices with one index of the type of
the singlets, whose other types are even or odd, and for all even `κ`. -/
theorem singletSolution_super {g : SingletSpace q o G P (H + T)} (h : singletEta hd hG hq hs g = 0) {I : Type}
    [Fintype I] (τ : I → B) (hτ : sizes τ o' = 1) (κ : R) (hκ : P.parity κ = κ) :
    Bulk.Solution ((G.supermatrices q r ϖ).matrices (superTypes q r) τ) hd
      (matrices_compatible (superTypes q r) τ (super_compatible ϖ hG)) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
        ((g.super ho).ev τ κ hκ) := by
  refine (singletSolution_iff hd (super_compatible ϖ hG) (super_opposite ϖ) (super_singletType ho hs) _).mp ?_ I τ κ hκ
    hτ
  rw [singletEta_super ho hd hG hq hs, h]
  exact Subtype.ext (map_zero _)

end HTProof.Uniform
end
