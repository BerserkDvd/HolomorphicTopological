module

public import HTProof.Uniform.MesonEta
public import HTProof.Uniform.SuperSinglets

/-!
# Supermatrices and mesons

Layer D, statements M7 and M9 of `SPEC.md`, section 8, together. Let `f` be a type of which there is exactly one index,
and let the types of the indices be divided into even and odd types by `r : B → A` and `ϖ : B → Bool`, such that there
is exactly one type `f'` with `r f' = f`, and it is even (`OneOver`). So the colours are divided into even and odd ones,
and the parity of a flavour is that of the field.

The map `S` of M7, which replaces every word by its supertrace, and the map `Φ` of M9, which cuts the words into mesons,
commute (`superMap_toMesons`). For this the sign of a product of supertraces must not depend on the order of the mesons
(`superSign_same`). So `S` maps the uniform couplings with mesons to those for the blocks (`MesonSpace.super`), and it
commutes with the vector field (`mesonEta_super`). A zero of the vector field gives theories with fundamental fields and
supermatrices of all sizes (`mesonSolution_super`). For `𝔤𝔩(N|M)` a closed index line has the value `ħ (N - M)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## The sign of the supertraces -/

/-- **The sign of a product of supertraces is the same for permutations which are the same up to the stops**, if the
indices of the rows of the stops are even. -/
theorem superSign_same {k : ℕ} (y e : Fin k → ZMod 2) {S : Fin k → Prop} {π π' : Perm (Fin k)}
    (h : SameUpToStops S π π') (he : ∀ s, S s → e s = 0) : superSign y e π' = superSign y e π := by
  have h1 : e ∘ π' = e ∘ π := funext fun s => by
    by_cases hs : S (π s)
    · exact (he _ ((h.stop_iff s).mpr hs)).trans (he _ hs).symm
    · exact congrArg e (h s hs)
  have h2 : keptPairs (· < ·) (e ∘ π) π' = keptPairs (· < ·) (e ∘ π) π := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : S (π u)
    · rw [Function.comp_apply, he _ hu, zero_mul, mul_zero, mul_zero]
    by_cases hv : S (π v)
    · rw [Function.comp_apply (x := v), he _ hv, mul_zero, mul_zero, mul_zero]
    rw [h u hu, h v hv]
  rw [superSign, superSign, h1, superExponent, superExponent, h2]

variable {ι ν A B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {q : Types ι A} {H T d : ℕ} {r : B → A} {ϖ : B → Bool}
  {f : A} {f' : B}

/-! ## The coefficients -/

theorem superCoeff_loop (n : ℕ) : superCoeff R r ϖ (Coeff.loop n) = Coeff.loop n := by
  rw [Coeff.loop, superCoeff_tmul, map_pow, superVariables, MvPolynomial.aeval_X]
  rfl

/-- The map of the variables and the variable `ħ` for couplings with mesons. -/
theorem superCoeff_fold (hf : OneOver r ϖ f f') (c : Coeff A R) :
    superCoeff R r ϖ (Coeff.fold f c) = Coeff.fold f' (superCoeff R r ϖ c) := by
  have h : (superVariables r ϖ).comp (Coeff.folding f) = (Coeff.folding f').comp (superVariables r ϖ) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Coeff.folding, superVariables, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    cases v with
    | none =>
      rw [Option.elim_none, Option.elim_none, map_pow, MvPolynomial.aeval_X, Option.elim_none, Coeff.folding,
        MvPolynomial.aeval_X, Option.elim_none]
    | some a =>
      rw [Option.elim_some, Option.elim_some, map_sum]
      by_cases ha : a = f
      · subst ha
        rw [ite_eq_left rfl, MvPolynomial.aeval_X, Option.elim_none, Finset.sum_eq_single_of_mem f'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf.iff f').mpr rfl⟩) fun β hβ h =>
            absurd ((hf.iff β).mp (Finset.mem_filter.mp hβ).2) h, map_smul, Coeff.folding, MvPolynomial.aeval_X,
          Option.elim_some, ite_eq_left rfl, hf.even]
        simp [parityBit, paritySign]
      · rw [ite_eq_right ha, MvPolynomial.aeval_X, Option.elim_some]
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [map_smul, Coeff.folding, MvPolynomial.aeval_X, Option.elim_some, ite_eq_right fun h => ha ?_]
        rw [← (Finset.mem_filter.mp hβ).2, (hf.iff β).mpr h]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g x =>
    rw [Coeff.specialize_tmul, superCoeff_tmul, superCoeff_tmul, Coeff.specialize_tmul]
    exact congrArg (· ⊗ₜ[ℂ] x) (DFunLike.congr_fun h g)

/-! ## Couplings with mesons -/

section Couplings

variable {odd : ι → Bool} {o : ν → Bool} {q' : Types ν B} (e : SuperNames q r ϖ odd o q') (hf : OneOver r ϖ f f')
include hf

/-- There is one type over `f`. -/
theorem OneOver.sizes_eq : sizes r f = 1 := by
  rw [sizes, Nat.card_congr (Equiv.subtypeEquivRight hf.iff), Nat.card_unique]

omit [Fintype B] in
/-- The rows of a block have the type `f'` if and only if the rows of the field have the type `f`. -/
theorem super_rowsOf (X : TraceWord q H) (p : Typed r (q.src ∘ X.label)) :
    rowsOf q' f' (X.super e p).label = rowsOf q f X.label := funext fun s => propext (by
  change q'.src (e.name _) = f' ↔ q.src (X.label s) = f
  rw [e.src_eq, ← hf.iff]
  exact iff_of_eq (congrArg (· = f) (p.2 s)))

/-- The words in the blocks of a product of mesons are the mesons of the words in the blocks. -/
theorem TraceWord.super_cut (X : TraceWord q H) (p : Typed r (q.src ∘ X.label)) :
    (X.cut f).super e p = (X.super e p).cut f' := by
  have h1 {l l' : Fin X.len → ν} {σ σ' : Perm (Fin X.len)} (hl : l = l') (hσ : σ = σ') (c : q'.Closed l σ)
      (c' : q'.Closed l' σ') : (⟨⟨X.len, X.pos, l, X.jet⟩, σ, c⟩ : TraceWord q' H) =
        ⟨⟨X.len, X.pos, l', X.jet⟩, σ', c'⟩ := by
    subst hl hσ
    rfl
  refine h1 (congrArg (e.name ∘ ·) (entries_same hf.sizes_eq X.closed same_cut p)) ?_ _ _
  exact congrArg (fun S => Strings.cut S X.next) (super_rowsOf e hf X p).symm

/-- **The maps `S` and `Φ` commute**: the supertrace of a word is cut into mesons as the word. -/
theorem superMap_toMesons {P : Parameters R} {free : ι → Prop} {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ couplings odd q H P free d) : superMap R e (toMesons q f y) = toMesons q' f' (superMap R e y) := by
  obtain ⟨F, -, rfl⟩ := mem_couplings_iff.mp hy
  rw [F.toMesons_sum, ← (F.cut f).sum_super e, ← F.sum_super e, (F.super e).toMesons_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let X := F.word x.1
  let p : Typed r (q.src ∘ X.label) := x.2
  change ((X.cut f).super e p).class' o ⊗ₜ[ℂ] (traceSign ϖ odd (X.cut f).next (entries (X.cut f).closed p) •
    superCoeff R r ϖ (Coeff.loop (X.flavourWords f - 1) * Coeff.fold f (F.coeff x.1))) =
      ((X.super e p).cut f').class' o ⊗ₜ[ℂ] (Coeff.loop ((X.super e p).flavourWords f' - 1) *
        Coeff.fold f' (traceSign ϖ odd X.next (entries X.closed p) • superCoeff R r ϖ (F.coeff x.1)))
  have h1 : (X.super e p).flavourWords f' = X.flavourWords f :=
    congrArg (fun S => withStop S X.next) (super_rowsOf e hf X p)
  have h2 : traceSign ϖ odd (X.cut f).next (entries (X.cut f).closed p) =
      traceSign ϖ odd X.next (entries X.closed p) := by
    refine superSign_same _ _ (S := rowsOf q f X.label) same_cut fun s hs => ?_
    have h3 : p.1 s = f' := (hf.iff _).mp ((p.2 s).trans hs)
    change parityBit (ϖ (p.1 s)) = 0
    rw [h3, hf.even]
    rfl
  rw [X.super_cut e hf p, h1, h2, map_smul, map_mul, superCoeff_loop, superCoeff_fold hf, mul_smul_comm]

variable {P : Parameters R} {free : ι → Prop} {free' : ν → Prop}
  (hfree : ∀ x : Entry q r, free x.1.1 → free' (e.name x))
include hfree

/-- **`S` maps uniform couplings with mesons to uniform couplings with mesons.** -/
theorem superMap_mesons {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ mesonCouplings odd q f H P free d) :
    superMap R e y ∈ mesonCouplings o q' f' H P free' d := by
  obtain ⟨x, hx, rfl⟩ := exists_lift hy
  rw [superMap_toMesons e hf hx]
  exact toMesons_mem (superMap_mem e hfree hx)

end Couplings

variable {G : PairingData ι H T} {P : Parameters R} (hf : OneOver r ϖ f f')

/-- **The uniform coupling `S(g)`** with mesons for the theory of the blocks, for a uniform coupling `g` with mesons. -/
def MesonSpace.super (g : MesonSpace q f G P d) : MesonSpace (superTypes q r) f' (G.supermatrices q r ϖ) P d :=
  ⟨superMap R (SuperNames.self ϖ G) g.val, superMap_mesons _ hf (fun _ h => h) g.2⟩

/-- The maps `S` and `Φ` on the uniform couplings of the bulk. -/
theorem Space.mesons_super (g : Space q G P d) : (g.mesons f).super hf = (g.super r ϖ).mesons f' :=
  Subtype.ext (superMap_toMesons _ hf g.2)

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- **M7 and M9: the vector field for supermatrices and mesons.** The vector field `η^f_∞` of the theory of the blocks
at `S(g)` is `S(η^f_∞(g))`. -/
theorem mesonEta_super (g : MesonSpace q f G P (H + T)) :
    mesonEta hd (super_compatible ϖ hG) (super_opposite ϖ) (g.super hf) = (mesonEta hd hG hq g).super hf := by
  rw [← g.lift_mesons, Space.mesons_super, mesonEta_mesons, eta_super r ϖ hd hG hq, mesonEta_mesons,
    Space.mesons_super]

/-- **M7 and M9: theories with fundamental fields and supermatrices of all sizes.** Let `g` be a uniform coupling with
mesons and `η^f_∞(g) = 0`. Then the values of `S(g)` are theories for all finite sets of indices with one index of the
type of the flavours, whose other types are even or odd, and for all even `ħ`. -/
theorem mesonSolution_super {g : MesonSpace q f G P (H + T)} (h : mesonEta hd hG hq g = 0) {I : Type} [Fintype I]
    (τ : I → B) (hτ : sizes τ f' = 1) (ħ : R) (he : P.parity ħ = ħ) :
    Bulk.Solution ((G.supermatrices q r ϖ).matrices (superTypes q r) τ) hd
      (matrices_compatible (superTypes q r) τ (super_compatible ϖ hG)) (P.atLoop ħ he) ((g.super hf).ev τ ħ he) := by
  refine (mesonSolution_iff hd (super_compatible ϖ hG) (super_opposite ϖ) _).mp ?_ I τ ħ he hτ
  rw [mesonEta_super hf hd hG hq, h]
  exact Subtype.ext (map_zero _)

end HTProof.Uniform
end
