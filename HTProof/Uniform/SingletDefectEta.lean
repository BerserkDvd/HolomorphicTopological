module

public import HTProof.Uniform.DefectOrdered
public import HTProof.Uniform.DefectSquare
public import HTProof.Uniform.SingletDefectBracket
public import HTProof.Uniform.SingletEta

/-!
# The vector field on the coupling of a defect with fields without indices

Layer D, for statements M6 and M8 of `SPEC.md`, section 8. Let `o` be the type of the fields without indices, in the
bulk and on the defect. The uniform couplings on the defect with singlets are the space
`SingletDefectSpace q q' o G A P`. As in D12 the terms with only letters of the bulk fields can have arbitrary
coefficients. An example is the source of a singlet of the bulk (`SingletDefectSource.lean`). For a finite set of
indices with one index of the type `o` and an even `κ` the value `δ.ev τ κ hκ` is a coupling on the defect of the
theory of the matrix entries for the loop parameter `κ²`. The vector field `singletDefectEta g δ` is `η_(Y,∞)(g, δ)`
at `ν_o = 1`.

* `singletDefectEta_eq`, `singletDefectEta_eq_ordered`: the sum over the graphs for every presentation of `g` and `δ` by
  words, over all orders of the vertices or in the order of section 7.
* `singletDefectEta_ev`, `singletDefectEta_unique`: the values for all finite sets of indices with one index of the type
  `o` and all even `κ`, and the uniqueness of the map with these values.
* `singletDefectSolution_iff`: both vector fields are zero at `(g, δ)` if and only if the values of `g` and `δ` define a
  theory with a defect for all these sets of indices and all even `κ`.
* `singletDefectEta_square`: the vector field on pairs squares to zero.
* `SingletDefectSpace.ext_ev`: the values determine `δ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι ι' C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types ι' C} {R : Type} [Ring R] [Algebra ℂ R] {o : C}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t} {P : Parameters R}

/-! ## Families of words -/

section Family

variable {f : TraceFamily q (h+r) (Coeff C R)} {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}

section Values

variable {τ : I → C} [Fintype I] (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o)
  (hs' : SingletType q' o) (hτ : sizes τ o = 1) (hf : f.Singlet o) (hf' : f'.Singlet o)
include hq hq' hs hs' hτ hf hf'

/-- The values of the sum over the graphs with vertices of both kinds. -/
theorem TraceFamily.singletValue_mixedEta (P : Parameters R) (κ : Subalgebra.center ℂ R) (hc : 0 < r+s) (N : ℕ) :
    singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) κ (sizes τ)
      (f.mixedEta G A f' N) = ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e,
        Finite.etaTuple (n := k + 1) (G := G.matrices q τ) (A := A.matrices q' τ) ((κ : R) ^ 2)
          (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
            (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) (masterOrientation h t r s) hc e := by
  rw [TraceFamily.mixedEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) (Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
    (sum_jointIndex (τ := τ) (G := G) (A := A) P _).symm)
  refine Eq.trans (map_sum _ _ _) (Eq.trans ?_ (Finset.sum_congr rfl fun y _ =>
    etaTuple_joint_of P _ _ _ hc u y).symm)
  have h1 := jointTraces_singlet hf hf'
  have h2 (v) : Sum.elim (f.singletCoeff o κ (sizes τ)) (f'.singletCoeff o κ (sizes τ)) (u v) =
      singletWeight κ (sizes τ) o (((jointTraces f f').word (u v)).exponent o) ((jointTraces f f').coeff (u v)) := by
    rcases u v with i | i
    · rfl
    · change singletWeight κ (sizes τ) o _ (f'.coeff i) =
        singletWeight κ (sizes τ) o ((defectTrace (f'.word i)).exponent o) (f'.coeff i)
      rw [defectTrace_exponent]
  simp only [h2]
  exact Eq.trans (Finset.sum_congr rfl fun p _ => (singletValue_defectTerm hq hq' hs hs' hτ κ (marked u)
    ((jointTraces f f').word ∘ u) ((jointTraces f f').parity ∘ u) ((jointTraces f f').coeff ∘ u) (fun v => (h1 (u v)).1)
      (fun v => (h1 (u v)).2) p).symm) Finset.sum_comm

/-- **The values of the vector field** for families of products of words with singlets. -/
theorem TraceFamily.singletValue_defectEta (P : Parameters R) (κ : Subalgebra.center ℂ R) (hd : 0 < h+t)
    (hc : 0 < r+s) (N : ℕ) :
    singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) κ (sizes τ)
      (f.defectEta G A f' N) = Finite.eta (G := G.matrices q τ) (A := A.matrices q' τ) ((κ : R) ^ 2)
        (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
          (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) hd hc N := by
  rw [TraceFamily.defectEta, map_add, map_smul, TraceFamily.singletValue_mixedEta hq hq' hs hs' hτ hf hf' P κ hc,
    f'.singletValue_eta (loopSign (h+t)) (Names.defect G A) (Names.defect_respects G A) (opposite_theory hq')
      (singletType_defect hs hs') hτ κ hd hf' N]
  rfl

end Values

/-! ### The coefficients at `ν_o = 1` -/

/-- For the contribution of a matching at `ν_o = 1` only the coefficients at `ν_o = 1` matter. -/
theorem atOne_defectTerm {n : ℕ} (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r))
    (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) :
    mapAtOne o (defectTerm G A D x u (Coeff.atOne o ∘ c) p) = mapAtOne o (defectTerm G A D x u c p) := by
  unfold defectTerm
  dsimp only
  split_ifs
  · rw [map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul, map_mul, collect_map, collect_map]
    exact congrArg (fun c => _ • (_ ⊗ₜ[ℂ] (_ * collect _ _ c _))) (funext fun v => Coeff.atOne_atOne o (c v))
  · rfl

theorem TraceFamily.atOne_defectEta (f : TraceFamily q (h+r) (Coeff C R))
    (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (N : ℕ) :
    mapAtOne o ((f.map (Coeff.atOne o)).defectEta G A (f'.map (Coeff.atOne o)) N) =
      mapAtOne o (f.defectEta G A f' N) := by
  rw [TraceFamily.defectEta, TraceFamily.defectEta, map_add, map_add, map_smul, map_smul]
  refine congrArg₂ (· + ·) (f'.specialize_eta (Coeff.oneAt_oneAt o) _ N) (congrArg (_ • ·) ?_)
  rw [TraceFamily.mixedEta, TraceFamily.mixedEta, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, map_sum, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => Eq.trans ?_ (atOne_defectTerm (marked e) ((jointTraces f f').word ∘ e)
    ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p)
  refine congrArg (fun c => mapAtOne o (defectTerm G A (marked e) ((jointTraces f f').word ∘ e)
    ((jointTraces f f').parity ∘ e) c p)) (funext fun v => ?_)
  change Sum.elim (Coeff.atOne o ∘ f.coeff) (Coeff.atOne o ∘ f'.coeff) (e v) =
    Coeff.atOne o (Sum.elim f.coeff f'.coeff (e v))
  rcases e v with i | i <;> rfl

/-- **The vector field at `ν_o = 1` is a uniform coupling with singlets** on the defect. -/
theorem TraceFamily.Good.singlet_defectEta_mem (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (h1 : f.Singlet o)
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (h1' : f'.Singlet o)
    (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o) (hs' : SingletType q' o) (hd : 0 < h+t) (N : ℕ) :
    mapAtOne o (f.defectEta G A f' N) ∈
      singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P (fun _ => False) (h+t+1) := by
  rw [TraceFamily.defectEta, map_add, map_smul, TraceFamily.mixedEta, map_sum]
  refine add_mem (h1'.eta_mem (singletType_defect hs hs') hf' hd (opposite_theory hq') (fun i j hij hi => hij ?_)
    (loopSign (h+t)) N) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_))
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp hi
    rcases j with j | j <;> rfl
  · rw [map_smul, map_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
    obtain ⟨h2, h3, h4⟩ := hf.joint hf' e
    have h5 := jointTraces_singlet h1 h1'
    rw [map_sum]
    exact Submodule.sum_mem _ fun p _ => atOne_defectTerm_mem hq hq' hs hs' hd _ _ _ _ h2 h3 h4
      (fun v => (h5 (e v)).1) (fun v => (h5 (e v)).2) p

end Family

/-! ## Uniform couplings on the defect with singlets -/

variable (q q' o G A P) in
/-- **The uniform couplings on the defect with fields without indices.** They have the parity `h + t`. The products of
words with only letters of the bulk fields can have arbitrary coefficients, as in D12. If there is only one word, a
singlet, its coefficient has no constant term. -/
abbrev SingletDefectSpace :=
  ↥(singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P (fun l => l.isLeft = true) (h+t))

namespace SingletDefectSpace

variable (δ : SingletDefectSpace q q' o G A P)

/-- A uniform coupling with singlets on the defect as a uniform coupling on the defect. -/
def toSpace : DefectSpace q q' G A P := ⟨δ.val, singletCouplings_le δ.2⟩

/-- A uniform coupling with singlets on the defect is the sum of a family of products of words, in which every singlet
is a word of its own. -/
theorem exists_family : ∃ f : TraceFamily (defectTypes q q' r) h (Coeff C R),
    f.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t) ∧ f.Singlet o ∧
      (∀ i, Coeff.atOne o (f.coeff i) = f.coeff i) ∧ f.sum (theory G.odd A r).odd = δ.val :=
  mem_singletCouplings_iff.mp δ.2

end SingletDefectSpace

/-- The coefficients of the couplings with singlets do not contain `ν_o`. -/
theorem singletCouplings_atOne {ι A R : Type} [Ring R] [Algebra ℂ R] {odd : ι → Bool} {q : Types ι A} {o : A} {H d : ℕ}
    {P : Parameters R} {free : ι → Prop} {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ singletCouplings odd q o H P free d) : mapAtOne o y = y := by
  obtain ⟨f, -, -, h1, rfl⟩ := mem_singletCouplings_iff.mp hy
  rw [← f.sum_map (Coeff.atOne o).toLinearMap]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ[ℂ] ·) (h1 i)

/-- The words in the entries of the matrices for a presentation of a uniform coupling on the defect are a presentation
of its value. -/
theorem TraceFamily.Good.singlet_presents {f : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf : f.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (τ : I → C) [Fintype I] {κ : R}
    (hκ : P.parity κ = κ) : Presents (G.matrices q τ) (A.matrices q' τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
      (f.expandWith (Names.defect G A) (f.singletCoeff o (P.evenCentral κ hκ) (sizes τ)))
        (singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.evenCentral κ hκ)
          (sizes τ) (f.sum (theory G.odd A r).odd)) := by
  obtain ⟨h1, h2⟩ := hf.expand_singlet (o := o) (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
    (sizes τ) hκ (P.parity_sq hκ)
  refine ⟨h1, fun i => (h2 i).imp_right fun h3 s => ?_, (f.singletValue_sum _ _ _ _).symm⟩
  obtain ⟨⟨⟨l, p, p'⟩, h4⟩, h5, h6⟩ := h3 s
  rw [h6]
  obtain ⟨j, rfl⟩ := Sum.isLeft_iff.mp h5
  rfl

/-- **The value of a uniform coupling with singlets on the defect** for the finite set `I` of indices with the types `τ`
and an even `κ`. It is a coupling on the defect of the theory of the matrix entries for the loop parameter `κ²`. -/
def SingletDefectSpace.ev (δ : SingletDefectSpace q q' o G A P) (τ : I → C) [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ)) :=
  ⟨singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.evenCentral κ hκ) (sizes τ)
    δ.val, by
      obtain ⟨f, hf, -, -, hf'⟩ := δ.exists_family
      exact ⟨_, hf' ▸ hf.singlet_presents τ hκ⟩⟩

/-- Every presentation of a uniform coupling on the defect gives a presentation of its value. -/
theorem SingletDefectSpace.presents_ev (δ : SingletDefectSpace q q' o G A P)
    {f : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf : f.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (hδ : f.sum (theory G.odd A r).odd = δ.val)
    (τ : I → C) [Fintype I] {κ : R} (hκ : P.parity κ = κ) :
    Presents (G.matrices q τ) (A.matrices q' τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
      (f.expandWith (Names.defect G A) (f.singletCoeff o (P.evenCentral κ hκ) (sizes τ))) (δ.ev τ κ hκ).val := by
  change Presents _ _ _ _ (singletValue o _ _ _ _ δ.val)
  rw [← hδ]
  exact hf.singlet_presents τ hκ

/-- The value for a complex number `κ`. -/
abbrev SingletDefectSpace.evNumber (δ : SingletDefectSpace q q' o G A P) (τ : I → C) [Fintype I] (κ : ℂ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq
      (P.parity.commutes κ))) := δ.ev τ (algebraMap ℂ R κ) (P.parity.commutes κ)

/-- The value of an interaction with singlets on the defect with coefficients in the ideal. -/
def SingletSpace.evDefect {d : ℕ} (z : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P d) (τ : I → C)
    [Fintype I] (κ : R) (hκ : P.parity κ = κ) :
    (theory (G.matrices q τ).odd (A.matrices q' τ) r).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) d :=
  ⟨singletValue o _ (Names.defect G A) (P.evenCentral κ hκ) (sizes τ) z.val,
    singletValue_mem _ (Names.defect G A) (singletCouplings_le z.2) _ hκ⟩

section Faithful

variable (hs : SingletType q o) (hs' : SingletType q' o)
include hs hs'

/-- **M5 with singlets on the defect: the values determine a uniform coupling.** It is enough to know them for complex
`κ ≠ 0` and for the finite sets of indices with one index of the type `o`. -/
theorem SingletDefectSpace.ext_ev {δ δ' : SingletDefectSpace q q' o G A P}
    (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ), sizes τ o = 1 → κ ≠ 0 → δ.evNumber τ κ = δ'.evNumber τ κ) :
    δ = δ' := by
  refine Subtype.ext (sub_eq_zero.mp (singlet_eq_zero_of_values (sub_mem δ.2 δ'.2) (singletType_defect hs hs')
    fun I _ τ hτ => ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ κ hτ h0)

/-- The values determine an interaction with singlets on the defect with coefficients in the ideal. -/
theorem SingletSpace.ext_evDefect {d : ℕ} {z z' : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P d}
    (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ), sizes τ o = 1 → κ ≠ 0 →
      z.evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ) = z'.evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ)) :
    z = z' := by
  refine Subtype.ext (sub_eq_zero.mp (singlet_eq_zero_of_values (sub_mem z.2 z'.2) (singletType_defect hs hs')
    fun I _ τ hτ => ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun κ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ κ hτ h0)

end Faithful

/-! ## The vector field -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)
  (hs : SingletType q o) (hs' : SingletType q' o)

/-- The words in the entries of the matrices for a presentation of a uniform coupling of the bulk are a presentation of
its value. -/
def TraceFamily.Good.singlet_presentation {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (τ : I → C) [Fintype I] {κ : R} (hκ : P.parity κ = κ)
    (g : (G.matrices q τ).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (h+r+(t+s)))
    (hg : g.val = singletValue o (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) (sizes τ) (f.sum G.odd)) :
    Defect.Presentation (G.matrices q τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (h+r+(t+s)) g :=
  Family.presentation (hf.expand_singlet (o := o) (G.matrices q τ) (Names.self G) (sizes τ) hκ (P.parity_sq hκ)).1
    (fun i => ((hf.expand_singlet (o := o) (G.matrices q τ) (Names.self G) (sizes τ) hκ (P.parity_sq hκ)).2
      i).resolve_right fun h1 => (h1 ⟨0, ((f.expandWith (Names.self G) _).word i).pos⟩).elim fun _ h2 => h2.1)
        ((f.singletValue_sum _ _ _ _).symm.trans hg.symm)

include hA hq hq' hs hs' in
/-- The values of the sums over the graphs for presentations by words with singlets. -/
theorem TraceFamily.Good.singlet_defectEta_value {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (h1 : f.Singlet o)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (h1' : f'.Singlet o) (τ : I → C)
    [Fintype I] (hτ : sizes τ o = 1) {κ : R} (hκ : P.parity κ = κ) {N : ℕ} (hN : f.vertexBound P ≤ N)
    (g : (G.matrices q τ).SpaceAt (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (h+r+(t+s)))
    (hg : g.val = singletValue o (G.matrices q τ) (Names.self G) (P.evenCentral κ hκ) (sizes τ) (f.sum G.odd))
    (δ : FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop (κ ^ 2) (P.parity_sq hκ)))
    (hδ : δ.val = singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
      (P.evenCentral κ hκ) (sizes τ) (f'.sum (theory G.odd A r).odd)) :
    singletValue o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.evenCentral κ hκ) (sizes τ)
      (f.defectEta G A f' N) = (FiniteCoupling.eta hd hc g δ).val := by
  rw [TraceFamily.singletValue_defectEta hq hq' hs hs' hτ h1 h1' P (P.evenCentral κ hκ) hd hc]
  exact (FiniteCoupling.eta_eq (matrices_compatible q' τ hA) hd hc (hf.singlet_presentation τ hκ g hg)
    (hδ ▸ hf'.singlet_presents τ hκ) (le_trans (f.vertexBound_expand τ (Names.self G)) hN)).symm

/-- **The vector field `η^o_(Y,∞)`** on the uniform couplings with singlets on the defect: the value of `η_(Y,∞)` at
`ν_o = 1`. -/
def singletDefectEta (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) :
    SingletSpace (defectTypes q q' r) o (theory G.odd A r) P (h+t+1) :=
  ⟨mapAtOne o (defectEta hd hc hA hq hq' g.toSpace δ.toSpace).val, by
    obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
    obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
    rw [defectEta_eq hd hc hA hq hq' g.toSpace δ.toSpace hf hg hf' hδ le_rfl]
    exact hf.singlet_defectEta_mem h1 hf' h1' hq hq' hs hs' hd _⟩

/-- **M6 with singlets: the sum over the graphs.** For every presentation of `g` and `δ` by products of closed words
with coefficients the vector field is the sum over the graphs of section 7, with the weights of the surfaces at
`ν_o = 1`. -/
theorem singletDefectEta_eq (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P)
    {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
    (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    (singletDefectEta hd hc hA hq hq' hs hs' g δ).val = mapAtOne o (f.defectEta G A f' N) :=
  congrArg (mapAtOne o) (defectEta_eq hd hc hA hq hq' g.toSpace δ.toSpace hf hg hf' hδ hN)

include hc in
/-- **M6 with singlets: the vector field on the defect as in section 7**: first the vertices in the bulk, then those
on the defect, with the factor `1/(a! b!)`, see `DefectOrdered.lean`. -/
theorem singletDefectEta_eq_ordered (hG : G.fields.Compatible) (g : SingletSpace q o G P (h+r+(t+s)))
    (δ : SingletDefectSpace q q' o G A P) {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    (singletDefectEta hd hc hA hq hq' hs hs' g δ).val = mapAtOne o (f'.eta (theory G.odd A r) (loopSign (h+t)) N +
      (-1 : ℂ) ^ (h+t) • ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N,
        ((Nat.factorial (b + 1) : ℂ) * Nat.factorial (a + 1))⁻¹ • ∑ x : Fin (b + 1) → f.Index,
          ∑ y : Fin (a + 1) → f'.Index,
            tupleTerm G A f f' (n := b + 1 + a) (Fin.append (n := a + 1) (Sum.inl ∘ x) (Sum.inr ∘ y))) :=
  congrArg (mapAtOne o) (defectEta_eq_ordered hf hf' hd hc hG hA hq hq' g.toSpace δ.toSpace hg hδ hN)

/-- **M6 with singlets: the values.** For every finite set of indices with one index of the type `o` and every even
`κ` the value of `η^o_(Y,∞)(g, δ)` is the vector field on the coupling of the defect for the values of `g` and `δ` in
the theory of the matrix entries, for the loop parameter `κ²`. -/
theorem singletDefectEta_ev (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) (τ : I → C)
    [Fintype I] (hτ : sizes τ o = 1) (κ : R) (hκ : P.parity κ = κ) :
    (singletDefectEta hd hc hA hq hq' hs hs' g δ).evDefect τ κ hκ =
      Defect.defectEta (G.matrices q τ) (A.matrices q' τ) hd hc (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ)
        (δ.ev τ κ hκ) := by
  obtain ⟨f, hf, h1, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', h1', -, hδ⟩ := δ.exists_family
  refine Subtype.ext ?_
  change singletValue o _ _ _ _ (singletDefectEta hd hc hA hq hq' hs hs' g δ).val = _
  rw [singletDefectEta_eq hd hc hA hq hq' hs hs' g δ hf hg hf' hδ le_rfl, singletValue_atOne]
  exact hf.singlet_defectEta_value hd hc hA hq hq' hs hs' h1 hf' h1' τ hτ hκ le_rfl (g.ev τ κ hκ) (congrArg _ hg.symm)
    (δ.ev τ κ hκ) (congrArg _ hδ.symm)

/-- **M6 with singlets: uniqueness.** There is only one map with these values. It is enough to know them for complex
`κ ≠ 0`. -/
theorem singletDefectEta_unique (η : SingletSpace q o G P (h+r+(t+s)) → SingletDefectSpace q q' o G A P →
      SingletSpace (defectTypes q q' r) o (theory G.odd A r) P (h+t+1))
    (hη : ∀ g δ (I : Type) [Fintype I] (τ : I → C) (κ : ℂ), sizes τ o = 1 → κ ≠ 0 →
      (η g δ).evDefect τ (algebraMap ℂ R κ) (P.parity.commutes κ) = Defect.defectEta (G.matrices q τ) (A.matrices q' τ)
        hd hc (P.atLoop (algebraMap ℂ R κ ^ 2) (P.parity_sq (P.parity.commutes κ))) (g.evNumber τ κ)
          (δ.evNumber τ κ)) : η = singletDefectEta hd hc hA hq hq' hs hs' :=
  funext fun g => funext fun δ => SingletSpace.ext_evDefect hs hs' fun I _ τ κ hτ h0 => (hη g δ I τ κ hτ h0).trans
    (singletDefectEta_ev hd hc hA hq hq' hs hs' g δ τ hτ (algebraMap ℂ R κ) (P.parity.commutes κ)).symm

variable (hG : G.fields.Compatible)

/-- **M6 with singlets: theories with a defect for all sizes.** Both vector fields are zero at `(g, δ)` if and only if
the values of `g` and `δ` are a solution, that is, define a theory with a defect, for all finite sets of indices with
one index of the type `o` and all even `κ`. -/
theorem singletDefectSolution_iff (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) :
    singletEta (Defect.dim_pos hc) hG hq hs g = 0 ∧ singletDefectEta hd hc hA hq hq' hs hs' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C) (κ : R) (hκ : P.parity κ = κ), sizes τ o = 1 →
        Defect.Solution (G.matrices q τ) (A.matrices q' τ) hd hc (matrices_compatible q τ hG)
          (P.atLoop (κ ^ 2) (P.parity_sq hκ)) (g.ev τ κ hκ) (δ.ev τ κ hκ) := by
  constructor
  · rintro ⟨h1, h2⟩ I _ τ κ hκ hτ
    refine ⟨((singletSolution_iff _ hG hq hs g).mp h1 I τ κ hκ hτ).zero,
      (singletDefectEta_ev hd hc hA hq hq' hs hs' g δ τ hτ κ hκ).symm.trans ?_⟩
    rw [h2]
    exact Subtype.ext (map_zero _)
  · intro h1
    refine ⟨(singletSolution_iff _ hG hq hs g).mpr fun I _ τ κ hκ hτ => Bulk.solve _ _ _ _ _ (h1 I τ κ hκ hτ).bulk, ?_⟩
    refine SingletSpace.ext_evDefect hs hs' fun I _ τ κ hτ _ => ?_
    refine (singletDefectEta_ev hd hc hA hq hq' hs hs' g δ τ hτ _ (P.parity.commutes κ)).trans
      ((h1 I τ _ (P.parity.commutes κ) hτ).defect.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-! ## The square of the vector field -/

section Square

/-- The value at `ν_o = 1` of a uniform coupling on the defect. -/
abbrev DefectSpace.atOne (o : C) (δ : DefectSpace q q' G A P) : DefectSpace q q' G A P :=
  ⟨mapAtOne o δ.val, specializeBy_mem (Coeff.oneAt o) δ.2⟩

/-- **The vector field on the defect at `ν_o = 1`** depends only on the couplings at `ν_o = 1`. -/
theorem atOne_defectEta (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    mapAtOne o (defectEta hd hc hA hq hq' (g.atOne o) (δ.atOne o)).val =
      mapAtOne o (defectEta hd hc hA hq hq' g δ).val := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectEta_eq hd hc hA hq hq' g δ hf hg hf' hδ le_rfl, defectEta_eq hd hc hA hq hq' (g.atOne o) (δ.atOne o)
    (hf.atOne o) ((f.sum_map (Coeff.atOne o).toLinearMap).trans (congrArg _ hg)) (hf'.atOne o)
      ((f'.sum_map (Coeff.atOne o).toLinearMap).trans (congrArg _ hδ)) (N := f.vertexBound P) le_rfl,
    TraceFamily.atOne_defectEta]

theorem singletCouplings_free {ι A R : Type} [Ring R] [Algebra ℂ R] {odd : ι → Bool} {q : Types ι A} {o : A} {H d : ℕ}
    {P : Parameters R} {free free' : ι → Prop} (h1 : ∀ i, free i → free' i) :
    singletCouplings odd q o H P free d ≤ singletCouplings odd q o H P free' d :=
  Submodule.span_mono fun _ ⟨L, t, c, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨L, t, c, h2, h3, h4, h5, h6, h7.imp_right fun h9 w hw j hj => h1 _ (h9 w hw j hj), h8⟩

/-- **The coupling `δ + θ z`** on the defect with a new odd parameter `θ`, with singlets. -/
def SingletDefectSpace.shift (δ : SingletDefectSpace q q' o G A P)
    (z : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P (h+t+1)) : SingletDefectSpace q q' o G A P.extend :=
  ⟨(δ.toSpace.shift z.toSpace).val, by
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · refine singletCouplings_mapBy (s := 0) (fun r => ?_) (.inl fun r hr => ?_) δ.2
      · rw [pow_zero, one_smul]
        exact OddExtension.parity_base P.parity r
      · change OddExtension.body P.parity (base P.parity r) ∈ P.ideal
        rwa [OddExtension.body_base]
    · have h1 := singletCouplings_mapBy (s := 1) (timesTheta_parity P) (.inl fun r _ => timesTheta_mem P r) z.2
      rw [add_assoc] at h1
      have h2 : singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P.extend (fun _ => False)
          (h+t+(1+1)) = singletCouplings (theory G.odd A r).odd (defectTypes q q' r) o h P.extend (fun _ => False)
            (h+t) := by
        unfold singletCouplings
        rw [show (-1 : ℂ) ^ (h+t+(1+1)) = (-1 : ℂ) ^ (h+t) by rw [pow_add, one_add_one_eq_two, neg_one_sq, mul_one]]
      rw [h2] at h1
      exact singletCouplings_free (fun _ => False.elim) h1⟩

/-- The value at `ν_o = 1` of `δ + θ z`. -/
theorem atOne_defectShift (δ : SingletDefectSpace q q' o G A P)
    (z : Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1)) :
    DefectSpace.atOne o (δ.toSpace.shift z) = δ.toSpace.shift (z.atOne o) := Subtype.ext (by
  change mapAtOne o (_ + _ • _) = (Coeff.mapBy _).lTensor _ δ.val + _ • (Coeff.mapBy _).lTensor _ (mapAtOne o z.val)
  rw [map_add, map_smul, mapAtOne_mapBy, mapAtOne_mapBy]
  exact congrArg (fun y => (Coeff.mapBy _).lTensor _ y + _) (singletCouplings_atOne δ.2))

/-- The value at `ν_o = 1` of `g + θ η_∞(g)`. -/
theorem atOne_shift_eta (hd : 0 < h+r+(t+s)) (g : SingletSpace q o G P (h+r+(t+s))) :
    (g.shift (singletEta hd hG hq hs g)).toSpace = (g.toSpace.shift (eta hd hG hq g.toSpace)).atOne o := by
  rw [Space.atOne_shift, g.toSpace_atOne]
  rfl

/-- **M6 with singlets: the vector field on pairs squares to zero.** The coefficient of `θ` in `η^o_(Y,∞)` at
`(g + θ η^o_∞(g), δ + θ η^o_(Y,∞)(g, δ))` is zero. The coefficient of `θ` in `η^o_∞(g + θ η^o_∞(g))` is zero by
`singletEta_square`. -/
theorem singletDefectEta_square (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) :
    (Coeff.mapBy (coeff P.parity)).lTensor _ (singletDefectEta hd hc hA hq hq' hs hs'
      (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g))
        (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ))).val = 0 := by
  have h1 : (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)).toSpace =
      DefectSpace.atOne o (δ.toSpace.shift (defectEta hd hc hA hq hq' g.toSpace δ.toSpace)) :=
    (atOne_defectShift δ _).symm
  have h2 : (singletDefectEta hd hc hA hq hq' hs hs' (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g))
      (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ))).val = mapAtOne o (defectEta hd hc hA hq hq'
        (g.toSpace.shift (eta (Defect.dim_pos hc) hG hq g.toSpace))
          (δ.toSpace.shift (defectEta hd hc hA hq hq' g.toSpace δ.toSpace))).val := by
    change mapAtOne o (defectEta hd hc hA hq hq' (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g)).toSpace
      (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)).toSpace).val = _
    rw [h1, atOne_shift_eta hq hs hG]
    exact atOne_defectEta hd hc hA hq hq' _ _
  rw [h2, ← mapAtOne_mapBy, defectEta_square, map_zero]

end Square

end HTProof.Uniform
end
