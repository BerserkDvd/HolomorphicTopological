module

public import HTProof.Uniform.DefectOrdered
public import HTProof.Uniform.DefectSquare
public import HTProof.Uniform.MesonEta

/-!
# The vector field on the coupling of a defect with mesons

Layer D, for statement M9 of `SPEC.md`, section 8, with one defect as in M6. Let `f` be a type of which there is
exactly one index, for the fields of the bulk and of the defect. The letters on the defect which are normal derivatives
of `φ_i` have the types of `φ_i`. The uniform couplings on the defect with mesons are the space
`MesonDefectSpace q q' f G A P`. As in D12 the products with only letters of the bulk fields can have arbitrary
coefficients.

* `DefectSpace.mesons f` is the map `Φ` of `SPEC.md` on the uniform couplings of the defect. It is surjective
  (`defectMesons_surjective`) and does not change the values (`DefectSpace.mesons_ev`).
* `mesonDefectEta_ev`, `mesonDefectEta_unique`: the values of `mesonDefectEta g δ` are the vector fields on the coupling
  of the defect in the theories of the matrix entries, and it is the only map with these values.
* `mesonDefectEta_mesons`: `η^f_(Y,∞)(Φ(g), Φ(δ)) = Φ(η_(Y,∞)(g, δ))`.
* `mesonDefectEta_eq`, `mesonDefectEta_eq_ordered`: it is the sum over the graphs for every presentation by words which
  `Φ` maps to `g` and `δ`. For one graph with vertices of both kinds see `toMesons_defectTerm`.
* `mesonDefectSolution_iff`: both vector fields are zero at `(g, δ)` if and only if the values are theories with a
  defect for all finite sets of indices with one index of the type `f` and all even `ħ`.
* `mesonDefectEta_square`: the vector field on pairs squares to zero.
* `MesonDefectSpace.ext_ev`: the values determine `δ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.OddExtension (Ext base coeff)
open Graph.Defect.Intrinsic (wholeSign)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι κ C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {f : C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## Uniform couplings on the defect with mesons -/

variable (q q' f G A P) in
/-- **The uniform couplings on the defect with mesons.** They have the parity `h + t`. The coefficients are in the
polynomials in the variable `ħ` and the `ν_a`, `a ≠ f`, over the ideal of the parameters. The products with only letters
of the bulk fields can have arbitrary coefficients, as in D12. -/
abbrev MesonDefectSpace :=
  ↥(mesonCouplings (theory G.odd A r).odd (defectTypes q q' r) f h P (fun l => l.isLeft = true) (h+t))

variable (f) in
/-- **The map `Φ` of `SPEC.md`** on the uniform couplings of the defect. -/
def DefectSpace.mesons : DefectSpace q q' G A P →ₗ[ℂ] MesonDefectSpace q q' f G A P :=
  (toMesons (defectTypes q q' r) f).restrict fun _ hy => toMesons_mem hy

/-- **The map `Φ` is surjective** on the couplings of the defect. -/
theorem defectMesons_surjective :
    Function.Surjective (DefectSpace.mesons f : DefectSpace q q' G A P →ₗ[ℂ] MesonDefectSpace q q' f G A P) :=
  fun δ => by
    obtain ⟨x, hx, h⟩ := exists_lift δ.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

/-- The words in the entries of the matrices for a presentation of a uniform coupling on the defect with mesons are a
presentation of its value. -/
theorem TraceFamily.Good.meson_presents {F : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hF : F.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (τ : I → C) [Fintype I] :
    Presents (G.matrices q τ) (A.matrices q' τ) P (F.expandWith (Names.defect G A) (F.mesonCoeff f P (sizes τ)))
      (mesonValue f (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (sizes τ)
        (F.sum (theory G.odd A r).odd)) := by
  obtain ⟨h1, h2⟩ := hF.expand_meson (f := f) (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
    (sizes τ)
  refine ⟨h1, fun i => (h2 i).imp_right fun h3 s => ?_, (F.mesonValue_sum _ _ _ _).symm⟩
  obtain ⟨⟨⟨l, p, p'⟩, h4⟩, h5, h6⟩ := h3 s
  rw [h6]
  obtain ⟨j, rfl⟩ := Sum.isLeft_iff.mp h5
  rfl

namespace MesonDefectSpace

variable (δ : MesonDefectSpace q q' f G A P)

/-- A uniform coupling on the defect with mesons is the sum of a family of products of mesons and closed words. -/
theorem exists_family : ∃ F : TraceFamily (defectTypes q q' r) h (Coeff C R),
    F.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t) ∧ F.Mesonic f ∧
      F.sum (theory G.odd A r).odd = δ.val := mem_mesonCouplings_iff.mp δ.2

/-- A uniform coupling on the defect which `Φ` maps to `δ`. -/
def lift : DefectSpace q q' G A P := (defectMesons_surjective δ).choose

theorem lift_mesons : δ.lift.mesons f = δ := (defectMesons_surjective δ).choose_spec

/-- **The value of a uniform coupling on the defect with mesons** for the finite set `I` of indices with the types `τ`
and an even `ħ`. It is a coupling on the defect of the theory of the matrix entries. -/
def ev (τ : I → C) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop ħ he) :=
  ⟨mesonValue f (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.atLoop ħ he) (sizes τ) δ.val, by
    obtain ⟨F, hF, -, hF'⟩ := δ.exists_family
    exact ⟨_, hF' ▸ TraceFamily.Good.meson_presents (P := P.atLoop ħ he) hF τ⟩⟩

/-- The value for a complex loop parameter. -/
abbrev evNumber (τ : I → C) [Fintype I] (ħ : ℂ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atNumber ħ) :=
  δ.ev τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)

variable {δ}

/-- **M5 on the defect with mesons: the values determine a uniform coupling.** It is enough to know them for complex
`ħ ≠ 0` and for the finite sets of indices with one index of the type `f`. -/
theorem ext_ev {δ' : MesonDefectSpace q q' f G A P} (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ),
    sizes τ f = 1 → ħ ≠ 0 → δ.evNumber τ ħ = δ'.evNumber τ ħ) : δ = δ' := by
  refine Subtype.ext (sub_eq_zero.mp (meson_eq_zero_of_values (sub_mem δ.2 δ'.2) fun I _ τ hτ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ ħ hτ h0)

end MesonDefectSpace

/-- The value of an interaction on the defect with mesons with coefficients in the ideal. -/
def MesonSpace.evDefect {d : ℕ} (z : MesonSpace (defectTypes q q' r) f (theory G.odd A r) P d) (τ : I → C) [Fintype I]
    (ħ : R) (he : P.parity ħ = ħ) :
    (theory (G.matrices q τ).odd (A.matrices q' τ) r).SpaceAt (P.atLoop ħ he) d :=
  ⟨mesonValue f _ (Names.defect G A) (P.atLoop ħ he) (sizes τ) z.val,
    mesonValue_mem (P := P.atLoop ħ he) _ (Names.defect G A) (mesonCouplings_le z.2) _⟩

/-- The values determine an interaction on the defect with mesons with coefficients in the ideal. -/
theorem MesonSpace.ext_evDefect {d : ℕ} {z z' : MesonSpace (defectTypes q q' r) f (theory G.odd A r) P d}
    (h1 : ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ), sizes τ f = 1 → ħ ≠ 0 →
      z.evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ) = z'.evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)) :
    z = z' := by
  refine Subtype.ext (sub_eq_zero.mp (meson_eq_zero_of_values (sub_mem z.2 z'.2) fun I _ τ hτ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h1 I τ ħ hτ h0)

section Values

variable (τ : I → C) [Fintype I] (hτ : sizes τ f = 1) (ħ : R) (he : P.parity ħ = ħ)
include hτ

/-- **The map `Φ` does not change the values** of the couplings of the defect, if there is one index of the type `f`. -/
theorem DefectSpace.mesons_ev (δ : DefectSpace q q' G A P) : (δ.mesons f).ev τ ħ he = δ.ev τ ħ he :=
  Subtype.ext (mesonValue_toMesons _ (Names.defect G A) (P.atLoop ħ he) hτ δ.2)

/-- The map `Φ` does not change the values of the interactions on the defect with coefficients in the ideal. -/
theorem Space.mesons_evDefect {d : ℕ} (z : Space (defectTypes q q' r) (theory G.odd A r) P d) :
    (z.mesons f).evDefect τ ħ he = z.evDefect τ ħ he :=
  Subtype.ext (mesonValue_toMesons _ (Names.defect G A) (P.atLoop ħ he) hτ z.2)

end Values

/-! ## The vector field -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

/-- **The vector field `η^f_(Y,∞)`** on the uniform couplings with mesons: the image under `Φ` of the vector field on
the coupling of the defect at uniform couplings which `Φ` maps to `g` and `δ`. By `mesonDefectEta_mesons` it does not
depend on the choice. -/
def mesonDefectEta (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) :
    MesonSpace (defectTypes q q' r) f (theory G.odd A r) P (h+t+1) :=
  (defectEta hd hc hA hq hq' g.lift δ.lift).mesons f

/-- **M6 with mesons: the values.** For every finite set of indices with one index of the type `f` and every even `ħ`
the value of `η^f_(Y,∞)(g, δ)` is the vector field on the coupling of the defect for the values of `g` and `δ` in the
theory of the matrix entries. -/
theorem mesonDefectEta_ev (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) (τ : I → C)
    [Fintype I] (hτ : sizes τ f = 1) (ħ : R) (he : P.parity ħ = ħ) :
    (mesonDefectEta hd hc hA hq hq' g δ).evDefect τ ħ he =
      Defect.defectEta (G.matrices q τ) (A.matrices q' τ) hd hc (P.atLoop ħ he) (g.ev τ ħ he) (δ.ev τ ħ he) := by
  rw [mesonDefectEta, Space.mesons_evDefect τ hτ, defectEta_ev, ← Space.mesons_ev (f := f) _ τ hτ, g.lift_mesons,
    ← DefectSpace.mesons_ev (f := f) τ hτ, δ.lift_mesons]

/-- **M6 with mesons: uniqueness.** There is only one map with these values. It is enough to know them for complex
`ħ ≠ 0`. -/
theorem mesonDefectEta_unique (η : MesonSpace q f G P (h+r+(t+s)) → MesonDefectSpace q q' f G A P →
      MesonSpace (defectTypes q q' r) f (theory G.odd A r) P (h+t+1))
    (hη : ∀ g δ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ), sizes τ f = 1 → ħ ≠ 0 →
      (η g δ).evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ) = Defect.defectEta (G.matrices q τ) (A.matrices q' τ)
        hd hc (P.atNumber ħ) (g.evNumber τ ħ) (δ.evNumber τ ħ)) : η = mesonDefectEta hd hc hA hq hq' :=
  funext fun g => funext fun δ => MesonSpace.ext_evDefect fun I _ τ ħ hτ h0 => (hη g δ I τ ħ hτ h0).trans
    (mesonDefectEta_ev hd hc hA hq hq' g δ τ hτ (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm

/-- **The vector fields and the map `Φ`**: `η^f_(Y,∞)(Φ(g), Φ(δ)) = Φ(η_(Y,∞)(g, δ))`. -/
theorem mesonDefectEta_mesons (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    mesonDefectEta hd hc hA hq hq' (g.mesons f) (δ.mesons f) = (defectEta hd hc hA hq hq' g δ).mesons f :=
  MesonSpace.ext_evDefect fun I _ τ ħ hτ _ => by
    rw [mesonDefectEta_ev hd hc hA hq hq' _ _ τ hτ, Space.mesons_evDefect τ hτ, Space.mesons_ev _ τ hτ,
      DefectSpace.mesons_ev τ hτ, defectEta_ev]

section Graphs

variable (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P)
  {F : TraceFamily q (h+r) (Coeff C R)} (hF : F.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : toMesons q f (F.sum G.odd) = g.val) {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hF' : F'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : toMesons (defectTypes q q' r) f (F'.sum (theory G.odd A r).odd) = δ.val) {N : ℕ} (hN : F.vertexBound P ≤ N)
include hF hg hF' hδ hN

/-- **M6 with mesons: the sum over the graphs.** Let `F` and `F'` be families of products of closed words whose sums are
mapped to `g` and `δ` by `Φ`, for example those in which the mesons of each term are joined to one closed word
(`TraceFamily.join`). Then `η^f_(Y,∞)(g, δ)` is the image under `Φ` of the sum over the graphs of section 7. -/
theorem mesonDefectEta_eq : (mesonDefectEta hd hc hA hq hq' g δ).val =
    toMesons (defectTypes q q' r) f (F.defectEta G A F' N) := by
  let g' : Space q G P (h+r+(t+s)) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let δ' : DefectSpace q q' G A P := ⟨F'.sum (theory G.odd A r).odd, mem_couplings_iff.mpr ⟨F', hF', rfl⟩⟩
  have h1 : g'.mesons f = g := Subtype.ext hg
  have h2 : δ'.mesons f = δ := Subtype.ext hδ
  rw [← h1, ← h2, mesonDefectEta_mesons, ← defectEta_eq hd hc hA hq hq' g' δ' hF rfl hF' rfl hN]
  rfl

include hc in
/-- **M6 with mesons: the vector field on the defect as in section 7**: first the vertices in the bulk, then those on
the defect, with the factor `1/(a! b!)`, see `DefectOrdered.lean`. -/
theorem mesonDefectEta_eq_ordered (hG : G.fields.Compatible) : (mesonDefectEta hd hc hA hq hq' g δ).val =
    toMesons (defectTypes q q' r) f (F'.eta (theory G.odd A r) (loopSign (h+t)) N + (-1 : ℂ) ^ (h+t) •
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, ((Nat.factorial (b + 1) : ℂ) * Nat.factorial (a + 1))⁻¹ •
        ∑ x : Fin (b + 1) → F.Index, ∑ y : Fin (a + 1) → F'.Index,
          tupleTerm G A F F' (n := b + 1 + a) (Fin.append (n := a + 1) (Sum.inl ∘ x) (Sum.inr ∘ y))) := by
  let g' : Space q G P (h+r+(t+s)) := ⟨F.sum G.odd, mem_couplings_iff.mpr ⟨F, hF, rfl⟩⟩
  let δ' : DefectSpace q q' G A P := ⟨F'.sum (theory G.odd A r).odd, mem_couplings_iff.mpr ⟨F', hF', rfl⟩⟩
  have h1 : g'.mesons f = g := Subtype.ext hg
  have h2 : δ'.mesons f = δ := Subtype.ext hδ
  rw [← h1, ← h2, mesonDefectEta_mesons, ← defectEta_eq_ordered hF hF' hd hc hG hA hq hq' g' δ' rfl rfl hN]
  rfl

end Graphs

variable (hG : G.fields.Compatible)

/-- **M6 with mesons: theories with a defect for all sizes.** Both vector fields are zero at `(g, δ)` if and only if the
values of `g` and `δ` are a solution, that is, define a theory with a defect, for all finite sets of indices with one
index of the type `f` and all even `ħ`. -/
theorem mesonDefectSolution_iff (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) :
    mesonEta (Defect.dim_pos hc) hG hq g = 0 ∧ mesonDefectEta hd hc hA hq hq' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ), sizes τ f = 1 →
        Defect.Solution (G.matrices q τ) (A.matrices q' τ) hd hc (matrices_compatible q τ hG) (P.atLoop ħ he)
          (g.ev τ ħ he) (δ.ev τ ħ he) := by
  constructor
  · rintro ⟨h1, h2⟩ I _ τ ħ he hτ
    refine ⟨((mesonSolution_iff _ hG hq g).mp h1 I τ ħ he hτ).zero,
      (mesonDefectEta_ev hd hc hA hq hq' g δ τ hτ ħ he).symm.trans ?_⟩
    rw [h2]
    exact Subtype.ext (map_zero _)
  · intro h1
    refine ⟨(mesonSolution_iff _ hG hq g).mpr fun I _ τ ħ he hτ => Bulk.solve _ _ _ _ _ (h1 I τ ħ he hτ).bulk, ?_⟩
    refine MesonSpace.ext_evDefect fun I _ τ ħ hτ _ => ?_
    refine (mesonDefectEta_ev hd hc hA hq hq' g δ τ hτ _ (P.parity.commutes ħ)).trans
      ((h1 I τ _ (P.parity.commutes ħ) hτ).defect.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-! ## The square of the vector field -/

/-- **The coupling `δ + θ z`** on the defect with a new odd parameter `θ`, with mesons. -/
def MesonDefectSpace.shift (δ : MesonDefectSpace q q' f G A P)
    (z : MesonSpace (defectTypes q q' r) f (theory G.odd A r) P (h+t+1)) : MesonDefectSpace q q' f G A P.extend :=
  ⟨(Coeff.mapBy (base P.parity).toLinearMap).lTensor _ δ.val +
    (-1 : ℂ) ^ (h+t+1) • (Coeff.mapBy (timesTheta P)).lTensor _ z.val, by
      have h1 : toMesons (defectTypes q q' r) f (δ.lift.shift z.lift).val = _ :=
        map_add (toMesons (defectTypes q q' r) f) _ _
      rw [map_smul, toMesons_mapBy, toMesons_mapBy, show toMesons (defectTypes q q' r) f δ.lift.val = δ.val from
        congrArg Subtype.val δ.lift_mesons, show toMesons (defectTypes q q' r) f z.lift.val = z.val from
          congrArg Subtype.val z.lift_mesons] at h1
      rw [← h1]
      exact toMesons_mem (δ.lift.shift z.lift).2⟩

/-- The map `Φ` for the coupling `δ + θ z`. -/
theorem DefectSpace.mesons_shift (δ : DefectSpace q q' G A P)
    (z : Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1)) :
    (δ.shift z).mesons f = (δ.mesons f).shift (z.mesons f) := Subtype.ext (by
  refine (map_add (toMesons (defectTypes q q' r) f) _ _).trans ?_
  rw [map_smul, toMesons_mapBy, toMesons_mapBy]
  rfl)

/-- **M6 with mesons: the vector field on pairs squares to zero.** The coefficient of `θ` in `η^f_(Y,∞)` at
`(g + θ η^f_∞(g), δ + θ η^f_(Y,∞)(g, δ))` is zero. The coefficient of `θ` in `η^f_∞(g + θ η^f_∞(g))` is zero by
`mesonEta_square`. -/
theorem mesonDefectEta_square (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) :
    (Coeff.mapBy (coeff P.parity)).lTensor _ (mesonDefectEta hd hc hA hq hq'
      (g.shift (mesonEta (Defect.dim_pos hc) hG hq g)) (δ.shift (mesonDefectEta hd hc hA hq hq' g δ))).val = 0 := by
  have h1 : g.shift (mesonEta (Defect.dim_pos hc) hG hq g) =
      (g.lift.shift (eta (Defect.dim_pos hc) hG hq g.lift)).mesons f := by
    rw [Space.mesons_shift, g.lift_mesons]
    rfl
  have h2 : δ.shift (mesonDefectEta hd hc hA hq hq' g δ) =
      (δ.lift.shift (defectEta hd hc hA hq hq' g.lift δ.lift)).mesons f := by
    rw [DefectSpace.mesons_shift, δ.lift_mesons]
    rfl
  rw [h1, h2, mesonDefectEta_mesons]
  refine (toMesons_mapBy (q := defectTypes q q' r) (f := f) (coeff P.parity) _).symm.trans ?_
  exact (congrArg (toMesons (defectTypes q q' r) f) (defectEta_square hd hc hG hA hq hq' g.lift δ.lift)).trans
    (map_zero _)

/-! ## The term of one graph -/

/-- **The map `Φ` for the words of a polynomial** in the derivatives of letters of the bulk and of the defect. -/
theorem toMesons_traceOperator {k : ℕ} (x : Fin k → ι ⊕ κ) (π : Perm (Fin k)) (hk : 0 < k)
    (hπ : (q.sum q').Closed x π) (Q : Graph.Defect.Momenta k h r) (c : Coeff C R) :
    toMesons (defectTypes q q' r) f (traceOperator A x π hk G.odd Q ⊗ₜ[ℂ] c) =
      traceOperator A x (cut (rowsOf (q.sum q') f x) π) hk G.odd Q ⊗ₜ[ℂ]
        (Coeff.loop (withStop (rowsOf (q.sum q') f x) π - 1) * Coeff.fold f c) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, add_tmul, add_tmul, map_add, hQ, hQ']
  | monomial d z =>
    rw [show MvPolynomial.monomial d z = z • (MvPolynomial.monomial d (1 : ℂ) : Graph.Defect.Momenta k h r) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, ← smul_tmul', ← smul_tmul', map_smul,
      traceOperator_monomial, traceOperator_monomial]
    refine congrArg (z • ·) ?_
    split_ifs
    · let y : Fin k → Label ι κ r := fun s => project ((packed x hk d).label s)
      have h1 : (defectTypes q q' r).Closed y π := fun s =>
        (project_types _).2.trans ((hπ s).trans (project_types ((packed x hk d).label (π s))).1.symm)
      have h2 := toMesons_traceClass (odd := (theory G.odd A r).odd) (H := h) (f := f) (i := y) hk h1
        (jetClass k h (tensorJets (packed x hk d).jet)) c
      have h3 : rowsOf (defectTypes q q' r) f y = rowsOf (q.sum q') f x := funext fun s =>
        congrArg (· = f) (project_types ((packed x hk d).label s)).1
      rw [h3] at h2
      exact h2
    · rw [zero_tmul, zero_tmul, map_zero]

/-- **The term of one graph with vertices of both kinds.** The map `Φ` replaces the new words by their mesons. In place
of the powers of `ħ` for the loops there is the power `mesonOrder` of the variable `ħ` and a factor `ν_a` for every
closed index line of a type `a ≠ f`. By `mesonOrder_matching` the powers fit together. -/
theorem toMesons_defectTerm {n : ℕ} (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r))
    (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) (hq : Opposite q G)
    (hq' : Opposite q' A) (hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s) :
    toMesons (defectTypes q q' r) f (defectTerm G A D x u c p) =
      (masterOrientation h t r s D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) *
        wholeSign D h t r s * wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x)))
          (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x))) p) •
        (traceOperator A (labels (lists x) ∘ freeLabel p)
          (cut (rowsOf (q.sum q') f (labels (lists x) ∘ freeLabel p)) (newWords p (nextAll x))) hp.2.1 G.odd
            (contraction D (freeOwner p) (graph p) t s
              (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))) ⊗ₜ[ℂ]
          (Coeff.loop (mesonOrder (q.sum q') f p (nextAll x) (labels (lists x))) *
            (((∏ z : OtherLines (q.sum q') f p (nextAll x) (labels (lists x)),
              MvPolynomial.X (some (lineType p (nextAll x) (q.sum q') (labels (lists x)) z.1))) ⊗ₜ[ℂ] 1) *
                collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u (Coeff.fold f ∘ c) Finset.univ))) := by
  rw [show defectTerm G A D x u c p = _ from dite_eq_left hp, map_smul]
  by_cases hz : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x)))
    (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x))) p = 0
  · rw [hz, mul_zero, zero_smul, zero_smul]
  have hcl := closed_newWords (closed_nextAll x) fun d hd => opposite_jointPair hq hq' _ _ _
    (by rw [← pair_eq D (owner (lists x)) (labels (lists x)) (p.prop.ordered d hd).ne]
        exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) d hd)
  rw [toMesons_traceOperator _ _ hp.2.1 hcl]
  refine congrArg (_ • ·) (congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  rw [map_mul, fold_surface, collect_map, mesonOrder, mul_assoc, ← mul_assoc (Coeff.loop _), Coeff.loop_mul,
    add_comm (_ - 1)]

end HTProof.Uniform
end
