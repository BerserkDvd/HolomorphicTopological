module

public import HTProof.Fields.PlaneWaveDescent
public import HTProof.Fields.IntrinsicSquarePinned

/-!
# The quadratic identities of the `λ`-brackets, and D1 for theories with a defect

Layer D, for statements D1 (section 5) and D8 (section 7) of `SPEC.md`. The vector field on
couplings with plane waves is the generating function of the `λ`-brackets, so all their quadratic
identities together say that it squares to zero. This is proved for a bulk theory
(`WaveSum.bulk_square`) and for a bulk theory with a linear defect of positive dimension, with or
without fields of its own (`WaveSum.square`). For a defect without fields of its own, which can be a
point, see `OrientedWickSquare.lean`.

For the proof write a coupling with plane waves as the plane-wave value of a coupling with
background letters, such that every word contains a background letter. For the bulk theory D1 is
known, and for the theory with the defect the vector field squares to zero at such couplings
(`square_pinned`). Then take the plane-wave values.

At momentum zero the vector field is the one without plane waves (`WaveSum.constant_eta`,
`WaveSum.constant_lineEta`). So D1 holds for all pairs of couplings of a theory with a linear
defect of positive dimension: the vector field `(bulkEta, defectEta)` squares to zero
(`Defect.Intrinsic.square_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

/-- The change of the loop parameter commutes with the extension by an odd parameter. -/
theorem Parameters.withLoop_extend {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (z : ℂ) :
    (P.withLoop z).extend = P.extend.withLoop z := by
  have h : (P.withLoop z).extend.hbar = (P.extend.withLoop z).hbar :=
    map_smul (base P.parity) z P.hbar
  unfold Parameters.withLoop Parameters.extend at h ⊢
  congr 1

/-- Eta has the same value for equal parameters and equal couplings. -/
theorem eta_parameters {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)
    (hd : 0 < H+T) (hG : G.fields.Compatible) {P Q : Parameters R} (h : P = Q)
    (g : G.SpaceAt P (H+T)) (g' : G.SpaceAt Q (H+T)) (hg : g.val = g'.val) :
    (G.eta hd hG P g).val = (G.eta hd hG Q g').val := by
  subst h
  rw [Subtype.ext hg]

namespace WaveSum
open Wave

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-- **The quadratic identities of the `λ`-brackets of a theory without a defect.** The vector field
on couplings with plane waves squares to zero. Here `Z` is any presentation of its value at `X`. -/
theorem bulk_square (hG : G.fields.Compatible) (hd : 0 < H+T) {X : WaveSum G P (H+T)}
    {Z : WaveSum G P (H+T+1)} (hZ : Z.value = X.eta) :
    (OddExtension.coeff P.parity).lTensor _ (X.shift Z).eta = 0 := by
  let F := G.withSources fun _ : Mom H => false
  let hb := background_sources (S := Mom H) G
  have hF : F.fields.Compatible := G.sources_compatible (fun _ : Mom H => false) hG
  obtain ⟨f, B, hB, -⟩ := (sourceLift ι H).exists_lift hb X
  let y : F.SpaceAt P (H+T+1) := F.eta hd hF (P.withLoop (loopSign (H+T))) f
  obtain ⟨V⟩ := Defect.presentation_exists F P _ y
  obtain ⟨Z', hZ'⟩ := bodies_exists hb (fun _ => 1) id V
  have h3 : (X.shift Z).value = (X.shift Z').value := by
    rw [shift_value, shift_value, hZ, hZ'.value_eq hb, hB.eta_eq hb hF hd]
  have h4 : (OddExtension.coeff P.parity).lTensor _
      (F.eta hd hF (P.extend.withLoop (loopSign (H+T))) (F.shiftCoupling P f y)).val = 0 := by
    refine Eq.trans (congrArg _ ?_) (F.eta_square hd hF (P.withLoop (loopSign (H+T))) f)
    exact eta_parameters F hd hF (P.withLoop_extend _).symm _ _ rfl
  rw [eta_congr hG hd h3, (hB.shift hb hZ').eta_eq hb hF hd, coeff_rTensor, h4, map_zero]

section Line
open Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **The quadratic identities of the `λ`-brackets of a theory with a defect.** The vector field on
couplings with plane waves squares to zero. Here `Z` and `W` are any presentations of its two
components at `X`, `Y`. -/
theorem square (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    {X : WaveSum G P (h+r+(t+s))} {Y : WaveSum (theory G.odd A r) P (h+t)}
    {Z : WaveSum G P (h+r+(t+s)+1)} {W : WaveSum (theory G.odd A r) P (h+t+1)}
    (hZ : Z.value = X.eta) (hW : W.value = X.lineEta hc Y) :
    (OddExtension.coeff P.parity).lTensor _ (X.shift Z).eta = 0 ∧
      (OddExtension.coeff P.parity).lTensor _ ((X.shift Z).lineEta hc (Y.shift W)) = 0 := by
  let F := withBackground (t := t) (s := s) G (Mom (h+r))
  let hb := background_sources (S := Mom (h+r)) G
  let hl := background_line (S := Mom (h+r)) (r := r) G A
  have hF : F.fields.Compatible := G.sources_compatible (fun _ : Mom (h+r) => false) hG
  obtain ⟨f, B, hB, hB', -⟩ := (sourceLift ι (h+r)).exists_lift hb X
  obtain ⟨d, E, hE, hE', -⟩ := (lineLift ι κ h r).exists_lift hl Y
  have hp : Pinned B := fun i => by
    obtain ⟨j, μ, hj⟩ := hB' i
    refine ⟨j, fun l => ?_⟩
    rw [hj]
    cases l <;> exact ⟨rfl, rfl⟩
  have hq : PinnedLine (G := F) (A := A) E := fun i => by
    obtain ⟨j, μ, hj⟩ := hE' i
    refine ⟨j, ?_⟩
    rw [hj]
    intro l
    cases l <;> exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := square_pinned hF hA hd hc hp hq
  obtain ⟨V⟩ := Defect.presentation_exists F P _ (bulkEta hF (Defect.dim_pos hc) f)
  obtain ⟨U⟩ := Defect.presentation_exists (theory F.odd A r) P _ (defectEta hA hd hc f d)
  obtain ⟨Z', hZ'⟩ := bodies_exists hb (fun _ => 1) id V
  obtain ⟨W', hW'⟩ := bodies_exists hl (lineAmplitude (fun _ => 1) id) (lineMomentum id) U
  have h3 : (X.shift Z).value = (X.shift Z').value := by
    rw [shift_value, shift_value, hZ, hZ'.value_eq hb, hB.eta_eq hb hF (Defect.dim_pos hc)]
    rfl
  have h4 : (Y.shift W).value = (Y.shift W').value := by
    rw [shift_value, shift_value, hW, hW'.value_eq hl, line_bodies hA hd hc hB hE]
  have h5 := hB.shift hb hZ'
  have h6 := hE.shift hl hW'
  constructor
  · rw [eta_congr hG (Defect.dim_pos hc) h3, h5.eta_eq hb hF (Defect.dim_pos hc), coeff_rTensor]
    exact (congrArg _ h1).trans (map_zero _)
  · rw [lineEta_congr hA hd hc h3 h4, line_bodies hA hd hc h5 h6, coeff_rTensor]
    exact (congrArg _ h2).trans (map_zero _)

end Line
end WaveSum
namespace Wave

section Zero

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R} {G : PairingData ι H T}

/-- A theory without background letters. -/
theorem background_self (G : PairingData ι H T) : Background G G (Sum.inl : ι → ι ⊕ Empty) where
  odd_eq _ := rfl
  pair_eq _ _ := rfl

/-- Without background letters the parities do not change. -/
theorem parity_self (odd : ι → Bool) (i : ι) :
    odd i = parityOf odd (Sum.inl : ι → ι ⊕ Empty) i := rfl

/-- An interaction as an interaction with momentum zero. -/
def fromIn (odd : ι → Bool) (H : ℕ) : In odd H →ₗ[ℂ] WaveIn odd H :=
  waveValue (parity_self odd) Empty.elim Empty.elim

/-- Without background letters an operator becomes the operator with momentum zero. -/
theorem evaluate_self (odd : ι → Bool) (x : Alg odd H) :
    evaluate (parity_self odd) Empty.elim Empty.elim x = AddMonoidAlgebra.single 0 x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes]; rfl
  | j i p => rw [evaluate_jet]; rfl
  | mul x y hx hy => rw [map_mul, hx, hy, AddMonoidAlgebra.single_mul_single, add_zero]
  | add x y hx hy => rw [map_add, hx, hy, AddMonoidAlgebra.single_add]

/-- The map `fromIn` sends the class of an operator modulo total derivatives to the class of the
same operator with the momentum zero. -/
theorem fromIn_mk (odd : ι → Bool) (x : Op odd H) :
    fromIn odd H ((totalsOp odd H).mkQ x) = waveClass odd H (AddMonoidAlgebra.single 0 x.val) :=
  congrArg (waveClass odd H) (evaluate_self odd x.val)

/-- An interaction is determined by the corresponding interaction with momentum zero. -/
theorem fromIn_injective (odd : ι → Bool) : Function.Injective (fromIn odd H) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  rw [LinearMap.mem_ker, fromIn_mk] at hx
  have h1 := component_ofClass (odd := odd) 0 ((opTotals odd 0).mkQ y)
  have h2 : ofClass 0 ((opTotals odd 0).mkQ y) = 0 := hx
  rw [h2, map_zero] at h1
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have h3 : opTotals odd (0 : Mom H) = totalsOp odd H := by
    refine iSup_congr fun j => congrArg LinearMap.range (LinearMap.ext fun z => ?_)
    simp [opD]
  rw [← h3]
  exact (Submodule.Quotient.mk_eq_zero _).mp h1.symm

/-- A coupling without plane waves is its own body. -/
theorem constant_bodies {g : G.SpaceAt P d} (B : Presentation G P d g) :
    Bodies (Sum.inl : ι → ι ⊕ Empty) Empty.elim Empty.elim B (WaveSum.constant B) := by
  refine ⟨id, Function.injective_id, fun i => ⟨⟨⟨⟨RelEmbedding.refl _, fun _ => rfl,
    fun j hj => (hj j rfl).elim⟩, fun _ => rfl⟩⟩, ?_, rfl, ?_⟩, fun j hj => (hj ⟨j, rfl⟩).elim⟩
  · exact (Finset.sum_eq_zero fun _ _ => rfl).symm
  · refine ((congrArg (· • B.coeff i) ?_).trans (one_smul ℂ _)).symm
    exact Finset.prod_eq_one fun _ _ => rfl

/-- The momentum zero along the defect is the momentum zero of the bulk. -/
theorem along_zero (h r : ℕ) : fromDefect r (0 : Mom h) = 0 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

end Zero

end Wave

namespace WaveSum
open Wave

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-- The value of the sum `constant B`, in which all words have the momentum zero, is the coupling
`g` as an interaction with momentum zero. -/
theorem constant_value {g : G.SpaceAt P d} (B : Presentation G P d g) :
    (constant B).value = (fromIn G.odd H).rTensor R g.val :=
  (constant_bodies B).value_eq (background_self G)

/-- **At momentum zero** the vector field is eta. -/
theorem constant_eta (hG : G.fields.Compatible) (hd : 0 < H+T) {g : G.SpaceAt P (H+T)}
    (B : Presentation G P (H+T) g) : (constant B).eta =
      (fromIn G.odd H).rTensor R (G.eta hd hG (P.withLoop (loopSign (H+T))) g).val :=
  (constant_bodies B).eta_eq (background_self G) hG hd

section Line
open Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- At momentum zero the sum over the graphs with both kinds of vertices is the one without plane
waves. -/
theorem constant_mixed (χ : Orientation) (hc : 0 < r+s) :
    mixedEta (constant B) (constant Y) χ hc =
      (fromIn (theory G.odd A r).odd h).rTensor R (Defect.Intrinsic.mixedEta B Y χ hc) := by
  unfold mixedEta Defect.Intrinsic.mixedEta Defect.Intrinsic.etaOrder
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  unfold mixedTuple etaTuple
  by_cases hm : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty
  · refine (dite_eq_left hm).trans (Eq.trans ?_ (congrArg _ (dite_eq_left hm)).symm)
    have h0 : (Sum.elim (constant B).momentum (fromDefect r ∘ (constant Y).momentum) ∘ e) = 0 := by
      funext l
      simp only [Function.comp_apply]
      rcases e l with b | b
      · rfl
      · exact along_zero h r
    rw [h0, mixedWave_eq, ← Momentum.representative_zero, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp]
    have h1 : Defect.Momentum.tangent (h := h) (r := r) (0 : Fin (k+1+1) → Mom (h+r)) = 0 :=
      funext fun _ => Finset.sum_const_zero
    rw [h1]
    refine congrArg (fun F => LinearMap.rTensor R F _) (LinearMap.ext fun x => ?_)
    exact (fromIn_mk _ x).symm
  · exact (dite_eq_right hm).trans ((congrArg _ (dite_eq_right hm)).trans (map_zero _)).symm

/-- **At momentum zero** the vector field on the defect is `defectEta`. -/
theorem constant_lineEta (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) :
    (constant B).lineEta hc (constant Y) =
      (fromIn (theory G.odd A r).odd h).rTensor R (defectEta hA hd hc g δ).val := by
  rw [defectEta_eq hA hd hc B Y, lineEta, constant_mixed,
    constant_eta (compatible _ _ hA r) hd Y, ← map_smul, ← map_add]
  rfl

/-- Adding `θ` times an interaction commutes with the inclusion of the couplings without plane
waves. -/
theorem constant_shift {H T : ℕ} {F : PairingData ι H T} {f : F.SpaceAt P (H+T)}
    {z : F.SpaceAt P (H+T+1)} (B : Presentation F P (H+T) f) (V : Presentation F P (H+T+1) z) :
    (constant B).shift (constant V) = constant (Defect.Oriented.shift B V) := by
  have h : Sum.elim (constant B).momentum (constant V).momentum = fun _ => 0 := by
    funext i
    cases i <;> rfl
  unfold shift
  rw [h]
  rfl

end Line
end WaveSum

namespace Defect.Intrinsic
open Wave WaveSum

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **D1 for a theory with a linear defect.** The vector field on pairs of couplings squares to
zero: for all couplings `g` and `δ`, with no equation on them, the coefficients of a new odd
parameter `θ` in `η(g + θ η(g))` and in `η_Y(g + θ η(g), δ + θ η_Y(g, δ))` vanish. -/
theorem square_zero (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r) :
    squareBulk hG hc g = 0 ∧ squareLine hG hA hd hc g δ = 0 := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  obtain ⟨Z⟩ := presentation_exists G P _ (bulkEta hG (dim_pos hc) g)
  obtain ⟨W⟩ := presentation_exists (theory G.odd A r) P _ (defectEta hA hd hc g δ)
  obtain ⟨h1, h2⟩ := WaveSum.square hG hA hd hc (X := constant B) (Y := constant Y)
    (Z := constant Z) (W := constant W)
    ((constant_value Z).trans (constant_eta hG (dim_pos hc) B).symm)
    ((constant_value W).trans (constant_lineEta B Y hA hd hc).symm)
  rw [constant_shift, constant_eta hG (dim_pos hc), coeff_rTensor] at h1
  rw [constant_shift, constant_shift, constant_lineEta _ _ hA hd hc, coeff_rTensor] at h2
  constructor
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := R) (fromIn G.odd (h+r))
      (fromIn_injective _) ?_
    rw [map_zero]
    exact h1
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := R)
      (fromIn (theory G.odd A r).odd h) (fromIn_injective _) ?_
    rw [map_zero]
    exact h2

end Defect.Intrinsic

end HTProof.Pairing
end
