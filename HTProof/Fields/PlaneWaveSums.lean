module

public import HTProof.Fields.PlaneWaveWords
public import HTProof.Fields.IntrinsicWickExistence

/-!
# The vector field on couplings with plane waves

Layer F, for the proof of D1 for theories with a defect. For the `λ`-brackets see `PlaneWaves.lean`.
A coupling with plane waves is a finite sum `∑ O_i e^(μ_i·x) r_i` of words `O_i` with momenta `μ_i`
and coefficients `r_i` in the ideal of the parameters (`WaveSum`). Its value lies in the direct sum
of the spaces `In_μ`, tensored with the parameters. On the defect the momenta have the components
along the defect.

The vector field is the generating function of the `λ`-brackets,
`∑_n 1/n! ∑ ℓ_n(O_{i_1}, …, O_{i_n})` at the momenta `μ_{i_1}, …, μ_{i_n}`, with the coefficients
`r_{i_1} ⋯ r_{i_n}`. For the bulk theory this is `WaveSum.eta`. For the defect it is
`WaveSum.lineEta`: eta of the theory on the defect, plus the sum over the graphs with vertices in
the bulk and on the defect. The signs are those of `bulkEta` and `defectEta`.

`WaveSum.shift` is the coupling `X + θ Z`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

/-- The word `x` times the plane wave with momentum `μ`. -/
def Operator.PairingData.waveWord {ι : Type} {H T : ℕ} (G : PairingData ι H T) (x : JetWord ι H)
    (μ : Mom H) : Wave.WaveIn G.odd H :=
  Wave.waveClass G.odd H
    (AddMonoidAlgebra.single μ ((G.fields.letters x.label).realize (tensorJets x.jet)))

/-- A finite sum of words times plane waves, with coefficients in the ideal, of total parity `d`. -/
structure WaveSum {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T)
    (P : Parameters R) (d : ℕ) where
  Index : Type
  finite : Fintype Index
  word : Index → JetWord ι H
  momentum : Index → Mom H
  parity : Index → ℕ
  coeff : Index → R
  degree_eq : ∀ i, (-1 : ℂ) ^ (degree G.odd (word i) + parity i) = (-1 : ℂ) ^ d
  mem : ∀ i, coeff i ∈ P.ideal
  homogeneous : ∀ i, P.parity (coeff i) = (-1 : ℂ) ^ parity i • coeff i

attribute [instance] WaveSum.finite

namespace WaveSum

section Bulk

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-- The value of the sum. -/
def value (X : WaveSum G P d) : Wave.WaveIn G.odd H ⊗[ℂ] R :=
  ∑ i, G.waveWord (X.word i) (X.momentum i) ⊗ₜ[ℂ] X.coeff i

/-- A coupling without plane waves. -/
def constant {g : G.SpaceAt P d} (B : Presentation G P d g) : WaveSum G P d where
  Index := B.Index
  finite := B.finite
  word := B.word
  momentum _ := 0
  parity := B.parity
  coeff := B.coeff
  degree_eq := B.degree_eq
  mem := B.mem
  homogeneous := B.homogeneous

/-- The terms of the vector field with `k+2` inputs. -/
def etaOrder (X : WaveSum G P d) (ℏ : R) (k : ℕ) : Wave.WaveIn G.odd H ⊗[ℂ] R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → X.Index,
    G.waveBracket (X.word ∘ e) (X.momentum ∘ e) (X.parity ∘ e) (X.coeff ∘ e) ℏ

/-- **The vector field on couplings with plane waves**, for a theory without a defect. -/
def eta (X : WaveSum G P (H+T)) : Wave.WaveIn G.odd H ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), X.etaOrder (P.withLoop (loopSign (H+T))).hbar k

/-- The coupling `X + θ Z`. -/
def shift (X : WaveSum G P (H+T)) (Z : WaveSum G P (H+T+1)) : WaveSum G P.extend (H+T) where
  Index := X.Index ⊕ Z.Index
  finite := inferInstance
  word := Sum.elim X.word Z.word
  momentum := Sum.elim X.momentum Z.momentum
  parity := shiftedDegree X.parity Z.parity
  coeff := G.extendCoeff P X.coeff Z.word Z.coeff
  degree_eq := G.shift_parity X.word X.parity Z.word Z.parity X.degree_eq Z.degree_eq
  mem := G.extendCoeff_mem P X.coeff Z.word Z.coeff X.mem
  homogeneous := G.extendCoeff_eigen P X.parity X.coeff Z.word Z.parity Z.coeff X.homogeneous
    Z.homogeneous

end Bulk

section Line

open Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s d p : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (X : WaveSum G P d) (Y : WaveSum (theory G.odd A r) P p) (χ : Orientation) (hc : 0 < r+s)

/-- A momentum along the defect as a momentum of the bulk. -/
def _root_.HTProof.Pairing.Wave.fromDefect (r : ℕ) (ν : Mom h) : Mom (h+r) := Fin.append ν 0

/-- The graphs with vertices in the bulk and on the defect, for one tuple of words. -/
def mixedTuple (e : Fin (n+1) → X.Index ⊕ Y.Index) :
    Wave.WaveIn (theory G.odd A r).odd h ⊗[ℂ] R :=
  if hm : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty then
    mixedWave G A (Defect.marked e) hm.1 hm.2 hc χ P.hbar
      (Sum.elim (Defect.Intrinsic.bulkWord κ ∘ X.word) (defectWord ∘ Y.word) ∘ e)
      (Sum.elim X.parity Y.parity ∘ e) (Sum.elim X.coeff Y.coeff ∘ e)
      (Sum.elim X.momentum (Wave.fromDefect r ∘ Y.momentum) ∘ e)
  else 0

/-- The sum over the graphs with vertices in the bulk and on the defect. -/
def mixedEta : Wave.WaveIn (theory G.odd A r).odd h ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → X.Index ⊕ Y.Index, mixedTuple X Y χ hc e

/-- **The vector field on couplings with plane waves on the defect.** -/
def lineEta (Y : WaveSum (theory G.odd A r) P (h+t)) :
    Wave.WaveIn (theory G.odd A r).odd h ⊗[ℂ] R :=
  Y.eta + (-1 : ℂ) ^ (h+t) • mixedEta X Y (masterOrientation h t r s) hc

end Line

end WaveSum
end HTProof.Pairing
end
