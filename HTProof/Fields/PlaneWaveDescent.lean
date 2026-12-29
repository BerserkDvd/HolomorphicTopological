module

public import HTProof.Fields.PlaneWaveLine
public import HTProof.Fields.PlaneWaveLifts

/-!
# The vector field on couplings with plane waves is well defined

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). A coupling with plane waves is an
element of the direct sum of the spaces `In_μ`, tensored with the parameters. It can be written in
many ways as a finite sum of words times plane waves. The vector field depends only on the coupling
(`WaveSum.eta_congr`, and `WaveSum.lineEta_congr` for a defect). In particular the terms
`(∂_j + μ_j) O e^(μ·x)`, which are total derivatives, do not contribute. This is the sesquilinearity
of the `λ`-brackets (see `PlaneWaves.lean`).

For the proof lift the two sums to couplings with background letters. The plane-wave value of their
difference is zero. By `Wave.Lift.kernel` the difference has a presentation whose bodies are also
the bodies of a presentation of zero. So it does not change the plane-wave value of the vector
field.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

namespace Wave
variable {ι S : Type} {H T : ℕ}

/-- The theory `G` with a background letter for each element of `S`. -/
theorem background_sources (G : PairingData ι H T) :
    Background (G.withSources fun _ : S => false) G (id : ι ⊕ S → ι ⊕ S) where
  odd_eq i := by rcases i with i | i <;> rfl
  pair_eq i j := by rcases i with i | i <;> rcases j with j | j <;> rfl

/-- One background letter for each momentum. -/
def sourceLift (ι : Type) (H : ℕ) :
    Lift (id : ι ⊕ Mom H → ι ⊕ Mom H) (fun _ => 1) (id : Mom H → Mom H) where
  letter := .inl
  letter_eq _ := rfl
  wave := .inr
  source := id
  wave_eq _ := rfl
  amplitude _ := rfl
  momentum _ := rfl

open Defect.Intrinsic in
/-- The restrictions to the defect of the background letters with momenta along the defect. -/
def lineLift (ι κ : Type) (h r : ℕ) :
    Lift (lineLabel : Label (ι ⊕ Mom (h+r)) κ r → Label ι κ r ⊕ Mom (h+r) × (Fin r → ℕ))
      (lineAmplitude (fun _ => 1) (id : Mom (h+r) → Mom (h+r))) (lineMomentum id) where
  letter
    | .inl (i, b) => .inl (.inl i, b)
    | .inr k => .inr k
  letter_eq i := by rcases i with ⟨i, b⟩ | k <;> rfl
  wave ν := .inl (.inr (fromDefect r ν), 0)
  source ν := (fromDefect r ν, 0)
  wave_eq _ := rfl
  amplitude ν := by simp [lineAmplitude]
  momentum ν := funext fun j => Fin.append_left _ _ j

end Wave

namespace WaveSum
open Wave

section Bulk

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-- **The vector field is well defined on couplings with plane waves.** In particular total
derivatives `(∂ + μ) O e^(μ·x)` do not contribute. -/
theorem eta_congr (hG : G.fields.Compatible) (hd : 0 < H+T) {X X' : WaveSum G P (H+T)}
    (h : X.value = X'.value) : X.eta = X'.eta := by
  let hb := background_sources (S := Mom H) G
  have hF := G.sources_compatible (fun _ : Mom H => false) hG
  obtain ⟨f, B, hB, -⟩ := (sourceLift ι H).exists_lift hb X
  obtain ⟨f', B', hB', -⟩ := (sourceLift ι H).exists_lift hb X'
  obtain ⟨B₀, X₀, B₁, h0, h1⟩ := (sourceLift ι H).kernel hb (f - f') (by
    rw [show (f - f').val = f.val - f'.val from rfl, map_sub, ← hB.value_eq hb, ← hB'.value_eq hb,
      h, sub_self])
  obtain ⟨B₂, h2⟩ := hB'.append h0
  obtain ⟨B₃, h3⟩ := hB'.append h1
  rw [hB.eta_eq hb hF hd, hB'.eta_eq hb hF hd, ← add_sub_cancel f' f, ← h2.eta_eq hb hF hd,
    h3.eta_eq hb hF hd, add_zero]

end Bulk

section Line
open Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **The vector field on the defect is well defined on couplings with plane waves.** -/
theorem lineEta_congr (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) {X X' : WaveSum G P (h+r+(t+s))} {Y Y' : WaveSum (theory G.odd A r) P (h+t)}
    (hX : X.value = X'.value) (hY : Y.value = Y'.value) :
    X.lineEta hc Y = X'.lineEta hc Y' := by
  let hb := background_sources (S := Mom (h+r)) G
  let hl := background_line (S := Mom (h+r)) (r := r) G A
  obtain ⟨f, B, hB, -⟩ := (sourceLift ι (h+r)).exists_lift hb X
  obtain ⟨f', B', hB', -⟩ := (sourceLift ι (h+r)).exists_lift hb X'
  obtain ⟨d, E, hE, -⟩ := (lineLift ι κ h r).exists_lift hl Y
  obtain ⟨d', E', hE', -⟩ := (lineLift ι κ h r).exists_lift hl Y'
  obtain ⟨B₀, X₀, B₁, h0, h1⟩ := (sourceLift ι (h+r)).kernel hb (f - f') (by
    rw [show (f - f').val = f.val - f'.val from rfl, map_sub, ← hB.value_eq hb, ← hB'.value_eq hb,
      hX, sub_self])
  obtain ⟨E₀, Y₀, E₁, k0, k1⟩ := (lineLift ι κ h r).kernel hl (d - d') (by
    rw [show (d - d').val = d.val - d'.val from rfl, map_sub, ← hE.value_eq hl, ← hE'.value_eq hl,
      hY, sub_self])
  obtain ⟨B₂, h2⟩ := hB'.append h0
  obtain ⟨B₃, h3⟩ := hB'.append h1
  obtain ⟨E₂, k2⟩ := hE'.append k0
  obtain ⟨E₃, k3⟩ := hE'.append k1
  rw [line_bodies hA hd hc hB hE, line_bodies hA hd hc hB' hE', ← add_sub_cancel f' f,
    ← add_sub_cancel d' d, ← line_bodies hA hd hc h2 k2, line_bodies hA hd hc h3 k3, add_zero,
    add_zero]

end Line

section Shift

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T} {P : Parameters R}

/-- The shift depends only on the values of the two sums. -/
theorem shift_value (X : WaveSum G P (H+T)) (Z : WaveSum G P (H+T+1)) :
    (X.shift Z).value = (base P.parity).toLinearMap.lTensor _ X.value +
      (-1 : ℂ) ^ (H+T+1) • ((LinearMap.mulLeft ℂ (gen P.parity)).comp
        ((base P.parity).comp P.parity).toLinearMap).lTensor _ Z.value := by
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [value, map_sum]
    rfl
  · rw [value, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul, ← tmul_smul]
    refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
    change (-1 : ℂ) ^ degree G.odd (Z.word i) • (gen P.parity * base P.parity (Z.coeff i)) =
      (-1 : ℂ) ^ (H+T+1) • (gen P.parity * base P.parity (P.parity (Z.coeff i)))
    rw [Z.homogeneous, map_smul, mul_smul_comm, smul_smul, ← Z.degree_eq i, pow_add, mul_assoc,
      negOne_sq, mul_one]

end Shift

end WaveSum

end HTProof.Pairing
end
