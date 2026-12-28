module

public import HTProof.Examples.Consistency

/-!
# Theories with a superpotential

Layer D, statement D6 of `SPEC.md`. Let `X^a` be fields of any parities, with momenta `b_a`. Every
density `W` in the jets of the fields `X`, of the parity of `H+T`, defines a theory in every
dimension `H+T ≥ 1`, because no two letters of `W` can be paired (`superpotential`).

For even fields and `H+T` even this includes any polynomial `W(X)` (`landauGinzburg`):
`(H,T) = (0,2)` is the Landau–Ginzburg B-model, `(1,1)` the holomorphic-topological twist of
three-dimensional `N=2` chiral multiplets with superpotential `W`, and `(2,0)` the holomorphic
twist of four-dimensional `N=1` chiral multiplets with superpotential `W`. The target is a vector
space, and the twists are not formalized.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator MvPolynomial
open scoped Classical

variable {κ : Type} [Fintype κ] {H T : ℕ} {o : κ → Bool}

/-- The density `W`, without terms in the momenta. -/
def potentialData {W : Alg (cotangentOdd H T o) H} (hW : W ∈ baseJets H T o)
    (hp : Homogeneous _ (H + T) W) : MomentumData H T o where
  Q _ := 0
  W := W
  baseQ _ := zero_mem _
  baseW := hW
  parityQ _ := Homogeneous.zero
  parityW := hp

section Data

variable {W : Alg (cotangentOdd H T o) H} (hW : W ∈ baseJets H T o) (hp : Homogeneous _ (H + T) W)

omit [Fintype κ] in
/-- Without terms in the momenta the charge vanishes. -/
theorem potentialData_charge (x : Alg (cotangentOdd H T o) H) :
    (potentialData hW hp).charge x = 0 := by
  induction x using Operator.induction with
  | c z => exact MomentumData.charge_scalar _ z
  | j i p =>
    rcases i with a | a
    · exact ((potentialData hW hp).charge_jet a p).trans (map_zero _)
    · exact MomentumData.charge_momentum _ a p
  | mul x y hx hy => rw [MomentumData.charge_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem potentialData_density : (potentialData hW hp).density = W := by
  simp [MomentumData.density, potentialData]

end Data

/-- A density in the fields `X` alone defines a theory in every dimension. -/
theorem superpotential (hd : 0 < H + T) {W : Alg (cotangentOdd H T o) H}
    (hW : W ∈ baseJets H T o) (hp : Homogeneous _ (H + T) W) : (cotangent H T o).Consistent W := by
  have h := (potentialData hW hp).consistent_lowering hd (fun _ => 0) (fun _ => zero_mem _)
    (fun _ => potentialData_charge hW hp _) (by rw [potentialData_charge, map_zero])
  rwa [potentialData_density] at h

omit [Fintype κ] in
/-- The jets of order zero of even fields commute. -/
theorem even_commute (i j : κ) :
    jet (cotangentOdd H T fun _ : κ => false) (.inl i) 0 * jet _ (.inl j) 0 =
      jet _ (.inl j) 0 * jet _ (.inl i) (0 : Fin H → ℕ) := by
  rw [commute]
  change (1 : ℂ) • _ = _
  rw [one_smul]

/-- A polynomial in even fields, without derivatives. -/
def evenPolynomial (H T : ℕ) :
    MvPolynomial κ ℂ →ₐ[ℂ] Alg (cotangentOdd H T fun _ : κ => false) H :=
  centralEval (fun i => jet _ (.inl i) 0) even_commute

/-- **Landau–Ginzburg theories.** Even fields with any polynomial superpotential define a theory
if `H+T` is even and positive. -/
theorem landauGinzburg (hd : 0 < H + T) (he : Even (H + T)) (W : MvPolynomial κ ℂ) :
    (cotangent H T fun _ : κ => false).Consistent (evenPolynomial H T W) := by
  refine superpotential hd ?_ ?_
  · refine Algebra.adjoin_mono ?_ (centralEval_mem _ even_commute W)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, 0, rfl⟩
  · refine Homogeneous.congr (k := 0) (by rw [pow_zero, he.neg_one_pow]) ?_
    change reflectFields _ H _ = _
    rw [pow_zero, one_smul]
    exact fixed_centralEval _ even_commute (reflectFields _ H) (fun i => by
      rw [reflect_jet]
      change (1 : ℂ) • _ = _
      rw [one_smul]) W

end HTProof.Pairing.Examples
end
