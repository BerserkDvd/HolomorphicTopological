module

public import HTProof.Fields.InteractionMaps
public import HTProof.Fields.OperatorDerivations
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Relabelling and rescaling fields

Layer F, F2. A parity-preserving substitution of letters acts on
operators and descends to interactions. An injective relabelling has a
left inverse obtained by setting the additional letters to zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open scoped Classical

open Operator TensorProduct Operator.PairingData

section Letters

variable {ι ι' : Type} {odd : ι → Bool} {odd' : ι' → Bool} {f : ι → ι'}
  (hf : ∀ i, odd' (f i) = odd i) {H k : ℕ}

/-- The algebra map which replaces the letters `φ^i` by `φ^(f i)`, for a map `f` of the labels which
preserves the parity. -/
def mapLetters : Alg odd H →ₐ[ℂ] Alg odd' H :=
  Operator.lift odd (fun i p => jet odd' (f i) p) fun i j p q => by
    have h := commute odd' (f i) (f j) p q
    rwa [exchange, hf, hf] at h

theorem mapLetters_jet (i : ι) (p : Fin H → ℕ) :
    mapLetters hf (jet odd i p) = jet odd' (f i) p := lift_jet _ _ _ _ _

theorem mapLetters_derivative (a : Fin H) (x : Alg odd H) :
    mapLetters hf ((derivatives odd H).D a x) = (derivatives odd' H).D a (mapLetters hf x) := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p => rw [step, mapLetters_jet, mapLetters_jet, step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem mapLetters_iterD (p : Fin H → ℕ) (x : Alg odd H) :
    mapLetters hf (iterD odd p x) = iterD odd' p (mapLetters hf x) := by
  induction p using orders_induction with
  | zero => rw [iterD_zero, iterD_zero]
  | step p a ih => rw [iterD_step, mapLetters_derivative, ih, iterD_step]

theorem reflect_mapLetters (x : Alg odd H) :
    reflectFields odd' H (mapLetters hf x) = mapLetters hf (reflectFields odd H x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [mapLetters_jet, reflect_jet, reflect_jet, map_smul, mapLetters_jet, fieldSign, fieldSign,
      hf]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Polynomials in the jets of the letters from `S` become polynomials in the jets of the letters
from `S'`, if `f` maps `S` to `S'`. -/
theorem mapLetters_adjoin {S : Set ι} {S' : Set ι'} (hS : ∀ i ∈ S, f i ∈ S') {x : Alg odd H}
    (hx : x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet odd i p = y}) :
    mapLetters hf x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S', ∃ p, jet odd' i p = y} := by
  have h := (Subalgebra.mem_map (f := mapLetters hf)).mpr ⟨x, hx, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨i, hi, p, rfl⟩, rfl⟩
  exact ⟨f i, hS i hi, p, (mapLetters_jet hf i p).symm⟩

section Injective

variable (hi : Function.Injective f)

/-- The left inverse of `mapLetters`: the letters which are not of the form `φ^(f i)` become
zero. -/
def dropLetters : Alg odd' H →ₐ[ℂ] Alg odd H :=
  Operator.lift odd' (fun i p => Function.extend f (fun i => jet odd i p) 0 i) fun i j p q => by
    by_cases h1 : ∃ a, f a = i
    · by_cases h2 : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := h1
        obtain ⟨c, rfl⟩ := h2
        simp only [hi.extend_apply]
        rw [commute, exchange, exchange, hf, hf]
      · simp [Function.extend_apply' _ _ _ h2]
    · simp [Function.extend_apply' _ _ _ h1]

theorem dropLetters_jet (i : ι) (p : Fin H → ℕ) :
    dropLetters hf hi (jet odd' (f i) p) = jet odd i p :=
  (lift_jet _ _ _ _ _).trans (hi.extend_apply _ _ i)

theorem dropLetters_other {i : ι'} (h : ¬∃ a, f a = i) (p : Fin H → ℕ) :
    dropLetters hf hi (jet odd' i p) = 0 :=
  (lift_jet _ _ _ _ _).trans (Function.extend_apply' _ _ _ h)

theorem dropLetters_map (x : Alg odd H) : dropLetters hf hi (mapLetters hf x) = x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [mapLetters_jet, dropLetters_jet]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem dropLetters_derivative (a : Fin H) (x : Alg odd' H) :
    dropLetters hf hi ((derivatives odd' H).D a x) =
      (derivatives odd H).D a (dropLetters hf hi x) := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step]
    by_cases h : ∃ a, f a = i
    · obtain ⟨i, rfl⟩ := h
      rw [dropLetters_jet, dropLetters_jet, step]
    · rw [dropLetters_other hf hi h, dropLetters_other hf hi h, map_zero]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

include hi

theorem mapLetters_injective : Function.Injective (mapLetters (H := H) hf) :=
  Function.LeftInverse.injective (dropLetters_map hf hi)

theorem mapLetters_homogeneous {x : Alg odd H} :
    Homogeneous odd' k (mapLetters hf x) ↔ Homogeneous odd k x := by
  rw [Homogeneous, Homogeneous, reflect_mapLetters, ← map_smul]
  exact (mapLetters_injective hf hi).eq_iff

theorem mapLetters_adjoin_iff {S : Set ι'} {x : Alg odd H} :
    mapLetters hf x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet odd' i p = y} ↔
      x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ f ⁻¹' S, ∃ p, jet odd i p = y} := by
  refine ⟨fun hx => ?_, mapLetters_adjoin hf fun _ h => h⟩
  have h := (Subalgebra.mem_map (f := dropLetters hf hi)).mpr ⟨_, hx, rfl⟩
  rw [AlgHom.map_adjoin, dropLetters_map] at h
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨_, ⟨i, hi', p, rfl⟩, rfl⟩
  by_cases h1 : ∃ a, f a = i
  · obtain ⟨i, rfl⟩ := h1
    rw [dropLetters_jet]
    exact Algebra.subset_adjoin ⟨i, hi', p, rfl⟩
  · rw [dropLetters_other hf hi h1]
    exact zero_mem _

end Injective

end Letters

section Classes

variable {ι ι' : Type} {H T T' : ℕ} {G : PairingData ι H T} {G' : PairingData ι' H T'}

/-- An algebra map which commutes with the derivatives maps operators of class zero to operators of
class zero. -/
theorem map_class (Φ : Alg G.odd H →ₐ[ℂ] Alg G'.odd H) (hΦ : ∀ a x,
    Φ ((derivatives G.odd H).D a x) = (derivatives G'.odd H).D a (Φ x)) {x : Alg G.odd H}
    (hx : G.localClass x = 0) : G'.localClass (Φ x) = 0 :=
  G.localClass_detect (G'.localClass ∘ₗ Φ.toLinearMap)
    (fun a y => (congrArg _ (hΦ a y)).trans (PairingData.localClass_derivative _ a _))
    ((congrArg _ (map_one Φ)).trans (by simpa using G'.localClass_scalar 1)) hx

/-- Additional letters make no difference for the total derivatives. -/
theorem mapLetters_class {f : ι → ι'} (hf : ∀ i, G'.odd (f i) = G.odd i)
    (hi : Function.Injective f) {x : Alg G.odd H} :
    G'.localClass (mapLetters hf x) = 0 ↔ G.localClass x = 0 := by
  refine ⟨fun h => ?_, map_class _ (mapLetters_derivative hf)⟩
  have h1 := map_class (G := G') (G' := G) (dropLetters hf hi) (dropLetters_derivative hf hi) h
  rwa [dropLetters_map] at h1

end Classes

/-- **A map of the letters**: the letter `φ^i` goes to the multiple `scale i` of the letter
`φ^(label i)`, which has the same parity. -/
@[ext] structure LetterMap {ν μ : Type} (o : ν → Bool) (o' : μ → Bool) where
  label : ν → μ
  scale : ν → ℂ
  odd_eq : ∀ i, o' (label i) = o i

namespace LetterMap

variable {ν μ ω R : Type} {o : ν → Bool} {o' : μ → Bool} {o'' : ω → Bool} {H T : ℕ}

/-! ### Local operators -/

section Operators

variable (L : LetterMap o o')

/-- **The homomorphism of the algebras of local operators.** -/
def alg : Alg o H →ₐ[ℂ] Alg o' H :=
  Operator.lift o (fun i p => L.scale i • jet o' (L.label i) p) fun i j p q => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Operator.commute, exchange, exchange, L.odd_eq,
      L.odd_eq, smul_comm, mul_comm (L.scale i)]

theorem alg_jet (i : ν) (p : Fin H → ℕ) :
    L.alg (jet o i p) = L.scale i • jet o' (L.label i) p := lift_jet _ _ _ i p

/-- The homomorphism commutes with the derivatives. -/
theorem alg_derivative (a : Fin H) (x : Alg o H) :
    L.alg ((derivatives o H).D a x) = (derivatives o' H).D a (L.alg x) := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p => rw [step, alg_jet, alg_jet, map_smul, step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem alg_iterD (p : Fin H → ℕ) (x : Alg o H) : L.alg (iterD o p x) = iterD o' p (L.alg x) := by
  induction p using orders_induction with
  | zero => rw [iterD_zero, iterD_zero]
  | step p a ih => rw [iterD_step, alg_derivative, ih, iterD_step]

/-- The homomorphism commutes with the parity. -/
theorem reflect_alg (x : Alg o H) :
    reflectFields o' H (L.alg x) = L.alg (reflectFields o H x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [alg_jet, map_smul, reflect_jet, reflect_jet, map_smul, alg_jet, fieldSign, fieldSign,
      L.odd_eq, smul_comm]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem alg_homogeneous {k : ℕ} {x : Alg o H} (hx : Homogeneous o k x) :
    Homogeneous o' k (L.alg x) := by
  rw [Homogeneous, reflect_alg, hx, map_smul]

/-- Two maps of the letters one after the other. -/
def comp (L' : LetterMap o' o'') (L : LetterMap o o') : LetterMap o o'' where
  label := L'.label ∘ L.label
  scale i := L.scale i * L'.scale (L.label i)
  odd_eq i := (L'.odd_eq _).trans (L.odd_eq i)

theorem alg_comp (L' : LetterMap o' o'') (x : Alg o H) :
    (L'.comp L).alg x = L'.alg (L.alg x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [alg_jet, alg_jet, map_smul, alg_jet, smul_smul]; rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable (o) in
/-- The map which does not change the letters. -/
def refl : LetterMap o o := ⟨id, fun _ => 1, fun _ => rfl⟩

theorem refl_alg (x : Alg o H) : (refl o).alg x = x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes]
  | j i p => exact (alg_jet _ i p).trans (one_smul ℂ _)
  | mul x y hx hy => rw [map_mul, hx, hy]
  | add x y hx hy => rw [map_add, hx, hy]

end Operators

/-! ### Interactions -/

section Interactions

variable {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)

/-- **The map of the interactions.** -/
def onIn : In F.odd H →ₗ[ℂ] In F'.odd H := descendAlg L.alg L.alg_derivative

theorem onIn_class (x : Alg F.odd H) :
    L.onIn (F := F) (F' := F') (F.localClass x) = F'.localClass (L.alg x) :=
  descendAlg_class _ _ x

/-- The map of the interactions commutes with the parity. -/
theorem onIn_reflect : (L.onIn (F := F) (F' := F')).comp (reflectIn F.odd H) =
    (reflectIn F'.odd H).comp (L.onIn (F := F) (F' := F')) :=
  LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := F.localClass_surjective x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, F.reflect_localClass, onIn_class, onIn_class,
      F'.reflect_localClass, reflect_alg]

/-- **The pairings are preserved.** -/
def Preserves (F : PairingData ν H T) (F' : PairingData μ H T) (L : LetterMap F.odd F'.odd) :
    Prop :=
  ∀ i j, L.scale i * L.scale j * F'.pair (L.label i) (L.label j) = F.pair i j

theorem refl_preserves (F : PairingData ν H T) : (refl F.odd).Preserves F F := fun _ _ => by
  change (1 : ℂ) * 1 * F.pair _ _ = _
  rw [one_mul, one_mul]
  rfl

theorem refl_onIn (x : In F.odd H) : (refl F.odd).onIn (F := F) (F' := F) x = x := by
  obtain ⟨x, rfl⟩ := F.localClass_surjective x
  rw [onIn_class, refl_alg]

end Interactions

/-! ### Two maps one after the other -/

section Composition

variable [Ring R] [Algebra ℂ R] {F : PairingData ν H T} {F' : PairingData μ H T}
  {F'' : PairingData ω H T}

/-- Two maps of the letters one after the other. -/
theorem onIn_comp (L' : LetterMap F'.odd F''.odd) (L : LetterMap F.odd F'.odd)
    (x : In F.odd H) : (L'.comp L).onIn (F := F) (F' := F'') x =
      L'.onIn (F := F') (F' := F'') (L.onIn (F := F) (F' := F') x) := by
  obtain ⟨x, rfl⟩ := F.localClass_surjective x
  rw [LetterMap.onIn_class,
    LetterMap.onIn_class, LetterMap.onIn_class, LetterMap.alg_comp]

/-- The composition of two maps of the letters on operators with coefficients in the parameters. -/
theorem alg_comp_tensor (L' : LetterMap o' o'') (L : LetterMap o o') (A : Alg o H ⊗[ℂ] R) :
    (L'.comp L).alg.toLinearMap.rTensor R A =
      L'.alg.toLinearMap.rTensor R (L.alg.toLinearMap.rTensor R A) := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact congrArg (fun u : Alg o H →ₗ[ℂ] Alg o'' H => u.rTensor R A)
    (LinearMap.ext fun x => alg_comp _ _ _)

/-- Two maps of the letters one after the other, on interactions with coefficients. -/
theorem onIn_comp_tensor (L' : LetterMap F'.odd F''.odd) (L : LetterMap F.odd F'.odd)
    (X : In F.odd H ⊗[ℂ] R) : ((L'.comp L).onIn (F := F) (F' := F'')).rTensor R X =
      (L'.onIn (F := F') (F' := F'')).rTensor R ((L.onIn (F := F) (F' := F')).rTensor R X) := by
  have h : (L'.comp L).onIn (F := F) (F' := F'') = L'.onIn (F := F') (F' := F'') ∘ₗ
      L.onIn (F := F) (F' := F') := LinearMap.ext (LetterMap.onIn_comp L' L)
  rw [h, LinearMap.rTensor_comp]
  rfl

end Composition

end LetterMap

end HTProof.Pairing
end
