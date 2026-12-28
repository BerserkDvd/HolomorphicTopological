module

public import HTProof.Fields.Derivatives
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.Abel

/-!
# Local operators and holomorphic derivatives

Layer F, statement F2. In a homogeneous basis, take the free
associative algebra on all holomorphic jets and impose the signed
commutation relations. Substituting the next jet as a square-zero
increment defines an even derivative on this algebra. These
derivatives commute and have zero constant term.
-/

@[expose] public section

noncomputable section

namespace HTProof.Pairing.Operator

variable {ι : Type} (odd : ι → Bool) (H : ℕ)

abbrev Jet (ι : Type) (H : ℕ) := ι × (Fin H → ℕ)

def exchange (i j : ι) : ℂ := if odd i = true ∧ odd j = true then -1 else 1

inductive Relation : FreeAlgebra ℂ (Jet ι H) → FreeAlgebra ℂ (Jet ι H) → Prop
  | swap (i j : ι) (p q : Fin H → ℕ) : Relation
      (FreeAlgebra.ι ℂ (i,p) * FreeAlgebra.ι ℂ (j,q))
      (exchange odd i j • (FreeAlgebra.ι ℂ (j,q) * FreeAlgebra.ι ℂ (i,p)))

/-- **The algebra of the local operators at a point**: the polynomials in the letters and their
holomorphic derivatives, with the constants. Nothing is divided out. The operators without constant
term are the augmentation ideal `Op` of `Interactions.lean`, the densities of interactions. -/
def Alg := RingQuot (Relation odd H)

instance : Ring (Alg odd H) := inferInstanceAs (Ring (RingQuot (Relation odd H)))

instance : Algebra ℂ (Alg odd H) := inferInstanceAs (Algebra ℂ (RingQuot (Relation odd H)))

variable {H}

/-- The letter `i` with the holomorphic derivatives `p`. -/
def jet (i : ι) (p : Fin H → ℕ) : Alg odd H :=
  RingQuot.mkAlgHom ℂ (Relation odd H) (FreeAlgebra.ι ℂ (i,p))

theorem commute (i j : ι) (p q : Fin H → ℕ) :
    jet odd i p * jet odd j q = exchange odd i j • (jet odd j q * jet odd i p) := by
  simpa only [jet, map_mul, map_smul] using!
    RingQuot.mkAlgHom_rel ℂ (s := Relation odd H) (.swap i j p q)

variable {A : Type} [Ring A] [Algebra ℂ A]

def lift (f : ι → (Fin H → ℕ) → A)
    (h : ∀ i j p q, f i p * f j q = exchange odd i j • (f j q * f i p)) :
    Alg odd H →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Function.uncurry f), by
    intro x y hxy
    cases hxy with
    | swap i j p q => simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        Function.uncurry_apply_pair] using h i j p q⟩

theorem lift_jet (f : ι → (Fin H → ℕ) → A)
    (h : ∀ i j p q, f i p * f j q = exchange odd i j • (f j q * f i p))
    (i : ι) (p : Fin H → ℕ) : lift odd f h (jet odd i p) = f i p := by
  erw [lift, jet, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem induction {P : Alg odd H → Prop} (c : ∀ z : ℂ, P (algebraMap ℂ _ z))
    (j : ∀ i p, P (jet odd i p)) (mul : ∀ x y, P x → P y → P (x*y))
    (add : ∀ x y, P x → P y → P (x+y)) (x : Alg odd H) : P x := by
  obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Relation odd H) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact c _
  | grade1 z => exact j z.1 z.2
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

variable (H)

def constant : Alg odd H →ₐ[ℂ] ℂ :=
  lift odd (fun _ _ => 0) (by simp)

variable {H}

theorem constant_jet (i : ι) (p : Fin H → ℕ) : constant odd H (jet odd i p) = 0 :=
  lift_jet _ _ _ _ _

open TrivSqZeroExt

def increment (a : Fin H) (i : ι) (p : Fin H → ℕ) :
    TrivSqZeroExt (Alg odd H) (Alg odd H) :=
  (jet odd i p, jet odd i (p + Pi.single a 1))

def shift (a : Fin H) : Alg odd H →ₐ[ℂ] TrivSqZeroExt (Alg odd H) (Alg odd H) :=
  lift odd (increment odd a) (by
    intro i j p q
    apply TrivSqZeroExt.ext
    · rw [fst_mul, fst_smul, fst_mul]
      exact commute odd i j p q
    · rw [snd_mul, snd_smul, snd_mul, op_smul_eq_mul, op_smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change jet odd i p * jet odd j (q + Pi.single a 1) +
        jet odd i (p + Pi.single a 1) * jet odd j q = exchange odd i j •
        (jet odd j q * jet odd i (p + Pi.single a 1) + jet odd j (q + Pi.single a 1) * jet odd i p)
      rw [commute odd i j, commute odd i j, smul_add, add_comm])

theorem shift_fst (a : Fin H) (x : Alg odd H) : (shift odd a x).fst = x := by
  induction x using induction odd with
  | c z => rw [AlgHom.commutes]; rfl
  | j i p => rw [shift, lift_jet]; rfl
  | mul x y hx hy => rw [map_mul, fst_mul, hx, hy]
  | add x y hx hy => rw [map_add, fst_add, hx, hy]

def derivatives (H : ℕ) : Derivatives H (Alg odd H) where
  D a :=
    { toFun := fun x => (shift odd a x).snd
      map_add' := fun x y => by rw [map_add, snd_add]
      map_smul' := fun c x => by rw [map_smul, snd_smul, RingHom.id_apply] }
  leibniz a x y := by
    change (shift odd a (x*y)).snd = (shift odd a x).snd * y + x * (shift odd a y).snd
    rw [map_mul, snd_mul, shift_fst, shift_fst, op_smul_eq_mul, smul_eq_mul, add_comm]

theorem step (i : ι) (p : Fin H → ℕ) (a : Fin H) :
    (derivatives odd H).D a (jet odd i p) = jet odd i (p + Pi.single a 1) := by
  change (shift odd a (jet odd i p)).snd = _
  rw [shift, lift_jet]
  rfl

theorem derivative_scalar (a : Fin H) (z : ℂ) :
    (derivatives odd H).D a (algebraMap ℂ _ z) = 0 := by
  change (shift odd a (algebraMap ℂ _ z)).snd = 0
  rw [AlgHom.commutes]
  rfl

theorem constant_derivative (a : Fin H) (x : Alg odd H) :
    constant odd H ((derivatives odd H).D a x) = 0 := by
  induction x using induction odd with
  | c z => rw [derivative_scalar, map_zero]
  | j i p => rw [step, constant_jet]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero, zero_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]

theorem derivatives_commute (a b : Fin H) (x : Alg odd H) :
    (derivatives odd H).D a ((derivatives odd H).D b x) =
      (derivatives odd H).D b ((derivatives odd H).D a x) := by
  induction x using induction odd with
  | c z => simp only [derivative_scalar, map_zero]
  | j i p => rw [step, step, step, step, add_right_comm]
  | mul x y hx hy => simp only [Derivatives.leibniz, map_add, hx, hy]; abel
  | add x y hx hy => simp only [map_add, hx, hy]

end HTProof.Pairing.Operator
end
