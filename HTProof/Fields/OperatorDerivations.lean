module

public import HTProof.Fields.JetProducts
public import HTProof.Fields.OperatorParity
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

/-!
# Graded derivations of the algebra of jets

Layer F, statement F2. An element is homogeneous of degree k when the
parity involution multiplies it by (-1)^k. Homogeneous elements commute
up to the sign of the product of their degrees. Prescribe a homogeneous
value for each jet, with the degree of the jet shifted by k. Upper
triangular matrices over the jet algebra extend these values to a
derivation of parity k. It commutes with the total derivatives when
the prescribed values do. If k is odd and the derivation kills the
prescribed values, then its square is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

variable {ι : Type} (odd : ι → Bool) {H k l : ℕ} {x y : Alg odd H}

theorem fieldSign_eq (i : ι) : fieldSign odd i = (-1 : ℂ)^(odd i).toNat := by
  unfold fieldSign
  cases odd i <;> simp

theorem exchange_eq (i j : ι) :
    exchange odd i j = (-1 : ℂ)^((odd i).toNat * (odd j).toNat) := by
  unfold exchange
  cases odd i <;> cases odd j <;> simp

/-- The parity involution multiplies `x` by `(-1)^k`. -/
def Homogeneous (k : ℕ) (x : Alg odd H) : Prop := reflectFields odd H x = (-1 : ℂ)^k • x

theorem homogeneous_scalar (z : ℂ) : Homogeneous odd 0 (algebraMap ℂ (Alg odd H) z) := by
  rw [Homogeneous,AlgHom.commutes,pow_zero,one_smul]

theorem homogeneous_jet (i : ι) (p : Fin H → ℕ) :
    Homogeneous odd (odd i).toNat (jet odd i p) := by
  rw [Homogeneous,reflect_jet,fieldSign_eq]

variable {odd}

/-- The constant one is even. -/
theorem homogeneous_one : Homogeneous odd 0 (1 : Alg odd H) := by
  rw [Homogeneous,map_one,pow_zero,one_smul]

namespace Homogeneous

/-- Degrees with the same sign may be exchanged. -/
theorem congr (h : (-1 : ℂ)^k = (-1 : ℂ)^l) (hx : Homogeneous odd k x) :
    Homogeneous odd l x := by
  rw [Homogeneous,← h]
  exact hx

theorem zero : Homogeneous odd k (0 : Alg odd H) := by
  rw [Homogeneous,map_zero,smul_zero]

theorem add (hx : Homogeneous odd k x) (hy : Homogeneous odd k y) :
    Homogeneous odd k (x+y) := by
  rw [Homogeneous,map_add,hx,hy,smul_add]

theorem smul (c : ℂ) (hx : Homogeneous odd k x) : Homogeneous odd k (c • x) := by
  rw [Homogeneous,map_smul,hx,smul_comm]

theorem sum {α : Type*} (s : Finset α) {f : α → Alg odd H}
    (h : ∀ i ∈ s, Homogeneous odd k (f i)) : Homogeneous odd k (∑ i ∈ s, f i) := by
  rw [Homogeneous,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl h

theorem mul (hx : Homogeneous odd k x) (hy : Homogeneous odd l y) :
    Homogeneous odd (k+l) (x*y) := by
  rw [Homogeneous,map_mul,hx,hy,smul_mul_smul_comm,pow_add]

theorem derivative (a : Fin H) (hx : Homogeneous odd k x) :
    Homogeneous odd k ((derivatives odd H).D a x) := by
  rw [Homogeneous,reflect_derivative,hx,map_smul]

end Homogeneous

/-- The degree is defined modulo two. -/
theorem homogeneous_mod : Homogeneous odd (k % 2) x ↔ Homogeneous odd k x := by
  rw [Homogeneous,Homogeneous,← neg_one_pow_eq_pow_mod_two]

variable (odd)

/-- The number of odd letters of a word. -/
def oddLetters (L : List (Jet ι H)) : ℕ := L.countP fun a => odd a.1

theorem oddLetters_nil : oddLetters odd ([] : List (Jet ι H)) = 0 := List.countP_nil

theorem oddLetters_cons (a : Jet ι H) (L : List (Jet ι H)) :
    oddLetters odd (a :: L) = (odd a.1).toNat + oddLetters odd L := by
  rw [oddLetters,List.countP_cons,add_comm]
  cases odd a.1 <;> rfl

/-- The odd letters among the first `i`, counted by their places. -/
theorem oddLetters_take (L : List (Jet ι H)) (i : ℕ) :
    oddLetters odd (L.take i) =
      ∑ j : Fin L.length, if j < i then (odd (L.get j).1).toNat else 0 := by
  induction L generalizing i with
  | nil => rw [List.take_nil]; rfl
  | cons a L ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    cases i with
    | zero => simp [oddLetters_nil]
    | succ i => rw [List.take_succ_cons,oddLetters_cons,ih]; simp

theorem jetProduct_nil : jetProduct odd ([] : List (Jet ι H)) = 1 := rfl

theorem jetProduct_cons (a : Jet ι H) (L : List (Jet ι H)) :
    jetProduct odd (a :: L) = jet odd a.1 a.2 * jetProduct odd L := rfl

theorem homogeneous_jetProduct (L : List (Jet ι H)) :
    Homogeneous odd (oddLetters odd L) (jetProduct odd L) := by
  induction L with
  | nil =>
    rw [oddLetters_nil,jetProduct_nil,← map_one (algebraMap ℂ (Alg odd H))]
    exact homogeneous_scalar odd 1
  | cons a L ih =>
    rw [oddLetters_cons,jetProduct_cons]
    exact (homogeneous_jet odd a.1 a.2).mul ih

/-- The parity involution applied `k` times. -/
def twist (k : ℕ) : Alg odd H →ₐ[ℂ] Alg odd H := reflectFields odd H ^ k

theorem twist_zero (x : Alg odd H) : twist odd 0 x = x := by
  rw [twist,pow_zero,AlgHom.one_apply]

theorem twist_succ (k : ℕ) (x : Alg odd H) :
    twist odd (k+1) x = reflectFields odd H (twist odd k x) := by
  rw [twist,pow_succ',AlgHom.mul_apply]
  rfl

theorem twist_even (hk : Even k) (x : Alg odd H) : twist odd k x = x := by
  obtain ⟨m,rfl⟩ := hk
  induction m with
  | zero => exact twist_zero odd x
  | succ m ih => rw [← add_assoc,twist_succ,add_right_comm,twist_succ,ih,reflect_twice]

theorem twist_odd (hk : Odd k) (x : Alg odd H) :
    twist odd k x = reflectFields odd H x := by
  obtain ⟨m,rfl⟩ := hk
  rw [twist_succ,twist_even odd (even_two_mul m)]

theorem reflect_twist (k : ℕ) (x : Alg odd H) :
    reflectFields odd H (twist odd k x) = twist odd k (reflectFields odd H x) := by
  rw [← twist_succ,twist,pow_succ,AlgHom.mul_apply]
  rfl

theorem twist_derivative (k : ℕ) (a : Fin H) (x : Alg odd H) :
    twist odd k ((derivatives odd H).D a x) = (derivatives odd H).D a (twist odd k x) := by
  induction k with
  | zero => rw [twist_zero,twist_zero]
  | succ k ih => rw [twist_succ,twist_succ,ih,reflect_derivative]

variable {odd}

theorem twist_homogeneous (k : ℕ) (hx : Homogeneous odd l x) :
    twist odd k x = (-1 : ℂ)^(k*l) • x := by
  induction k with
  | zero => rw [twist_zero,zero_mul,pow_zero,one_smul]
  | succ k ih => rw [twist_succ,ih,map_smul,hx,smul_smul,← pow_add,Nat.succ_mul]

theorem mul_jet (y : Alg odd H) (i : ι) (p : Fin H → ℕ) :
    y * jet odd i p = jet odd i p * twist odd (odd i).toNat y := by
  induction y using induction odd with
  | c z => rw [AlgHom.commutes,Algebra.commutes]
  | j j q =>
    rw [commute,twist_homogeneous _ (homogeneous_jet odd j q),exchange_eq,mul_smul_comm,
      mul_comm (odd j).toNat]
  | mul y z hy hz => rw [mul_assoc,hz,← mul_assoc,hy,mul_assoc,map_mul]
  | add y z hy hz => rw [add_mul,hy,hz,map_add,mul_add]

/-- Moving a homogeneous element across `y` twists `y`. -/
theorem homogeneous_move (hx : Homogeneous odd k x) (y : Alg odd H) :
    x * y = twist odd k y * x := by
  induction y using induction odd with
  | c z => rw [AlgHom.commutes,Algebra.commutes]
  | j i p =>
    rw [mul_jet,twist_homogeneous _ hx,twist_homogeneous _ (homogeneous_jet odd i p),
      smul_mul_assoc,mul_smul_comm,mul_comm k]
  | mul y z hy hz => rw [← mul_assoc,hy,mul_assoc,hz,← mul_assoc,map_mul]
  | add y z hy hz => rw [mul_add,hy,hz,map_add,add_mul]

/-- Homogeneous elements commute up to the sign of the product of their degrees. -/
theorem homogeneous_commute (hx : Homogeneous odd k x) (hy : Homogeneous odd l y) :
    x * y = (-1 : ℂ)^(k*l) • (y * x) := by
  rw [homogeneous_move hx,twist_homogeneous k hy,smul_mul_assoc]

variable (odd)

/-- An induction on the number of derivatives. -/
theorem orders_induction {P : (Fin H → ℕ) → Prop} (zero : P 0)
    (step : ∀ p a, P p → P (p + Pi.single a 1)) (p : Fin H → ℕ) : P p := by
  induction h : ∑ a, p a generalizing p with
  | zero =>
    rwa [show p = 0 from funext fun a => Finset.sum_eq_zero_iff.mp h a (Finset.mem_univ a)]
  | succ m ih =>
    obtain ⟨a,-,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne m.succ_ne_zero)
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hp : p = Function.update p a r + Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst b
        simp [hr]
      · simp [hb]
    rw [hp]
    refine step _ _ (ih _ ?_)
    rw [hp] at h
    simpa [Finset.sum_add_distrib] using h

theorem commute_powers (p q : Fin H → ℕ) : Pairwise fun a b =>
    Commute (((derivatives odd H).D a : Module.End ℂ (Alg odd H))^p a)
      (((derivatives odd H).D b : Module.End ℂ (Alg odd H))^q b) := by
  intro a b _
  have h : Commute ((derivatives odd H).D a : Module.End ℂ (Alg odd H))
    ((derivatives odd H).D b) := LinearMap.ext (derivatives_commute odd a b)
  exact h.pow_pow _ _

/-- Differentiate `p a` times in each direction `a`. -/
def iterD (p : Fin H → ℕ) : Alg odd H →ₗ[ℂ] Alg odd H :=
  Finset.univ.noncommProd (fun a => ((derivatives odd H).D a : Module.End ℂ (Alg odd H))^p a)
    ((commute_powers odd p p).set_pairwise _)

theorem iterD_zero (x : Alg odd H) : iterD odd 0 x = x := by
  rw [iterD,Finset.noncommProd_eq_pow_card _ _ _ 1 ?_,one_pow]
  · rfl
  · exact fun a _ => pow_zero _

theorem iterD_add (p q : Fin H → ℕ) (x : Alg odd H) :
    iterD odd p (iterD odd q x) = iterD odd (p+q) x := by
  have h := Finset.noncommProd_mul_distrib _ _ ((commute_powers odd p p).set_pairwise
    (Finset.univ : Finset (Fin H))) ((commute_powers odd q q).set_pairwise _)
    ((commute_powers odd q p).set_pairwise _)
  have hp : iterD odd (p+q) = iterD odd p ∘ₗ iterD odd q :=
    (Finset.noncommProd_congr rfl (fun a _ => pow_add _ _ _) _).trans h
  rw [hp,LinearMap.comp_apply]

theorem iterD_single (a : Fin H) (x : Alg odd H) :
    iterD odd (Pi.single a 1) x = (derivatives odd H).D a x := by
  have hc := commute_powers odd (Pi.single a 1) (Pi.single a 1)
  have he := Finset.noncommProd_eq_pow_card (Finset.univ.erase a) _ (hc.set_pairwise _) 1
    fun b hb => by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb),pow_zero]
  have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ a) _
    (hc.set_pairwise _) (hc.set_pairwise _)
  rw [he,one_pow,mul_one,Pi.single_eq_same,pow_one] at h
  exact (LinearMap.congr_fun h x).symm

theorem iterD_step (p : Fin H → ℕ) (a : Fin H) (x : Alg odd H) :
    iterD odd (p + Pi.single a 1) x = (derivatives odd H).D a (iterD odd p x) := by
  rw [add_comm,← iterD_add,iterD_single]

theorem iterD_derivative (p : Fin H → ℕ) (a : Fin H) (x : Alg odd H) :
    iterD odd p ((derivatives odd H).D a x) = iterD odd (p + Pi.single a 1) x := by
  rw [← iterD_add,iterD_single]

theorem iterD_jet (p q : Fin H → ℕ) (i : ι) :
    iterD odd p (jet odd i q) = jet odd i (q+p) := by
  induction p using orders_induction with
  | zero => rw [iterD_zero,add_zero]
  | step p a ih => rw [iterD_step,ih,Operator.step,add_assoc]

theorem iterD_scalar {p : Fin H → ℕ} (hp : p ≠ 0) (z : ℂ) :
    iterD odd p (algebraMap ℂ _ z) = 0 := by
  induction p using orders_induction with
  | zero => exact (hp rfl).elim
  | step p a ih => rw [← iterD_derivative,derivative_scalar,map_zero]

/-- A linear map which commutes with each total derivative commutes with their products. -/
theorem commute_iterD (F : Alg odd H →ₗ[ℂ] Alg odd H)
    (h : ∀ a x, F ((derivatives odd H).D a x) = (derivatives odd H).D a (F x))
    (p : Fin H → ℕ) (x : Alg odd H) : F (iterD odd p x) = iterD odd p (F x) := by
  induction p using orders_induction with
  | zero => rw [iterD_zero,iterD_zero]
  | step p a ih => rw [iterD_step,h,ih,iterD_step]

variable {odd} in
theorem Homogeneous.iterD (p : Fin H → ℕ) (hx : Homogeneous odd k x) :
    Homogeneous odd k (iterD odd p x) := by
  have h := commute_iterD odd (reflectFields odd H).toLinearMap (reflect_derivative odd) p x
  exact h.trans (by rw [AlgHom.toLinearMap_apply,hx,map_smul])

variable (k) (V : ι → (Fin H → ℕ) → Alg odd H)

/-- A jet and its prescribed value in an upper triangular matrix. -/
def jetMatrix (i : ι) (p : Fin H → ℕ) : Matrix (Fin 2) (Fin 2) (Alg odd H) :=
  !![twist odd k (jet odd i p),V i p; 0,jet odd i p]

variable (hV : ∀ i p, Homogeneous odd ((odd i).toNat + k) (V i p))

include hV in
theorem jetMatrix_commute (i j : ι) (p q : Fin H → ℕ) :
    jetMatrix odd k V i p * jetMatrix odd k V j q =
      exchange odd i j • (jetMatrix odd k V j q * jetMatrix odd k V i p) := by
  have h₁ : twist odd k (jet odd i p) * V j q =
      exchange odd i j • (V j q * jet odd i p) := by
    rw [twist_homogeneous k (homogeneous_jet odd i p),smul_mul_assoc,
      homogeneous_commute (homogeneous_jet odd i p) (hV j q),smul_smul,exchange_eq,← pow_add,
      show k*(odd i).toNat + (odd i).toNat*((odd j).toNat+k) =
        (odd i).toNat*(odd j).toNat + 2*(k*(odd i).toNat) by ring,
      pow_add,pow_mul _ 2,neg_one_sq,one_pow,mul_one]
  have h₂ : V i p * jet odd j q =
      exchange odd i j • (twist odd k (jet odd j q) * V i p) := by
    rw [twist_homogeneous k (homogeneous_jet odd j q),smul_mul_assoc,
      homogeneous_commute (hV i p) (homogeneous_jet odd j q),smul_smul,exchange_eq,← pow_add,
      add_mul]
  have h₃ := congrArg (twist odd k) (commute odd i j p q)
  rw [map_mul,map_smul,map_mul] at h₃
  rw [jetMatrix,jetMatrix,Matrix.mul_fin_two,Matrix.mul_fin_two]
  simp only [mul_zero,zero_mul,add_zero,zero_add,h₁,h₂,h₃,commute odd i j p q,← smul_add]
  rw [add_comm (V j q * jet odd i p)]
  simp

/-- The matrices of the jets determine a matrix for every element `x`. The diagonal
entries are `twist odd k x` and `x`. -/
def matrixMap : Alg odd H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) (Alg odd H) :=
  lift odd (jetMatrix odd k V) (jetMatrix_commute odd k V hV)

theorem matrixMap_diagonal (x : Alg odd H) :
    matrixMap odd k V hV x 0 0 = twist odd k x ∧ matrixMap odd k V hV x 1 0 = 0 ∧
      matrixMap odd k V hV x 1 1 = x := by
  induction x using induction odd with
  | c z => simp [AlgHom.commutes,Matrix.algebraMap_matrix_apply]
  | j i p => simp [matrixMap,lift_jet,jetMatrix]
  | mul x y hx hy => simp [Matrix.mul_apply,hx,hy]
  | add x y hx hy => simp [hx,hy]

/-- The derivation of parity `k` with the values `V` on the jets. -/
def derivation : Alg odd H →ₗ[ℂ] Alg odd H :=
  (Matrix.entryLinearMap ℂ (Alg odd H) 0 1).comp (matrixMap odd k V hV).toLinearMap

theorem derivation_jet (i : ι) (p : Fin H → ℕ) :
    derivation odd k V hV (jet odd i p) = V i p := by
  change matrixMap odd k V hV (jet odd i p) 0 1 = _
  rw [matrixMap,lift_jet]
  rfl

theorem derivation_scalar (z : ℂ) : derivation odd k V hV (algebraMap ℂ _ z) = 0 := by
  change matrixMap odd k V hV (algebraMap ℂ _ z) 0 1 = 0
  rw [AlgHom.commutes]
  rfl

/-- The graded Leibniz rule. -/
theorem derivation_mul (x y : Alg odd H) :
    derivation odd k V hV (x*y) =
      derivation odd k V hV x * y + twist odd k x * derivation odd k V hV y := by
  change matrixMap odd k V hV (x*y) 0 1 =
    matrixMap odd k V hV x 0 1 * y + twist odd k x * matrixMap odd k V hV y 0 1
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,(matrixMap_diagonal odd k V hV x).1,
    (matrixMap_diagonal odd k V hV y).2.2,add_comm]

theorem reflect_derivation (x : Alg odd H) :
    reflectFields odd H (derivation odd k V hV x) =
      (-1 : ℂ)^k • derivation odd k V hV (reflectFields odd H x) := by
  induction x using induction odd with
  | c z => rw [AlgHom.commutes,derivation_scalar,map_zero,smul_zero]
  | j i p =>
    rw [derivation_jet,hV i p,reflect_jet,map_smul,derivation_jet,smul_smul,fieldSign_eq,
      ← pow_add,add_comm]
  | mul x y hx hy =>
    rw [derivation_mul,map_add,map_mul,map_mul,hx,hy,map_mul,derivation_mul,reflect_twist,
      smul_add,smul_mul_assoc,mul_smul_comm]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]

theorem derivation_homogeneous (hx : Homogeneous odd l x) :
    Homogeneous odd (l+k) (derivation odd k V hV x) := by
  rw [Homogeneous,reflect_derivation,hx,map_smul,smul_smul,← pow_add,add_comm]

/-- If the values on the jets respect the total derivatives, so does the derivation. -/
theorem derivation_derivative
    (hD : ∀ i p a, V i (p + Pi.single a 1) = (derivatives odd H).D a (V i p))
    (a : Fin H) (x : Alg odd H) :
    derivation odd k V hV ((derivatives odd H).D a x) =
      (derivatives odd H).D a (derivation odd k V hV x) := by
  induction x using induction odd with
  | c z => rw [derivative_scalar,derivation_scalar,map_zero,map_zero]
  | j i p => rw [step,derivation_jet,derivation_jet,hD]
  | mul x y hx hy =>
    simp only [Derivatives.leibniz,derivation_mul,map_add,hx,hy,twist_derivative]
    abel
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem derivation_iterD
    (hD : ∀ i p a, V i (p + Pi.single a 1) = (derivatives odd H).D a (V i p))
    (q : Fin H → ℕ) (x : Alg odd H) :
    derivation odd k V hV (iterD odd q x) = iterD odd q (derivation odd k V hV x) :=
  commute_iterD odd _ (derivation_derivative odd k V hV hD) q x

/-- Replace the letters of a word one at a time by their values. The derivation
crosses the letters in front of the one it acts on. -/
theorem derivation_product (L : List (Jet ι H)) :
    derivation odd k V hV (jetProduct odd L) = ∑ i : Fin L.length,
      (-1 : ℂ)^(k * oddLetters odd (L.take i)) • (jetProduct odd (L.take i) *
        V (L.get i).1 (L.get i).2 * jetProduct odd (L.drop (i+1))) := by
  induction L with
  | nil =>
    rw [jetProduct_nil,← map_one (algebraMap ℂ (Alg odd H)),derivation_scalar]
    rfl
  | cons a L ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    rw [jetProduct_cons,derivation_mul,derivation_jet,ih,Finset.mul_sum,
      twist_homogeneous k (homogeneous_jet odd a.1 a.2)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · change _ = (-1 : ℂ)^(k * oddLetters odd ([] : List (Jet ι H))) •
        (jetProduct odd ([] : List (Jet ι H)) * V a.1 a.2 * jetProduct odd L)
      rw [jetProduct_nil,one_mul,oddLetters_nil,mul_zero,pow_zero,one_smul]
    · change _ = (-1 : ℂ)^(k * oddLetters odd (a :: L.take i)) •
        (jetProduct odd (a :: L.take i) * V (L.get i).1 (L.get i).2 *
          jetProduct odd (L.drop (i+1)))
      rw [oddLetters_cons,jetProduct_cons,smul_mul_smul_comm,← pow_add,← mul_add,
        mul_assoc (jet odd a.1 a.2),mul_assoc (jet odd a.1 a.2)]

/-- An odd derivation which kills its values on the jets squares to zero. -/
theorem derivation_square (hk : Odd k)
    (h : ∀ i p, derivation odd k V hV (V i p) = 0) (x : Alg odd H) :
    derivation odd k V hV (derivation odd k V hV x) = 0 := by
  induction x using induction odd with
  | c z => rw [derivation_scalar,map_zero]
  | j i p => rw [derivation_jet,h]
  | mul x y hx hy =>
    rw [derivation_mul,map_add,derivation_mul,derivation_mul,hx,hy,twist_odd odd hk,
      twist_odd odd hk,reflect_derivation,hk.neg_one_pow,zero_mul,mul_zero,zero_add,add_zero,
      ← add_mul,neg_one_smul,neg_add_cancel,zero_mul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

section Partial

open scoped Classical

variable {ι : Type} (odd : ι → Bool) {H : ℕ}

/-- A scalar is homogeneous of every even degree. -/
theorem homogeneous_even {k : ℕ} (hk : Even k) (z : ℂ) :
    Homogeneous odd k (algebraMap ℂ (Alg odd H) z) :=
  (homogeneous_scalar odd z).congr (by rw [pow_zero, hk.neg_one_pow])

theorem partial_value (a b : ι) (p q : Fin H → ℕ) : Homogeneous odd
    ((odd b).toNat + (odd a).toNat) (if b = a ∧ q = p then (1 : Alg odd H) else 0) := by
  split_ifs with h
  · rw [h.1, ← map_one (algebraMap ℂ (Alg odd H))]
    exact homogeneous_even odd ⟨_, rfl⟩ 1
  · exact Homogeneous.zero

/-- The left derivative with respect to the jet `∂^p φ^a`. -/
def partialJet (a : ι) (p : Fin H → ℕ) : Alg odd H →ₗ[ℂ] Alg odd H :=
  derivation odd (odd a).toNat (fun b q => if b = a ∧ q = p then 1 else 0)
    fun b q => partial_value odd a b p q

theorem partialJet_jet (a b : ι) (p q : Fin H → ℕ) :
    partialJet odd a p (jet odd b q) = if b = a ∧ q = p then 1 else 0 :=
  derivation_jet _ _ _ _ _ _

theorem partialJet_scalar (a : ι) (p : Fin H → ℕ) (z : ℂ) :
    partialJet odd a p (algebraMap ℂ _ z) = 0 := derivation_scalar _ _ _ _ _

theorem partialJet_mul (a : ι) (p : Fin H → ℕ) (x y : Alg odd H) :
    partialJet odd a p (x * y) =
      partialJet odd a p x * y + twist odd (odd a).toNat x * partialJet odd a p y :=
  derivation_mul _ _ _ _ _ _

end Partial

namespace PairingData

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

/-- Integration by parts: total derivatives move from one factor to the other. -/
theorem localClass_parts (p : Fin H → ℕ) (x y : Alg G.odd H) :
    G.localClass (iterD G.odd p x * y) =
      (-1 : ℂ) ^ (∑ c, p c) • G.localClass (x * iterD G.odd p y) := by
  induction p using orders_induction generalizing y with
  | zero => simp [iterD_zero]
  | step p c ih =>
    have h := G.localClass_derivative c (iterD G.odd p x * y)
    rw [Derivatives.leibniz, map_add, add_eq_zero_iff_eq_neg] at h
    rw [iterD_step, h, ih, ← neg_one_smul ℂ, smul_smul, iterD_derivative]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, pow_succ']

variable {k : ℕ} (P : ι → Alg G.odd H) (hP : ∀ i, Homogeneous G.odd ((G.odd i).toNat + k) (P i))

/-- The evolutionary vector field with characteristics `P`: the derivation of parity `k` which
commutes with the total derivatives and sends `φ^i` to `P i`. -/
def evolution : Alg G.odd H →ₗ[ℂ] Alg G.odd H :=
  derivation G.odd k (fun i p => iterD G.odd p (P i)) fun i p => (hP i).iterD p

theorem evolution_jet (i : ι) (p : Fin H → ℕ) :
    G.evolution P hP (jet G.odd i p) = iterD G.odd p (P i) := derivation_jet _ _ _ _ _ _

theorem evolution_mul (x y : Alg G.odd H) : G.evolution P hP (x * y) =
    G.evolution P hP x * y + twist G.odd k x * G.evolution P hP y := derivation_mul _ _ _ _ _ _

theorem evolution_scalar (z : ℂ) : G.evolution P hP (algebraMap ℂ _ z) = 0 :=
  derivation_scalar _ _ _ _ _

theorem evolution_iterD (p : Fin H → ℕ) (x : Alg G.odd H) :
    G.evolution P hP (iterD G.odd p x) = iterD G.odd p (G.evolution P hP x) :=
  derivation_iterD _ _ _ _ (fun i p a => iterD_step G.odd p a (P i)) p x

end PairingData

end HTProof.Pairing.Operator
end
