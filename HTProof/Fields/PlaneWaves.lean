module

public import HTProof.Fields.LambdaTerms
public import HTProof.Fields.PairingData
public import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Background letters and plane waves

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). The `λ`-brackets are the brackets
of inputs with momenta. A background letter is an even letter which is not paired. If a background
field is a multiple of the plane wave `exp(λ·x)`, then its jet `∂^p u` is `λ^p u`. So an operator
with background letters becomes a sum of operators times plane waves.

`Waves` is the algebra of finite sums `∑ x_ν e^(ν·x)` with operators `x_ν`. A total derivative acts
on `x_ν e^(ν·x)` as `(∂ + ν) x_ν` (`waveD`). Hence the space `WaveIn` of interactions of this form
is the direct sum of the spaces `In_ν = Op/(∂+ν)Op` (`Lambda.Classes`), the spaces of inputs and
outputs of the `λ`-brackets (`component_ofClass`, `component_ofClass_ne`, `iSup_range_ofClass`).

The labels of the theory with background letters are given by a map `c` to `ι ⊕ S`, where `ι` are
the labels of the theory and `S` labels the plane waves. The letter with label `s` is
`a_s e^(m_s·x)`, with an amplitude `a_s` and a momentum `m_s`. The substitution is the algebra map
`evaluate`. It commutes with the total derivatives (`evaluate_derivative`), so it is defined on
interactions (`waveValue`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Wave

open Operator Lambda MvPolynomial
open scoped Classical

variable {ι ν S : Type} {H T : ℕ}

/-- Finite sums of operators times plane waves. -/
abbrev Waves (odd : ι → Bool) (H : ℕ) := AddMonoidAlgebra (Alg odd H) (Mom H)

section Maps

variable {odd : ι → Bool} {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The linear map with prescribed values on `x e^(ν·x)`. -/
def fromWaves (f : Mom H → Alg odd H →ₗ[ℂ] M) : Waves odd H →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ f).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem fromWaves_single (f : Mom H → Alg odd H →ₗ[ℂ] M) (μ : Mom H) (x : Alg odd H) :
    fromWaves f (AddMonoidAlgebra.single μ x) = f μ x := by
  change Finsupp.lsum ℂ f (Finsupp.single μ x) = f μ x
  simp

theorem waves_ext {f g : Waves odd H →ₗ[ℂ] M}
    (h : ∀ μ x, f (AddMonoidAlgebra.single μ x) = g (AddMonoidAlgebra.single μ x)) : f = g :=
  AddMonoidAlgebra.lhom_ext' fun μ => LinearMap.ext fun x => h μ x

end Maps

/-- The total derivative of `x e^(ν·x)` is `(∂ + ν) x e^(ν·x)`. -/
def waveD (odd : ι → Bool) (j : Fin H) : Waves odd H →ₗ[ℂ] Waves odd H :=
  fromWaves fun μ => (AddMonoidAlgebra.lsingle μ).comp (deriv (derivatives odd H) μ j)

theorem waveD_single (odd : ι → Bool) (j : Fin H) (μ : Mom H) (x : Alg odd H) :
    waveD odd j (AddMonoidAlgebra.single μ x) =
      AddMonoidAlgebra.single μ ((derivatives odd H).D j x + μ j • x) :=
  fromWaves_single _ μ x

theorem waveD_mul (odd : ι → Bool) (j : Fin H) (x y : Waves odd H) :
    waveD odd j (x * y) = waveD odd j x * y + x * waveD odd j y := by
  let f : Waves odd H →ₗ[ℂ] Waves odd H →ₗ[ℂ] Waves odd H :=
    (LinearMap.mul ℂ (Waves odd H)).compr₂ (waveD odd j)
  let g : Waves odd H →ₗ[ℂ] Waves odd H →ₗ[ℂ] Waves odd H :=
    (LinearMap.mul ℂ (Waves odd H)).comp (waveD odd j) +
      ((LinearMap.mul ℂ (Waves odd H)).compl₂ (waveD odd j))
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine waves_ext fun μ a => waves_ext fun κ b => ?_
  change waveD odd j (AddMonoidAlgebra.single μ a * AddMonoidAlgebra.single κ b) =
    waveD odd j (AddMonoidAlgebra.single μ a) * AddMonoidAlgebra.single κ b +
      AddMonoidAlgebra.single μ a * waveD odd j (AddMonoidAlgebra.single κ b)
  rw [AddMonoidAlgebra.single_mul_single, waveD_single, waveD_single, waveD_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    ← AddMonoidAlgebra.single_add, (derivatives odd H).leibniz]
  congr 1
  rw [Pi.add_apply, add_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

theorem waveD_one (odd : ι → Bool) (j : Fin H) : waveD odd j 1 = 0 := by
  have h := waveD_mul odd j 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The parity of the letters of the theory with background letters. -/
def parityOf (odd : ι → Bool) (c : ν → ι ⊕ S) (i : ν) : Bool := Sum.elim odd (fun _ => false) (c i)

/-- The pairing of the theory with background letters. -/
def pairOf (pair : ι → ι → ℂ) (c : ν → ι ⊕ S) (i j : ν) : ℂ :=
  match c i, c j with
  | .inl b, .inl b' => pair b b'
  | _, _ => 0

/-- `F` is the theory `G` with additional background letters. -/
structure Background (F : PairingData ν H T) (G : PairingData ι H T) (c : ν → ι ⊕ S) : Prop where
  odd_eq : ∀ i, F.odd i = parityOf G.odd c i
  pair_eq : ∀ i j, F.pair i j = pairOf G.pair c i j

/-- The value of the jet `∂^p` of a letter. -/
def letterValue (odd : ι → Bool) (c : ν → ι ⊕ S) (a : S → ℂ) (m : S → Mom H) (i : ν)
    (p : Fin H → ℕ) : Waves odd H :=
  match c i with
  | .inl b => AddMonoidAlgebra.single 0 (jet odd b p)
  | .inr s => AddMonoidAlgebra.single (m s) (algebraMap ℂ _ (a s * ∏ j, m s j ^ p j))

section Evaluate

variable {odd : ι → Bool} {c : ν → ι ⊕ S} {o : ν → Bool} (ho : ∀ i, o i = parityOf odd c i)
  (a : S → ℂ) (m : S → Mom H)

include ho in
theorem letterValue_commute (i j : ν) (p q : Fin H → ℕ) :
    letterValue odd c a m i p * letterValue odd c a m j q =
      exchange o i j • (letterValue odd c a m j q * letterValue odd c a m i p) := by
  have hs (μ : Mom H) (x : Alg odd H) (z : ℂ) :
      z • AddMonoidAlgebra.single μ x = AddMonoidAlgebra.single μ (z • x) :=
    AddMonoidAlgebra.smul_single z μ x
  rw [exchange, ho, ho]
  unfold letterValue parityOf
  rcases c i with b | s <;> rcases c j with b' | s' <;>
    simp only [AddMonoidAlgebra.single_mul_single, Sum.elim_inl, Sum.elim_inr, hs]
  · rw [Operator.commute]; rfl
  · rw [← Algebra.commutes, add_comm]; simp
  · rw [Algebra.commutes, add_comm]; simp
  · rw [← map_mul, ← map_mul, mul_comm, add_comm]; simp

/-- The substitution of plane waves for the background letters. -/
def evaluate : Alg o H →ₐ[ℂ] Waves odd H :=
  lift o (letterValue odd c a m) (letterValue_commute ho a m)

theorem evaluate_jet (i : ν) (p : Fin H → ℕ) :
    evaluate ho a m (jet o i p) = letterValue odd c a m i p :=
  lift_jet _ _ _ i p

/-- The substitution commutes with the total derivatives. -/
theorem evaluate_derivative (j : Fin H) (x : Alg o H) :
    evaluate ho a m ((derivatives o H).D j x) = waveD odd j (evaluate ho a m x) := by
  induction x using Operator.induction with
  | c z =>
    rw [derivative_scalar, map_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      waveD_one, smul_zero]
  | j i p =>
    rw [step, evaluate_jet, evaluate_jet]
    unfold letterValue
    rcases c i with b | s
    · dsimp only
      rw [waveD_single, step, Pi.zero_apply, zero_smul, add_zero]
    · dsimp only
      have hp : ∏ b, m s b ^ (p + Pi.single j 1 : Fin H → ℕ) b = m s j * ∏ b, m s b ^ p b := by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [mul_comm, Finset.prod_eq_single_of_mem
          (f := fun b => m s b ^ (Pi.single j 1 : Fin H → ℕ) b) j (Finset.mem_univ j)
          fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero], Pi.single_eq_same, pow_one]
      rw [waveD_single, derivative_scalar, zero_add, hp, Algebra.smul_def, ← map_mul,
        mul_left_comm]
  | mul x y hx hy => rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, waveD_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Evaluate

section Classes

/-- The total derivatives and the multiples `z e^(ν·x)` of plane waves by constants. -/
def waveTotals (odd : ι → Bool) (H : ℕ) : Submodule ℂ (Waves odd H) :=
  (⨆ j, LinearMap.range (waveD odd j)) ⊔
    ⨆ μ : Mom H, LinearMap.range ((AddMonoidAlgebra.lsingle (R := ℂ) μ).comp
      (Algebra.linearMap ℂ (Alg odd H)))

/-- The interactions with plane waves as coefficients: finite sums `∑ x_ν e^(ν·x)` modulo total
derivatives, without constants. This is the direct sum of the spaces `In_ν`. -/
abbrev WaveIn (odd : ι → Bool) (H : ℕ) := Waves odd H ⧸ waveTotals odd H

/-- The class of a finite sum `∑ x_ν e^(ν·x)`. -/
def waveClass (odd : ι → Bool) (H : ℕ) : Waves odd H →ₗ[ℂ] WaveIn odd H := (waveTotals odd H).mkQ

variable {odd : ι → Bool}

theorem waveClass_derivative (j : Fin H) (x : Waves odd H) : waveClass odd H (waveD odd j x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x)))

theorem waveClass_scalar (μ : Mom H) (z : ℂ) :
    waveClass odd H (AddMonoidAlgebra.single μ (algebraMap ℂ _ z)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem μ (LinearMap.mem_range_self _ z)))

theorem waveClass_remove (μ : Mom H) (x : Alg odd H) :
    waveClass odd H (AddMonoidAlgebra.single μ (remove odd H x).val) =
      waveClass odd H (AddMonoidAlgebra.single μ x) := by
  change waveClass odd H (AddMonoidAlgebra.single μ (x - algebraMap ℂ _ (constant odd H x))) = _
  rw [sub_eq_add_neg, AddMonoidAlgebra.single_add, map_add, ← map_neg, waveClass_scalar, add_zero]

/-- The interaction `I e^(μ·x)`, for a class `I` in `In_μ`. -/
def ofClass (μ : Mom H) : Classes odd μ →ₗ[ℂ] WaveIn odd H :=
  (opTotals odd μ).liftQ (((waveClass odd H).comp (AddMonoidAlgebra.lsingle μ)).comp
    (positive odd H).subtype) (by
      refine iSup_le fun j => ?_
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      refine (congrArg (waveClass odd H) ?_).trans (waveClass_derivative j
        (AddMonoidAlgebra.single μ x.val))
      rw [waveD_single]
      rfl)

theorem ofClass_mk (μ : Mom H) (x : Alg odd H) :
    ofClass μ ((opTotals odd μ).mkQ (remove odd H x)) =
      waveClass odd H (AddMonoidAlgebra.single μ x) :=
  (show _ = waveClass odd H (AddMonoidAlgebra.single μ (remove odd H x).val) from rfl).trans
    (waveClass_remove μ x)

/-- The component with momentum `μ`. -/
def component (μ : Mom H) : WaveIn odd H →ₗ[ℂ] Classes odd μ :=
  (waveTotals odd H).liftQ (fromWaves fun κ => if h : κ = μ then
      (opTotals odd μ).mkQ.comp (remove odd H) else 0) (by
    refine sup_le (iSup_le fun j => ?_) (iSup_le fun κ => ?_)
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply]
      refine (LinearMap.congr_fun (waves_ext (g := 0) fun κ y => ?_) x)
      rw [LinearMap.comp_apply, waveD_single, fromWaves_single]
      split_ifs with h
      · subst h
        refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_iSup_of_mem j
          (show _ ∈ LinearMap.range (opD odd κ j) from ⟨remove odd H y, ?_⟩))
        simp [opD, remove_derivative]
      · rfl
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, fromWaves_single]
      split_ifs with h
      · rw [LinearMap.comp_apply, Algebra.linearMap_apply, remove_scalar, map_zero]
      · rfl)

theorem component_ofClass (μ : Mom H) (x : Classes odd μ) : component μ (ofClass μ x) = x := by
  obtain ⟨y, rfl⟩ := (opTotals odd μ).mkQ_surjective x
  change fromWaves _ (AddMonoidAlgebra.single μ y.val) = _
  rw [fromWaves_single, dite_eq_left rfl, LinearMap.comp_apply, remove_positive]

/-- The other components of `I e^(μ·x)` are zero. -/
theorem component_ofClass_ne {μ κ : Mom H} (h : μ ≠ κ) (x : Classes odd μ) :
    component κ (ofClass μ x) = 0 := by
  obtain ⟨y, rfl⟩ := (opTotals odd μ).mkQ_surjective x
  change fromWaves _ (AddMonoidAlgebra.single μ y.val) = _
  rw [fromWaves_single, dite_eq_right h]
  rfl

/-- The spaces `In_μ` span. Together with `component_ofClass` and `component_ofClass_ne` this says
that `WaveIn` is their direct sum. -/
theorem iSup_range_ofClass : ⨆ μ : Mom H, LinearMap.range (ofClass (odd := odd) μ) = ⊤ := by
  refine top_unique fun w _ => ?_
  obtain ⟨w, rfl⟩ := (waveTotals odd H).mkQ_surjective w
  let N := (⨆ μ : Mom H, LinearMap.range (ofClass (odd := odd) μ))
  suffices h : N.mkQ.comp (waveClass odd H) = 0 from
    (Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun h w)
  refine waves_ext fun μ x => ?_
  refine (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_iSup_of_mem μ ?_)
  rw [← ofClass_mk]
  exact LinearMap.mem_range_self _ _

theorem ofClass_injective (μ : Mom H) : Function.Injective (ofClass (odd := odd) μ) :=
  Function.LeftInverse.injective (component_ofClass μ)

variable {c : ν → ι ⊕ S} {o : ν → Bool} (ho : ∀ i, o i = parityOf odd c i) (a : S → ℂ)
  (m : S → Mom H)

/-- The substitution of plane waves in an interaction. -/
def waveValue : In o H →ₗ[ℂ] WaveIn odd H :=
  (totalsOp o H).liftQ (((waveClass odd H).comp (evaluate ho a m).toLinearMap).comp
    (positive o H).subtype) (by
      refine iSup_le fun j => ?_
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change waveClass odd H (evaluate ho a m ((derivatives o H).D j x.val)) = 0
      rw [evaluate_derivative, waveClass_derivative])

/-- Constants do not matter. -/
theorem waveValue_mk (x : Alg o H) :
    waveValue ho a m ((totalsOp o H).mkQ (remove o H x)) = waveClass odd H (evaluate ho a m x) := by
  change waveClass odd H (evaluate ho a m (x - algebraMap ℂ _ (constant _ H x))) = _
  rw [map_sub, map_sub, AlgHom.commutes, sub_eq_self]
  exact waveClass_scalar 0 _

end Classes

section Words

/-- The momentum of a letter, zero for the letters of the theory. -/
def letterMomentum (c : ν → ι ⊕ S) (m : S → Mom H) (i : ν) : Mom H := Sum.elim (fun _ => 0) m (c i)

/-- The amplitude of a letter, one for the letters of the theory. -/
def letterAmplitude (c : ν → ι ⊕ S) (a : S → ℂ) (i : ν) : ℂ := Sum.elim (fun _ => 1) a (c i)

/-- The letters of the theory in a word: they are the letters of `b`, in the same order, at the
positions `place`. All other letters are background letters. -/
structure Reading {l k : ℕ} (c : ν → ι ⊕ S) (x : Fin l → ν) (b : Fin k → ι) where
  place : Fin k ↪o Fin l
  old : ∀ j, c (x (place j)) = .inl (b j)
  new : ∀ i, (∀ j, place j ≠ i) → ∃ s, c (x i) = .inr s

variable {l k : ℕ} {c : ν → ι ⊕ S} {x : Fin l → ν} {b : Fin k → ι}

/-- Every word has such a reading. -/
theorem reading_exists (c : ν → ι ⊕ S) (x : Fin l → ν) :
    ∃ (k : ℕ) (b : Fin k → ι), Nonempty (Reading c x b) := by
  let A := Finset.univ.filter fun i => (c (x i)).isLeft
  have h (j : Fin A.card) : ∃ b, c (x (A.orderEmbOfFin rfl j)) = .inl b :=
    Sum.isLeft_iff.mp (Finset.mem_filter.mp (A.orderEmbOfFin_mem rfl j)).2
  choose b hb using h
  refine ⟨A.card, b, ⟨A.orderEmbOfFin rfl, hb, fun i hi => ?_⟩⟩
  have hn : ¬ (c (x i)).isLeft := fun hl => by
    have hm : i ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    obtain ⟨j, hj⟩ := hm
    exact hi j hj
  exact Sum.isRight_iff.mp (by simpa using hn)

/-- An ordered product in which all factors but those at the positions `u` are scalars. -/
theorem orderedProduct_scalars {A : Type} [Ring A] [Algebra ℂ A] (u : Fin k ↪o Fin l)
    (f : Fin l → A) (z : Fin l → ℂ) (hz : ∀ i, (∀ j, u j ≠ i) → f i = algebraMap ℂ A (z i))
    (h1 : ∀ j, z (u j) = 1) :
    orderedProduct f = (∏ i, z i) • orderedProduct (f ∘ u) := by
  induction l generalizing k with
  | zero =>
    obtain rfl : k = 0 := by
      by_contra hk
      exact (u ⟨0, Nat.pos_of_ne_zero hk⟩).elim0
    simp [orderedProduct]
  | succ l ih =>
    by_cases h : ∃ j, u j = 0
    · obtain ⟨j, hj⟩ := h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (j.pos.ne')
      have h0 : u 0 = 0 := le_antisymm (hj ▸ u.monotone (Fin.zero_le j)) (Fin.zero_le _)
      have hn (i : Fin k) : u i.succ ≠ 0 := by
        rw [← h0]
        exact u.injective.ne (Fin.succ_ne_zero i)
      let u' : Fin k ↪o Fin l := OrderEmbedding.ofStrictMono (fun i => (u i.succ).pred (hn i))
        fun i i' hi => Fin.pred_lt_pred_iff.mpr (u.strictMono (Fin.succ_lt_succ_iff.mpr hi))
      have hu (i : Fin k) : (u' i).succ = u i.succ := Fin.succ_pred _ (hn i)
      rw [orderedProduct, ih u' (fun i => f i.succ) (fun i => z i.succ)
        (fun i hi => hz _ fun i' => ?_) fun i => by rw [hu, h1], Fin.prod_univ_succ, ← h0, h1,
        one_mul, mul_smul_comm, orderedProduct]
      · simp only [Function.comp_def, hu]
      · refine Fin.cases ?_ (fun i' => ?_) i'
        · rw [h0]
          exact (Fin.succ_ne_zero i).symm
        · rw [← hu]
          exact fun h2 => hi i' (Fin.succ_injective _ h2)
    · have hn (i : Fin k) : u i ≠ 0 := fun hi => h ⟨i, hi⟩
      let u' : Fin k ↪o Fin l := OrderEmbedding.ofStrictMono (fun i => (u i).pred (hn i))
        fun i i' hi => Fin.pred_lt_pred_iff.mpr (u.strictMono hi)
      have hu (i : Fin k) : (u' i).succ = u i := Fin.succ_pred _ (hn i)
      rw [orderedProduct, ih u' (fun i => f i.succ) (fun i => z i.succ)
        (fun i hi => hz _ fun i' => ?_) fun i => by rw [hu, h1], hz 0 hn, Fin.prod_univ_succ,
        mul_smul_comm, ← Algebra.smul_def, smul_smul, mul_comm (z 0)]
      · simp only [Function.comp_def, hu]
      · rw [← hu]
        exact fun h2 => hi i' (Fin.succ_injective _ h2)

/-- The jets of a word with plane waves for the background letters: the jets of a background letter
are numbers. -/
def dropJets (r : Reading c x b) (m : S → Mom H) : Jets (Fin l) H →ₐ[ℂ] Jets (Fin k) H :=
  aeval fun p => if h : ∃ j, r.place j = p.1 then X (h.choose, p.2) else
    MvPolynomial.C (letterMomentum c m (x p.1) p.2)

theorem dropJets_old (r : Reading c x b) (m : S → Mom H) (j : Fin k) (e : Fin H) :
    dropJets r m (X (r.place j, e)) = X (j, e) := by
  have h : ∃ i, r.place i = r.place j := ⟨j, rfl⟩
  rw [dropJets, aeval_X, dite_eq_left h, r.place.injective h.choose_spec]

theorem dropJets_new (r : Reading c x b) (m : S → Mom H) {i : Fin l} (hi : ∀ j, r.place j ≠ i)
    (e : Fin H) : dropJets r m (X (i, e)) = MvPolynomial.C (letterMomentum c m (x i) e) := by
  rw [dropJets, aeval_X, dite_eq_right fun h : ∃ j, r.place j = i => hi _ h.choose_spec]

/-- The number given by a letter with derivatives `p`, one for the letters of the theory. -/
def scalarPart (r : Reading c x b) (m : S → Mom H) (p : Fin l × Fin H →₀ ℕ) (i : Fin l) : ℂ :=
  if ∃ j, r.place j = i then 1 else ∏ e, letterMomentum c m (x i) e ^ p (i, e)

/-- The position in the word of a letter of the theory, with the direction of a derivative. -/
def placeAt (r : Reading c x b) (q : Fin k × Fin H) : Fin l × Fin H := (r.place q.1, q.2)

theorem placeAt_injective (r : Reading c x b) : Function.Injective (placeAt (H := H) r) := by
  intro q q' h
  have h1 : r.place q.1 = r.place q'.1 := congrArg Prod.fst h
  have h2 : q.2 = q'.2 := congrArg (fun z : Fin l × Fin H => z.2) h
  exact Prod.ext (r.place.injective h1) h2

theorem dropJets_monomial (r : Reading c x b) (m : S → Mom H) (p : Fin l × Fin H →₀ ℕ) (z : ℂ) :
    dropJets r m (monomial p z) =
      monomial (p.comapDomain (placeAt r) (placeAt_injective r).injOn)
        (z * ∏ i, scalarPart r m p i) := by
  let g (i : Fin l) : Jets (Fin k) H := if h : ∃ j, r.place j = i then
    ∏ e, X (h.choose, e) ^ p (i, e) else 1
  have hg (i : Fin l) : ∏ e, dropJets r m (X (i, e)) ^ p (i, e) =
      MvPolynomial.C (scalarPart r m p i) * g i := by
    by_cases h : ∃ j, r.place j = i
    · obtain ⟨j, rfl⟩ := h
      have h : ∃ i, r.place i = r.place j := ⟨j, rfl⟩
      simp only [g, scalarPart, dite_eq_left h, ite_eq_left h, map_one, one_mul, dropJets_old,
        r.place.injective h.choose_spec]
    · simp only [g, scalarPart, dite_eq_right h, ite_eq_right h, mul_one, map_prod, map_pow]
      exact Finset.prod_congr rfl fun e _ => by rw [dropJets_new r m fun j hj => h ⟨j, hj⟩]
  have hp : ∏ i, g i = ∏ j, ∏ e, (X (j, e) : Jets (Fin k) H) ^ p (r.place j, e) := by
    refine (Fintype.prod_of_injective r.place r.place.injective _ _ (fun i hi => ?_)
      fun j => ?_).symm
    · exact dite_eq_right fun h => hi h
    · have h : ∃ i, r.place i = r.place j := ⟨j, rfl⟩
      simp only [g, dite_eq_left h, r.place.injective h.choose_spec]
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod,
    Fintype.prod_prod_type]
  simp only [map_pow, hg, Finset.prod_mul_distrib, hp]
  rw [show dropJets r m (MvPolynomial.C z) = MvPolynomial.C z from AlgHom.commutes _ _, monomial_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_prod_type, map_mul, map_prod,
    mul_assoc]
  rfl

variable (odd : ι → Bool)

/-- The letters of a word. -/
def wordLetters (y : Fin k → ι) : Letters (derivatives odd H) k where
  jet i := jet odd (y i)
  step i p a := step odd (y i) p a

theorem orderedProduct_single (μ : Fin l → Mom H) (f : Fin l → Alg odd H) :
    orderedProduct (fun i => (AddMonoidAlgebra.single (μ i) (f i) : Waves odd H)) =
      AddMonoidAlgebra.single (∑ i, μ i) (orderedProduct f) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [orderedProduct, ih, AddMonoidAlgebra.single_mul_single, Fin.sum_univ_succ, orderedProduct]

/-- **The value of a word with background letters.** -/
theorem evaluate_realize {o : ν → Bool} (ho : ∀ i, o i = parityOf odd c i) (r : Reading c x b)
    (a : S → ℂ) (m : S → Mom H) (P : Jets (Fin l) H) :
    evaluate ho a m ((wordLetters o x).realize P) =
      AddMonoidAlgebra.single (∑ i, letterMomentum c m (x i))
        ((∏ i, letterAmplitude c a (x i)) • (wordLetters odd b).realize (dropJets r m P)) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, map_add, map_add, smul_add, AddMonoidAlgebra.single_add]
  | monomial p z =>
    let y (i : Fin l) : Alg odd H := match c (x i) with
      | .inl b => jet odd b fun e => p (i, e)
      | .inr s => algebraMap ℂ _ (a s * ∏ e, m s e ^ p (i, e))
    have hy (i : Fin l) : evaluate ho a m (jet o (x i) fun e => p (i, e)) =
        AddMonoidAlgebra.single (letterMomentum c m (x i)) (y i) := by
      rw [evaluate_jet]
      simp only [letterValue, letterMomentum, y]
      rcases c (x i) with b | s <;> rfl
    rw [Letters.realize_monomial, map_smul, Letters.word, map_orderedProduct]
    simp only [wordLetters, hy]
    rw [orderedProduct_single, orderedProduct_scalars r.place y
      (fun i => letterAmplitude c a (x i) * scalarPart r m p i) (fun i hi => ?_) fun j => ?_,
      dropJets_monomial, Letters.realize_monomial, AddMonoidAlgebra.smul_single, smul_smul,
      smul_smul, Finset.prod_mul_distrib]
    · congr 2
      · ring
      · refine congrArg orderedProduct (funext fun j => ?_)
        simp only [Function.comp_apply, y, r.old j]
        rfl
    · obtain ⟨s, hs⟩ := r.new i hi
      have hn : ¬ ∃ j, r.place j = i := fun h => hi _ h.choose_spec
      simp only [y, hs, letterAmplitude, letterMomentum, scalarPart, hn, ite_false, Sum.elim_inr]
    · simp only [letterAmplitude, scalarPart, r.old j, Sum.elim_inl, one_mul]
      exact ite_eq_left ⟨j, rfl⟩

end Words

end HTProof.Pairing.Wave
end
