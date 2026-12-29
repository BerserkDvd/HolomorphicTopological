module

public import HTProof.Fields.PlaneWaveBodies
public import Mathlib.RingTheory.Flat.Basic

/-!
# Couplings with plane waves as couplings with background letters

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Let `F` be the theory `G` with
additional background letters, one for each momentum (`Lift`). Every finite sum of words times plane
waves is the plane-wave value of a coupling of `F`, in which every word starts with a background
letter (`Lift.exists_lift`).

This coupling is not unique. If the plane-wave value of a coupling `x` is zero, then `x` has a
presentation such that the bodies of its words, with the background letter of their momentum in
front, present zero (`Lift.kernel`). So `x` does not contribute to anything which depends only on
the bodies. The proof: `x` is represented by an operator `y` whose value is a total derivative, up
to constants times plane waves. Every total derivative of a sum with plane waves is the value of a
total derivative (`Lift.evaluate_raise`), so one can choose `y` such that its value is a sum of
constants times plane waves (`Lift.kernel_operator`). Then write `y` as a sum of words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData Lambda TensorProduct Koszul Graph OddExtension
open Defect (Presentation)
open scoped Classical

namespace Wave

variable {ι ν S R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R}
  {F : PairingData ν H T} {G : PairingData ι H T} {c : ν → ι ⊕ S} {a : S → ℂ} {m : S → Mom H}

/-- A choice of a letter of `F` for each letter of the theory and for each momentum. -/
structure Lift (c : ν → ι ⊕ S) (a : S → ℂ) (m : S → Mom H) where
  letter : ι → ν
  letter_eq : ∀ i, c (letter i) = .inl i
  wave : Mom H → ν
  source : Mom H → S
  wave_eq : ∀ μ, c (wave μ) = .inr (source μ)
  amplitude : ∀ μ, a (source μ) = 1
  momentum : ∀ μ, m (source μ) = μ

namespace Lift

variable (u : Lift c a m)

/-- The word `y` with the background letter with momentum `μ` in front. -/
def word (μ : Mom H) (y : JetWord ι H) : JetWord ν H :=
  ⟨y.len+1, Nat.succ_pos _, Fin.cons (u.wave μ) (u.letter ∘ y.label), Fin.cons 1 y.jet⟩

/-- The word `y` is the body of the word `u.word μ y`. -/
def reading (μ : Mom H) (y : JetWord ι H) : WordReading c (u.word μ y) y where
  reading :=
    { place := Fin.succOrderEmb y.len
      old := fun j => u.letter_eq _
      new := fun i hi => by
        have h0 : i = (⟨0, Nat.succ_pos _⟩ : Fin (y.len+1)) := by
          by_contra hn
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hn
          exact hi j rfl
        subst h0
        exact ⟨_, u.wave_eq μ⟩ }
  jet_eq _ := rfl

theorem momentum_word (μ : Mom H) (y : JetWord ι H) : wordMomentum c m (u.word μ y) = μ := by
  refine (Fin.sum_univ_succ (n := y.len) _).trans ?_
  have h (i : Fin y.len) : letterMomentum c m ((u.word μ y).label i.succ) = 0 := by
    change Sum.elim _ m (c (u.letter _)) = 0
    rw [u.letter_eq]
    rfl
  rw [Finset.sum_eq_zero fun i _ => h i, add_zero]
  change Sum.elim _ m (c (u.wave μ)) = μ
  rw [u.wave_eq]
  exact u.momentum μ

theorem weight_word (μ : Mom H) (y : JetWord ι H) : wordWeight c a m (u.word μ y) = 1 := by
  refine (Fin.prod_univ_succ (n := y.len) _).trans ?_
  rw [Finset.prod_eq_one fun i _ => ?_, mul_one]
  · change Sum.elim _ (fun s => a s * MvPolynomial.eval (m s) 1) (c (u.wave μ)) = 1
    rw [u.wave_eq]
    change a _ * _ = 1
    rw [u.amplitude, map_one, mul_one]
  · change Sum.elim _ _ (c (u.letter _)) = 1
    rw [u.letter_eq]
    rfl

/-- **Every sum with plane waves comes from a coupling with background letters.** -/
theorem exists_lift (hb : Background F G c) (X : WaveSum G P d) :
    ∃ (f : F.SpaceAt P d) (B : Presentation F P d f), Bodies c a m B X ∧
      (∀ i, ∃ j μ, (B.word i).label j = u.wave μ) ∧
      f.val = ∑ i, F.wordClass (u.word (X.momentum i) (X.word i)) ⊗ₜ[ℂ] X.coeff i := by
  have hp (i) : (-1 : ℂ) ^ (degree F.odd (u.word (X.momentum i) (X.word i)) + X.parity i) =
      (-1 : ℂ) ^ d := by
    rw [← (u.reading (X.momentum i) (X.word i)).degree_eq hb]
    exact X.degree_eq i
  let f : F.SpaceAt P d := ⟨F.present (fun i => u.word (X.momentum i) (X.word i)) X.coeff,
    Submodule.sum_mem _ fun i _ => F.class_mem P.parity P.ideal _ _ _ _ (X.parity i) (X.mem i)
      (X.homogeneous i) (hp i)⟩
  let B : Presentation F P d f :=
    { Index := X.Index
      finite := X.finite
      word := fun i => u.word (X.momentum i) (X.word i)
      parity := X.parity
      coeff := X.coeff
      degree_eq := hp
      mem := X.mem
      homogeneous := X.homogeneous
      presents := rfl }
  refine ⟨f, B, ⟨id, Function.injective_id, fun i => ⟨⟨u.reading _ _⟩, (u.momentum_word _ _).symm,
    rfl, ?_⟩, fun j hj => (hj ⟨j, rfl⟩).elim⟩, fun i => ⟨⟨0, (B.word i).pos⟩, X.momentum i, rfl⟩,
    rfl⟩
  exact ((congrArg (· • X.coeff i) (u.weight_word _ _)).trans (one_smul ℂ _)).symm

section Kernel

variable (hb : Background F G c)

/-- The operators of the theory `G` as operators of `F`. -/
def embed : Alg G.odd H →ₐ[ℂ] Alg F.odd H :=
  lift G.odd (fun i p => jet F.odd (u.letter i) p) fun i j p q => by
    have h (i : ι) : F.odd (u.letter i) = G.odd i := by
      rw [hb.odd_eq, parityOf, u.letter_eq]
      rfl
    rw [Operator.commute, exchange, exchange, h, h]

theorem embed_jet (i : ι) (p : Fin H → ℕ) :
    u.embed hb (jet G.odd i p) = jet F.odd (u.letter i) p := lift_jet _ _ _ _ _

/-- The operator `x e^(μ·x)` as an operator with the background letter with momentum `μ`. -/
def raise : Waves G.odd H →ₗ[ℂ] Alg F.odd H :=
  fromWaves fun μ => (LinearMap.mulLeft ℂ (jet F.odd (u.wave μ) 0)).comp (u.embed hb).toLinearMap

theorem evaluate_embed (x : Alg G.odd H) :
    evaluate hb.odd_eq a m (u.embed hb x) = AddMonoidAlgebra.single 0 x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | j i p =>
    rw [embed_jet, evaluate_jet, letterValue, u.letter_eq]
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, AddMonoidAlgebra.single_mul_single, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, AddMonoidAlgebra.single_add]

theorem evaluate_raise (w : Waves G.odd H) : evaluate hb.odd_eq a m (u.raise hb w) = w := by
  suffices h : (evaluate hb.odd_eq a m).toLinearMap.comp (u.raise hb) = LinearMap.id from
    LinearMap.congr_fun h w
  refine waves_ext fun μ x => ?_
  rw [LinearMap.comp_apply, raise, fromWaves_single, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply,
    evaluate_embed, evaluate_jet, letterValue, u.wave_eq]
  dsimp only
  rw [u.amplitude, u.momentum, AddMonoidAlgebra.single_mul_single, add_zero]
  simp

/-- The class of the raised operator, without the constants times plane waves. -/
def raiseClass : Waves G.odd H →ₗ[ℂ] In F.odd H :=
  fromWaves fun μ => ((totalsOp F.odd H).mkQ.comp (remove F.odd H)).comp
    (((LinearMap.mulLeft ℂ (jet F.odd (u.wave μ) 0)).comp (u.embed hb).toLinearMap).comp
      ((positive G.odd H).subtype.comp (remove G.odd H)))

theorem raiseClass_scalar (μ : Mom H) (z : ℂ) :
    u.raiseClass hb (AddMonoidAlgebra.single μ (algebraMap ℂ _ z)) = 0 := by
  rw [raiseClass, fromWaves_single]
  simp only [LinearMap.comp_apply, remove_scalar, map_zero]

theorem constant_realize {k : ℕ} (hk : 0 < k) {b : Fin k → ι} (Q : Jets (Fin k) H) :
    constant G.odd H ((G.fields.letters b).realize Q) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => rw [map_add, map_add, h, h', add_zero]
  | monomial p z =>
    rw [Letters.realize_monomial, map_smul, Letters.word, orderedProduct, map_mul]
    refine (congrArg (z • ·) (congrArg (· * _) (constant_jet G.odd (b 0) _))).trans ?_
    rw [zero_mul, smul_zero]

/-- The value of a word with the background letter in front. -/
theorem realize_word (μ : Mom H) {k : ℕ} (b : Fin k → ι) (Q : Jets (Fin k) H) :
    (F.fields.letters (Fin.cons (u.wave μ) (u.letter ∘ b))).realize
        (MvPolynomial.rename (Prod.map Fin.succ id) Q) =
      jet F.odd (u.wave μ) 0 * u.embed hb ((G.fields.letters b).realize Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp only [map_add, h, h', mul_add]
  | monomial p z =>
    have hi : Function.Injective (Prod.map Fin.succ id : Fin k × Fin H → Fin (k+1) × Fin H) :=
      (Fin.succ_injective k).prodMap Function.injective_id
    rw [MvPolynomial.rename_monomial, Letters.realize_monomial, Letters.realize_monomial, map_smul,
      mul_smul_comm, Letters.word, Letters.word, map_orderedProduct, orderedProduct]
    refine congrArg (z • ·) (congrArg₂ (· * ·) ?_ (congrArg orderedProduct (funext fun i => ?_)))
    · refine congrArg (jet F.odd (u.wave μ)) (funext fun e => ?_)
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ =>
        Fin.succ_ne_zero q.1 (congrArg Prod.fst hq)
    · refine Eq.trans ?_ (u.embed_jet hb (b i) _).symm
      exact congrArg (jet F.odd (u.letter (b i))) (funext fun e =>
        Finsupp.mapDomain_apply_of_injective hi p (i, e))

theorem tensor_cons {k : ℕ} (q : Fin k → MvPolynomial (Fin H) ℂ) :
    tensorJets (Fin.cons 1 q) = MvPolynomial.rename (Prod.map Fin.succ id) (tensorJets q) := by
  rw [tensorJets, Fin.prod_univ_succ, Fin.cons_zero, map_one, one_mul, tensorJets, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.cons_succ, MvPolynomial.rename_rename]
  rfl

/-- The raised class of a word is the class of the word with the background letter in front. -/
theorem raiseClass_word (μ : Mom H) (y : JetWord ι H) :
    u.raiseClass hb (AddMonoidAlgebra.single μ
      ((G.fields.letters y.label).realize (tensorJets y.jet))) = F.wordClass (u.word μ y) := by
  have h0 : (remove G.odd H ((G.fields.letters y.label).realize (tensorJets y.jet))).val =
      (G.fields.letters y.label).realize (tensorJets y.jet) := by
    rw [remove_val, constant_realize y.pos, map_zero, sub_zero]
  have h1 : (F.fields.letters (u.word μ y).label).realize (tensorJets (u.word μ y).jet) =
      jet F.odd (u.wave μ) 0 *
        u.embed hb ((G.fields.letters y.label).realize (tensorJets y.jet)) :=
    (congrArg _ (tensor_cons y.jet)).trans (u.realize_word hb μ y.label (tensorJets y.jet))
  rw [raiseClass, fromWaves_single, wordClass, realizeClass_apply, h1]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, h0, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]

end Kernel
/-- Finite sums `x₁` of words and coefficients in the ideal with total parity `d`, together with the
sum `x₂` of the bodies of these words with a background letter in front. -/
def Both (u : Lift c a m) (hb : Background F G c) (P : Parameters R) (d : ℕ)
    (x₁ x₂ : In F.odd H ⊗[ℂ] R) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (w : β → JetWord ν H) (v : β → ℕ) (r : β → R),
    (∀ i, (-1 : ℂ) ^ (degree F.odd (w i) + v i) = (-1 : ℂ) ^ d) ∧ (∀ i, r i ∈ P.ideal) ∧
    (∀ i, P.parity (r i) = (-1 : ℂ) ^ v i • r i) ∧ F.present w r = x₁ ∧
    ∑ i, u.raiseClass hb (evaluate hb.odd_eq a m (F.operator (w i))) ⊗ₜ[ℂ] r i = x₂

variable {u : Lift c a m} {hb : Background F G c}

theorem Both.zero : Both u hb P d 0 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, by simp, by simp, by simp,
    Finset.sum_empty, Finset.sum_empty⟩

theorem Both.add {x₁ x₂ y₁ y₂ : In F.odd H ⊗[ℂ] R} (h : Both u hb P d x₁ x₂)
    (h' : Both u hb P d y₁ y₂) : Both u hb P d (x₁ + y₁) (x₂ + y₂) := by
  obtain ⟨β, _, w, v, r, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨γ, _, w', v', r', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨β ⊕ γ, inferInstance, Sum.elim w w', Sum.elim v v', Sum.elim r r', ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact h1 i
    · exact h1' i
  · rintro (i | i)
    · exact h2 i
    · exact h2' i
  · rintro (i | i)
    · exact h3 i
    · exact h3' i
  · rw [← h4, ← h4']
    exact Fintype.sum_sum_type _
  · rw [← h5, ← h5']
    exact Fintype.sum_sum_type _

theorem Both.smul (z : ℂ) {x₁ x₂ : In F.odd H ⊗[ℂ] R} (h : Both u hb P d x₁ x₂) :
    Both u hb P d (z • x₁) (z • x₂) := by
  obtain ⟨β, _, w, v, r, h1, h2, h3, h4, h5⟩ := h
  refine ⟨β, inferInstance, w, v, fun i => z • r i, h1, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · change z • r i ∈ _
    rw [← algebraMap_smul R z, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (h2 i)
  · rw [map_smul, h3, smul_comm]
  · rw [← h4, F.present_smul]
  · rw [← h5, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => tmul_smul _ _ _

/-- The raised class of a word has the parity of the word. -/
theorem raise_parity (u : Lift c a m) (hb : Background F G c) (w : JetWord ν H) :
    reflectIn F.odd H (u.raiseClass hb (evaluate hb.odd_eq a m (F.operator w))) =
      (-1 : ℂ) ^ degree F.odd w • u.raiseClass hb (evaluate hb.odd_eq a m (F.operator w)) := by
  rcases body_exists c w with ⟨y, ⟨r⟩⟩ | hw
  · have h1 : u.raiseClass hb (AddMonoidAlgebra.single (wordMomentum c m w) (G.operator y)) =
        F.wordClass (u.word (wordMomentum c m w) y) := u.raiseClass_word hb _ y
    rw [evaluate_operator hb r, map_smul, h1, map_smul, wordClass, F.reflect_class,
      smul_comm (wordWeight c a m w)]
    refine congrArg (fun n : ℕ => (-1 : ℂ) ^ n • _) ?_
    exact ((u.reading (wordMomentum c m w) y).degree_eq hb).symm.trans (r.degree_eq hb)
  · obtain ⟨z, hz⟩ := evaluate_scalar (a := a) (m := m) hb hw
    rw [hz, raiseClass_scalar, map_zero, smul_zero]

/-- Twice the parity projection of an element of the ideal. -/
theorem Both.word (w : JetWord ν H) {r : R} (hr : r ∈ P.ideal) :
    Both u hb P d (F.paritySum P.parity d (F.wordClass w ⊗ₜ[ℂ] r))
      (F.paritySum P.parity d
        (u.raiseClass hb (evaluate hb.odd_eq a m (F.operator w)) ⊗ₜ[ℂ] r)) := by
  let f := degree F.odd w
  have h (y : In F.odd H) (hy : reflectIn F.odd H y = (-1 : ℂ) ^ f • y) :
      F.paritySum P.parity d (y ⊗ₜ[ℂ] r) = y ⊗ₜ[ℂ] (r + (-1 : ℂ) ^ (d+f) • P.parity r) := by
    rw [paritySum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, hy, AlgHom.toLinearMap_apply, ← TensorProduct.smul_tmul',
      smul_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul, pow_add]
  refine ⟨Unit, inferInstance, fun _ => w, fun _ => d+f, fun _ => r + (-1 : ℂ) ^ (d+f) • P.parity r,
    fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
  · change (-1 : ℂ) ^ (f+(d+f)) = _
    rw [show f+(d+f) = d+(f+f) by omega, pow_add, pow_add, negOne_sq, mul_one]
  · change r + _ ∈ _
    rw [Algebra.smul_def]
    exact add_mem hr (Ideal.mul_mem_left _ _ (P.stable r hr))
  · change P.parity (r + _) = _ • (r + _)
    rw [map_add, map_smul, P.invol r, smul_add, smul_smul, negOne_sq, one_smul, add_comm]
  · rw [h (F.wordClass w) (F.reflect_class _ _)]
    exact Fintype.sum_unique _
  · rw [h _ (raise_parity u hb w)]
    exact Fintype.sum_unique _

/-- The same for every operator. -/
theorem Both.operator (y : Alg F.odd H) {r : R} (hr : r ∈ P.ideal) :
    Both u hb P d (F.paritySum P.parity d ((totalsOp F.odd H).mkQ (remove F.odd H y) ⊗ₜ[ℂ] r))
      (F.paritySum P.parity d (u.raiseClass hb (evaluate hb.odd_eq a m y) ⊗ₜ[ℂ] r)) := by
  refine jetProduct_induction F.odd (fun y => Both u hb P d
    (F.paritySum P.parity d ((totalsOp F.odd H).mkQ (remove F.odd H y) ⊗ₜ[ℂ] r))
    (F.paritySum P.parity d (u.raiseClass hb (evaluate hb.odd_eq a m y) ⊗ₜ[ℂ] r))) ?_ ?_ ?_ y
  · intro L
    by_cases hl : 0 < L.length
    · have h1 := Both.word (u := u) (hb := hb) (P := P) (d := d) (fromList L hl) hr
      have h2 : F.operator (fromList L hl) = jetProduct F.odd L := by
        rw [jetProduct_get, PairingData.operator]
        dsimp only [fromList]
        erw [tensor_separate, Letters.realize_monomial, one_smul, Letters.word]
        rfl
      rwa [F.fromList_class L hl, h2] at h1
    · obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
      have h : jetProduct F.odd ([] : List (Jet ν H)) = algebraMap ℂ _ 1 := (map_one _).symm
      have h' : evaluate hb.odd_eq a m (algebraMap ℂ (Alg F.odd H) 1) =
          AddMonoidAlgebra.single 0 (algebraMap ℂ _ 1) := AlgHom.commutes _ _
      rw [h, remove_scalar, map_zero, zero_tmul, map_zero, h', raiseClass_scalar, zero_tmul,
        map_zero]
      exact Both.zero
  · intro x y hx hy
    simp only [map_add, add_tmul]
    exact hx.add hy
  · intro z x hx
    simp only [map_smul, ← smul_tmul']
    exact hx.smul z

/-- An operator whose plane-wave value is zero as an interaction differs by total derivatives from
one whose raised class is zero. -/
theorem kernel_operator (u : Lift c a m) (hb : Background F G c) (x : In F.odd H)
    (hx : waveValue hb.odd_eq a m x = 0) : ∃ y : Alg F.odd H,
      (totalsOp F.odd H).mkQ (remove F.odd H y) = x ∧
        u.raiseClass hb (evaluate hb.odd_eq a m y) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp F.odd H).mkQ_surjective x
  let Q : Submodule ℂ (Waves G.odd H) :=
    { carrier := {w | ∃ z : Alg F.odd H, (totalsOp F.odd H).mkQ (remove F.odd H z) = 0 ∧
        u.raiseClass hb (evaluate hb.odd_eq a m z) = u.raiseClass hb w}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro w w' ⟨z, h1, h2⟩ ⟨z', h1', h2'⟩
        exact ⟨z + z', by rw [map_add, map_add, h1, h1', add_zero],
          by rw [map_add, map_add, h2, h2', map_add]⟩
      smul_mem' := by
        rintro s w ⟨z, h1, h2⟩
        exact ⟨s • z, by rw [map_smul, map_smul, h1, smul_zero],
          by rw [map_smul, map_smul, h2, map_smul]⟩ }
  have hQ : waveTotals G.odd H ≤ Q := by
    refine sup_le (iSup_le fun j => ?_) (iSup_le fun μ => ?_)
    · rintro _ ⟨w, rfl⟩
      refine ⟨(derivatives F.odd H).D j (u.raise hb w), ?_, ?_⟩
      · rw [remove_derivative]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _))
      · rw [evaluate_derivative, evaluate_raise]
    · rintro _ ⟨z, rfl⟩
      refine ⟨0, by simp, ?_⟩
      rw [map_zero, map_zero]
      exact (u.raiseClass_scalar hb μ z).symm
  have hy : evaluate hb.odd_eq a m y.val ∈ waveTotals G.odd H :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨z, h1, h2⟩ := hQ hy
  refine ⟨y.val - z, ?_, ?_⟩
  · rw [map_sub, map_sub, h1, sub_zero, remove_positive]
  · rw [map_sub, map_sub, h2, sub_self]

/-- **A coupling whose plane-wave value is zero.** It has a presentation such that the bodies of its
words, with one background letter in front, present zero. -/
theorem kernel (u : Lift c a m) (hb : Background F G c) (x : F.SpaceAt P d)
    (hx : (waveValue hb.odd_eq a m).rTensor R x.val = 0) :
    ∃ (B : Presentation F P d x) (X : WaveSum G P d) (B' : Presentation F P d 0),
      Bodies c a m B X ∧ Bodies c a m B' X := by
  have h1 : Both u hb P d x.val 0 := by
    let g := waveValue (odd := G.odd) hb.odd_eq a m
    let i := (P.ideal.restrictScalars ℂ).subtype
    have hc : x.val ∈ Operator.couplings P.parity F.odd H P.ideal d := x.prop
    unfold Operator.couplings at hc
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      LinearMap.smul_apply, LinearMap.id_apply] at hc
    obtain ⟨⟨z, hz⟩, hp⟩ := hc
    have h2 : g.rTensor (P.ideal.restrictScalars ℂ) z = 0 := by
      refine Module.Flat.lTensor_preserves_injective_linearMap (M := WaveIn G.odd H) i
        (Submodule.subtype_injective _) ?_
      rw [map_zero, ← hx, ← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
    obtain ⟨k, hk⟩ := (Module.Flat.rTensor_exact (M := P.ideal.restrictScalars ℂ)
      (LinearMap.exact_subtype_ker_map g) z).mp h2
    have h3 : Both u hb P d (F.paritySum P.parity d x.val) 0 := by
      rw [← hz, ← hk]
      clear hk h2 hz hp
      induction k using TensorProduct.inductionOn with
      | tmul κ r =>
        obtain ⟨y, h4, h5⟩ := kernel_operator u hb κ.val κ.prop
        have h6 := Both.operator (u := u) (hb := hb) (P := P) (d := d) y r.prop
        rw [h4, h5, zero_tmul, map_zero] at h6
        exact h6
      | add k k' h h' =>
        have h6 := h.add h'
        rw [add_zero, ← map_add, ← map_add, ← map_add] at h6
        exact h6
    have h4 : F.paritySum P.parity d x.val = (2 : ℂ) • x.val := by
      rw [paritySum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, hp, smul_smul,
        negOne_sq, one_smul, two_smul]
    have h5 := h3.smul (2 : ℂ)⁻¹
    rwa [h4, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), smul_zero] at h5
  obtain ⟨β, _, w, v, r, h2, h3, h4, h5, h6⟩ := h1
  let B : Presentation F P d x := ⟨β, inferInstance, w, v, r, h2, h3, h4, h5⟩
  obtain ⟨X, hX⟩ := bodies_exists hb a m B
  obtain ⟨f, B', hB', _, hf⟩ := u.exists_lift hb X
  have h0 : f = 0 := by
    refine Subtype.ext (hf.trans (Eq.trans ?_ h6))
    obtain ⟨e, he, h7, h8⟩ := hX
    refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_
    · obtain ⟨z, hz⟩ := evaluate_scalar (a := a) (m := m) hb (h8 j hj)
      rw [show evaluate hb.odd_eq a m (F.operator (w j)) = _ from hz, raiseClass_scalar, zero_tmul]
    · obtain ⟨⟨q⟩, h9, _, h10⟩ := h7 i
      rw [show evaluate hb.odd_eq a m (F.operator (w (e i))) = _ from evaluate_operator hb q,
        map_smul, smul_tmul, h9]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (u.raiseClass_word hb _ _).symm h10
  subst h0
  exact ⟨B, X, B', hX, hB'⟩

end Lift
end Wave
end HTProof.Pairing
end
