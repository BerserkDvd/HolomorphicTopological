module

public import HTProof.Fields.AppendJets
public import HTProof.Fields.DefectOneEdge
public import HTProof.Fields.InteractionMaps
public import HTProof.Fields.MapLetters
public import HTProof.Fields.OddShift
public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Fields.Wall.StepField
public import HTProof.Fields.PlaneWaveLifts

/-!
# Constant values of the additional letters

Layer F, for statement D13 of `SPEC.md`. A theory `F` has the letters of a given theory `G`, an even
letter `e` and a letter `f` (`StepLabels`). For a complex number `z` put `e = z`, `∂e = 0` and
`f = 0`. This is a homomorphism of the algebras of operators which commutes with the total
derivatives and with the parity. So it is defined on interactions, that is, on local operators
modulo total derivatives and constants (`StepLabels.evaluate`), maps couplings to couplings
(`StepLabels.evaluate_mem`), and commutes with the shift of a coupling by an odd parameter
(`StepLabels.evaluate_shift`).

The value of a word with letters `e` in front of a word of the given theory is the number
`StepWord.value z` times this word (`StepLabels.evaluate_toWord`). A word with only letters `e` goes
to a constant, which is zero as an interaction (`StepLabels.evaluate_pure`), and a word with a
letter `f` goes to zero (`StepLabels.evaluate_partner`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator TensorProduct OddExtension
open scoped Classical

variable {μ ν R : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R]

/-! ### Operators and their classes -/

section Classes

variable {F : PairingData μ H T} {G : PairingData ν H T}

theorem Operator.PairingData.wordClass_eq (F : PairingData μ H T) (x : JetWord μ H) :
    F.wordClass x = F.localClass (F.operator x) := rfl

variable {v : In F.odd H →ₗ[ℂ] In G.odd H}
  (hv : v.comp (reflectIn F.odd H) = (reflectIn G.odd H).comp v)

include hv

/-- A map which commutes with the parity maps couplings to couplings. -/
theorem map_couplings {τ : R →ₐ[ℂ] R} {I : Ideal R} {x : In F.odd H ⊗[ℂ] R}
    (hx : x ∈ couplings τ F.odd H I d) : v.rTensor R x ∈ couplings τ G.odd H I d := by
  obtain ⟨⟨y, rfl⟩, h1⟩ := hx
  refine ⟨⟨v.rTensor _ y, ?_⟩, ?_⟩
  · rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    rfl
  · generalize ((I.restrictScalars ℂ).subtype.lTensor (In F.odd H)) y = x at h1 ⊢
    have h2 : TensorProduct.map (reflectIn G.odd H) τ.toLinearMap (v.rTensor R x) =
        v.rTensor R (TensorProduct.map (reflectIn F.odd H) τ.toLinearMap x) := by
      rw [LinearMap.map_rTensor, LinearMap.rTensor_map, hv]
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h2.trans ?_))
    exact (congrArg _ (sub_eq_zero.mp (LinearMap.mem_ker.mp h1))).trans
      (map_smul (v.rTensor R) ((-1 : ℂ)^d) x)

/-- A map which commutes with the parity commutes with the shift by a new odd parameter. -/
theorem map_shift (P : Parameters R) (x w : In F.odd H ⊗[ℂ] R) :
    v.rTensor _ ((base P.parity).toLinearMap.lTensor _ x + F.moveTheta P w) =
      (base P.parity).toLinearMap.lTensor _ (v.rTensor R x) + G.moveTheta P (v.rTensor R w) := by
  rw [map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    rfl
  · rw [Operator.PairingData.moveTheta, Operator.PairingData.moveTheta, LinearMap.rTensor_map, hv,
      LinearMap.map_rTensor]

end Classes

/-! ### The labels of a theory with the additional letters -/

/-- **The labels of a theory `F` with the additional letters `e` and `f`.** The map `c` tells for a
label of `F` whether it is a label of the given theory `G`, the label of `e` (this is `.inr false`)
or the label of `f` (this is `.inr true`). The map `i` is the inclusion of the labels of `G`. -/
structure StepLabels (F : PairingData μ H T) (G : PairingData ν H T) (c : μ → ν ⊕ Bool) (i : ν → μ)
    (e : μ) : Prop where
  old : ∀ a, c (i a) = .inl a
  new : c e = .inr false
  of_old : ∀ m a, c m = .inl a → i a = m
  of_new : ∀ m, c m = .inr false → m = e
  odd_old : ∀ a, F.odd (i a) = G.odd a
  even : F.odd e = false

namespace StepLabels

variable {F : PairingData μ H T} {G : PairingData ν H T} {c : μ → ν ⊕ Bool} {i : ν → μ} {e : μ}
  (hc : StepLabels F G c i e)

/-- The value of the jet `∂^p` of a letter for `e = z`, `∂e = 0` and `f = 0`. -/
def letterAt (G : PairingData ν H T) (c : μ → ν ⊕ Bool) (z : ℂ) (m : μ) (p : Fin H → ℕ) :
    Alg G.odd H := match c m with
  | .inl a => jet G.odd a p
  | .inr false => if p = 0 then algebraMap ℂ _ z else 0
  | .inr true => 0

include hc

/-- The substitution `e = z`, `∂e = 0`, `f = 0` in the algebra of operators. -/
def evaluateAlg (z : ℂ) : Alg F.odd H →ₐ[ℂ] Alg G.odd H :=
  lift F.odd (letterAt G c z) fun m m' p q => by
    have ho (m : μ) (a) (hm : c m = .inl a) : F.odd m = G.odd a := by
      rw [← hc.of_old m a hm, hc.odd_old]
    have hs (m : μ) (hm : c m = .inr false) : F.odd m = false := hc.of_new m hm ▸ hc.even
    have hz (p : Fin H → ℕ) (x : Alg G.odd H) :
        (if p = 0 then algebraMap ℂ (Alg G.odd H) z else 0) * x =
          x * if p = 0 then algebraMap ℂ (Alg G.odd H) z else 0 := by
      split
      exacts [Algebra.commutes z x, (zero_mul x).trans (mul_zero x).symm]
    unfold letterAt
    rcases h1 : c m with a | _ | _ <;> rcases h2 : c m' with b | _ | _ <;>
      simp only [mul_zero, zero_mul, smul_zero]
    · rw [Operator.commute, exchange, exchange, ho m a h1, ho m' b h2]
    · rw [exchange, hs m' h2, hz]
      simp
    · rw [exchange, hs m h1, hz]
      simp
    · rw [exchange, hs m h1, hz]
      simp

theorem evaluateAlg_jet (z : ℂ) (m : μ) (p : Fin H → ℕ) :
    hc.evaluateAlg z (jet F.odd m p) = letterAt G c z m p := lift_jet _ _ _ m p

/-- The substitution commutes with the total derivatives. -/
theorem evaluateAlg_derivative (z : ℂ) (a : Fin H) (x : Alg F.odd H) :
    hc.evaluateAlg z ((derivatives F.odd H).D a x) =
      (derivatives G.odd H).D a (hc.evaluateAlg z x) := by
  induction x using Operator.induction with
  | c w => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j m p =>
    rw [step, evaluateAlg_jet, evaluateAlg_jet]
    unfold letterAt
    rcases c m with b | _ | _
    · exact (step G.odd b p a).symm
    · have h1 : p + Pi.single a 1 ≠ 0 := fun h => by simpa using congrFun h a
      dsimp only
      rw [ite_eq_right h1]
      split
      exacts [(derivative_scalar _ _ _).symm, (map_zero _).symm]
    · exact (map_zero _).symm
  | mul x y hx hy => rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul,
      Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The substitution commutes with the parity. -/
theorem evaluateAlg_reflect (z : ℂ) (x : Alg F.odd H) :
    hc.evaluateAlg z (reflectFields F.odd H x) = reflectFields G.odd H (hc.evaluateAlg z x) := by
  induction x using Operator.induction with
  | c w => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j m p =>
    rw [reflect_jet, map_smul, evaluateAlg_jet, letterAt]
    rcases h : c m with a | _ | _
    · dsimp only
      rw [reflect_jet, ← hc.of_old m a h, fieldSign, fieldSign, hc.odd_old]
    · dsimp only
      rw [hc.of_new m h, fieldSign, hc.even, ite_eq_right Bool.false_ne_true, one_smul]
      split
      · rw [AlgHom.commutes]
      · rw [map_zero]
    · exact (smul_zero _).trans (map_zero _).symm
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The inclusion of the operators of the given theory does not contain the additional letters. -/
theorem evaluate_include (z : ℂ) (x : Alg G.odd H) :
    hc.evaluateAlg z (mapLetters hc.odd_old x) = x := by
  induction x using Operator.induction with
  | c w => rw [AlgHom.commutes, AlgHom.commutes]
  | j b p => rw [mapLetters_jet, evaluateAlg_jet, letterAt, hc.old]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The substitution `e = z`, `∂e = 0`, `f = 0`** in interactions. -/
def evaluate (z : ℂ) : In F.odd H →ₗ[ℂ] In G.odd H :=
  descendAlg (hc.evaluateAlg z) (hc.evaluateAlg_derivative z)

theorem evaluate_reflect (z : ℂ) :
    (hc.evaluate z).comp (reflectIn F.odd H) = (reflectIn G.odd H).comp (hc.evaluate z) :=
  F.wordClass_ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, F.wordClass_eq, F.reflect_localClass, evaluate,
      descendAlg_class, descendAlg_class, G.reflect_localClass, hc.evaluateAlg_reflect]

/-- **The substitution maps couplings to couplings.** -/
theorem evaluate_mem (z : ℂ) {τ : R →ₐ[ℂ] R} {I : Ideal R} {x : In F.odd H ⊗[ℂ] R}
    (hx : x ∈ couplings τ F.odd H I d) : (hc.evaluate z).rTensor R x ∈ couplings τ G.odd H I d :=
  map_couplings (hc.evaluate_reflect z) hx

/-- The substitution commutes with the shift by a new odd parameter. -/
theorem evaluate_shift (P : Parameters R) (z : ℂ) (x w : In F.odd H ⊗[ℂ] R) :
    (hc.evaluate z).rTensor _ ((base P.parity).toLinearMap.lTensor _ x + F.moveTheta P w) =
      (base P.parity).toLinearMap.lTensor _ ((hc.evaluate z).rTensor R x) +
        G.moveTheta P ((hc.evaluate z).rTensor R w) := map_shift (hc.evaluate_reflect z) P x w

/-! ### The values of words -/

/-- The operator of the letters `e` goes to a number. -/
theorem evaluateAlg_letters (z : ℂ) {k : ℕ} (a : Fin k → μ) (ha : ∀ j, c (a j) = .inr false)
    (u : Fin k → MvPolynomial (Fin H) ℂ) :
    hc.evaluateAlg z ((F.fields.letters a).realize (tensorJets u)) =
      algebraMap ℂ _ (∏ j, constantCoeff (u j) * z) := by
  have h1 : constantCoeff (tensorJets u) = ∏ j, constantCoeff (u j) := by
    rw [tensorJets, map_prod]
    exact Finset.prod_congr rfl fun j _ => constantCoeff_rename _ _
  have h2 (w : Fin k → ℂ) : orderedProduct (fun j => algebraMap ℂ (Alg G.odd H) (w j)) =
      algebraMap ℂ _ (∏ j, w j) := by
    clear h1 ha
    induction k with
    | zero => simp [orderedProduct]
    | succ k ih =>
      rw [orderedProduct, ih (a ∘ Fin.succ) (u ∘ Fin.succ), Fin.prod_univ_succ, map_mul]
  rw [Finset.prod_mul_distrib, ← h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  generalize tensorJets u = P
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, add_mul, map_add]
  | monomial p w =>
    have h3 (j : Fin k) : hc.evaluateAlg z ((F.fields.letters a).jet j fun b => p (j, b)) =
        algebraMap ℂ _ (if (fun b => p (j, b)) = 0 then z else 0) := by
      change hc.evaluateAlg z (jet F.odd (a j) _) = _
      rw [evaluateAlg_jet, letterAt, ha j]
      dsimp only
      split <;> simp
    rw [Letters.realize_monomial, map_smul, Letters.word, map_orderedProduct]
    simp only [h3]
    rw [h2, Finset.prod_ite_zero, constantCoeff_monomial, Algebra.smul_def, ← map_mul]
    refine congrArg _ ?_
    by_cases hp : p = 0
    · subst hp
      have h4 : ∀ j ∈ Finset.univ, (fun b => (0 : Fin k × Fin H →₀ ℕ) (j, b)) = 0 :=
        fun _ _ => rfl
      rw [ite_eq_left rfl, ite_eq_left h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right hp, zero_mul, ite_eq_right, mul_zero]
      exact fun h => hp (Finsupp.ext fun q => congrFun (h q.1 (Finset.mem_univ _)) q.2)

/-- The operator of a word with letters `e` in front of it. -/
theorem operator_toWord (x : StepWord ν H) : F.operator (x.toWord i e) =
    (F.fields.letters fun _ : Fin x.len => e).realize (tensorJets x.jet) *
      mapLetters hc.odd_old (G.operator x.word) := by
  let L := F.fields.letters (Fin.append (fun _ : Fin x.len => e) (i ∘ x.word.label))
  change L.realize (tensorJets (Fin.append x.jet x.word.jet)) = _
  rw [← JetWord.append_tensor]
  refine (L.realize_append _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine Letters.map_realize L.first _ (AlgHom.id ℂ _) (fun j p => ?_) _
    exact congrArg (fun m => jet F.odd m p) (Fin.append_left _ _ j)
  · exact (Letters.map_realize (G.fields.letters x.word.label) L.second (mapLetters hc.odd_old)
      (fun j p => (mapLetters_jet hc.odd_old _ p).trans (congrArg (fun m => jet F.odd m p)
        (Fin.append_right (fun _ : Fin x.len => e) (i ∘ x.word.label) j).symm)) _).symm

/-- **The value of a word with letters `e` in front of it**, for `e = z`. -/
theorem evaluate_toWord (z : ℂ) (x : StepWord ν H) :
    hc.evaluate z (F.wordClass (x.toWord i e)) = x.value z • G.wordClass x.word := by
  rw [F.wordClass_eq, evaluate, descendAlg_class, hc.operator_toWord, map_mul,
    hc.evaluateAlg_letters z _ (fun _ => hc.new), hc.evaluate_include, ← Algebra.smul_def, map_smul]
  rfl

/-- A word with only letters `e` goes to a constant, which is zero as an interaction. -/
theorem evaluate_pure (z : ℂ) {x : JetWord μ H} (hx : ∀ j, c (x.label j) = .inr false) :
    hc.evaluate z (F.wordClass x) = 0 := by
  rw [F.wordClass_eq, evaluate, descendAlg_class, Operator.PairingData.operator,
    hc.evaluateAlg_letters z _ hx, G.localClass_scalar]

/-- A word with a letter `f` goes to zero. -/
theorem evaluate_partner (z : ℂ) {x : JetWord μ H} {j : Fin x.len}
    (hj : c (x.label j) = .inr true) : hc.evaluate z (F.wordClass x) = 0 := by
  have h1 (P : Jets (Fin x.len) H) :
      hc.evaluateAlg z ((F.fields.letters x.label).realize P) = 0 := by
    induction P using MvPolynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
    | monomial p w =>
      rw [Letters.realize_monomial, map_smul, Letters.word, map_orderedProduct,
        orderedProduct_zero _ j, smul_zero]
      change hc.evaluateAlg z (jet F.odd (x.label j) _) = _
      rw [evaluateAlg_jet, letterAt, hj]
  rw [F.wordClass_eq, evaluate, descendAlg_class, Operator.PairingData.operator, h1, map_zero]

end StepLabels

end HTProof.Pairing
end
