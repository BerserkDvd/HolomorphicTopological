module

public import HTProof.Fields.OperatorDerivations
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Variational derivatives on interactions

Layer F, F2. The Euler derivative of a density is a finite sum over its jets.
It annihilates constants and total derivatives and therefore gives a map
from interactions to local operators, without using any contractions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open scoped Classical

section Euler

variable {ι : Type} (odd : ι → Bool) {H : ℕ}

/-- An element depends on finitely many jets. -/
theorem partialJet_finite (a : ι) (x : Alg odd H) :
    {p : Fin H → ℕ | partialJet odd a p x ≠ 0}.Finite := by
  induction x using induction odd with
  | c z => simp [partialJet_scalar]
  | j i q =>
    refine (Set.finite_singleton q).subset fun p hp => ?_
    by_contra h
    exact hp (by rw [partialJet_jet, ite_eq_right fun h' => h h'.2.symm])
  | mul x y hx hy =>
    refine (hx.union hy).subset fun p hp => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hp (by rw [partialJet_mul, h.1, h.2, zero_mul, mul_zero, add_zero])
  | add x y hx hy =>
    refine (hx.union hy).subset fun p hp => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hp (by rw [map_add, h.1, h.2, add_zero])

theorem euler_finite (a : ι) (x : Alg odd H) : (Function.support fun p : Fin H → ℕ =>
    (-1 : ℂ) ^ (∑ c, p c) • iterD odd p (partialJet odd a p x)).Finite := by
  refine (partialJet_finite odd a x).subset fun p hp h => hp ?_
  change (-1 : ℂ) ^ (∑ c, p c) • iterD odd p (partialJet odd a p x) = 0
  rw [h, map_zero, smul_zero]

/-- **The variational derivative** in the field `φ^a`, with left derivatives. The sum over the
orders of the jets is finite. -/
def euler (a : ι) : Alg odd H →ₗ[ℂ] Alg odd H where
  toFun x := ∑ᶠ p : Fin H → ℕ, (-1 : ℂ) ^ (∑ c, p c) • iterD odd p (partialJet odd a p x)
  map_add' x y := by
    rw [← finsum_add_distrib (euler_finite odd a x) (euler_finite odd a y)]
    simp only [map_add, smul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_finsum' c (euler_finite odd a x)]
    simp only [map_smul, smul_comm c]

theorem euler_apply (a : ι) (x : Alg odd H) : euler odd a x =
    ∑ᶠ p : Fin H → ℕ, (-1 : ℂ) ^ (∑ c, p c) • iterD odd p (partialJet odd a p x) := rfl

/-- If an element contains no derivatives of `φ^a`, its variational derivative is the partial
derivative. -/
theorem euler_partial (a : ι) (x : Alg odd H) (h : ∀ p, p ≠ 0 → partialJet odd a p x = 0) :
    euler odd a x = partialJet odd a 0 x := by
  rw [euler_apply, finsum_eq_single _ 0 fun p hp => by rw [h p hp, map_zero, smul_zero]]
  simp [iterD_zero]

theorem euler_scalar (a : ι) (z : ℂ) : euler odd a (algebraMap ℂ (Alg odd H) z) = 0 := by
  rw [euler_partial odd a _ fun p _ => partialJet_scalar odd a p z, partialJet_scalar]

theorem Homogeneous.euler {odd : ι → Bool} {k : ℕ} (a : ι) {x : Alg odd H}
    (hx : Homogeneous odd k x) : Homogeneous odd (k + (odd a).toNat) (euler odd a x) := by
  rw [euler_apply, finsum_eq_sum _ (euler_finite odd a x)]
  exact Homogeneous.sum _ fun p _ =>
    ((derivation_homogeneous odd _ _ _ hx).iterD p).smul _

end Euler

section Variational

variable {ι : Type} (odd : ι → Bool) {H : ℕ}

/-- The commutator of the left derivative in the jet `∂^p φ^a` with a total derivative is the left
derivative in the jet with one derivative less. -/
theorem partialJet_commutator (a : ι) (p : Fin H → ℕ) (c : Fin H) (x : Alg odd H) :
    partialJet odd a p ((derivatives odd H).D c x) =
      (derivatives odd H).D c (partialJet odd a p x) +
        if 1 ≤ p c then partialJet odd a (p - Pi.single c 1) x else 0 := by
  induction x using induction odd with
  | c z => simp only [derivative_scalar, partialJet_scalar, map_zero, ite_self, add_zero]
  | j i q =>
    have h : q + Pi.single c 1 = p ↔ 1 ≤ p c ∧ q = p - Pi.single c 1 := by
      constructor
      · rintro rfl
        exact ⟨by simp, funext fun e => by simp⟩
      · rintro ⟨h1, rfl⟩
        funext e
        by_cases he : e = c
        · subst he
          simp [h1]
        · simp [he]
    have h0 : (derivatives odd H).D c (if i = a ∧ q = p then (1 : Alg odd H) else 0) = 0 := by
      split_ifs
      · rw [← map_one (algebraMap ℂ (Alg odd H)), derivative_scalar]
      · exact map_zero _
    rw [step, partialJet_jet, partialJet_jet, partialJet_jet, h0, zero_add]
    by_cases h1 : 1 ≤ p c <;> simp [h, h1]
  | mul x y hx hy =>
    simp only [Derivatives.leibniz, partialJet_mul, map_add, hx, hy, twist_derivative, add_mul,
      mul_add]
    split_ifs
    · abel
    · simp only [zero_mul, mul_zero]
      abel
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> abel

/-- The variational derivative of a total derivative is zero. -/
theorem euler_derivative (a : ι) (c : Fin H) (x : Alg odd H) :
    euler odd a ((derivatives odd H).D c x) = 0 := by
  let e : Fin H → ℕ := Pi.single c 1
  let f (p : Fin H → ℕ) : Alg odd H :=
    (-1 : ℂ) ^ (∑ i, p i) • iterD odd (p + e) (partialJet odd a p x)
  let g (p : Fin H → ℕ) : Alg odd H := if 1 ≤ p c then
    (-1 : ℂ) ^ (∑ i, p i) • iterD odd p (partialJet odd a (p - e) x) else 0
  have hf : (Function.support f).Finite := (partialJet_finite odd a x).subset fun p hp h => hp (by
    change _ • iterD odd (p + e) (partialJet odd a p x) = 0
    rw [h, map_zero, smul_zero])
  have hs : Function.support g ⊆ Set.range fun q : Fin H → ℕ => q + e := by
    intro p hp
    have h1 : 1 ≤ p c := by
      by_contra h
      exact hp (ite_eq_right h)
    refine ⟨p - e, funext fun i => ?_⟩
    by_cases hi : i = c
    · subst hi
      simp [e, h1]
    · simp [e, hi]
  have hg (q : Fin H → ℕ) : g (q + e) = -f q := by
    have h1 : 1 ≤ (q + e) c := by simp [e]
    have h2 : q + e - e = q := by
      funext i
      simp
    have h3 : ∑ i, (q + e) i = ∑ i, q i + 1 := by simp [e, Finset.sum_add_distrib]
    simp only [g, f, ite_eq_left h1]
    rw [h2, h3, pow_succ, mul_neg_one, neg_smul]
  have hg' : (Function.support g).Finite := by
    refine (hf.image fun q => q + e).subset fun p hp => ?_
    obtain ⟨q, rfl⟩ := hs hp
    refine ⟨q, fun h => hp ?_, rfl⟩
    rw [hg, h, neg_zero]
  have h1 : euler odd a ((derivatives odd H).D c x) = ∑ᶠ p, (f p + g p) := by
    rw [euler_apply]
    refine finsum_congr fun p => ?_
    rw [partialJet_commutator, map_add, smul_add, iterD_derivative]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [g]
    split_ifs
    · rfl
    · rw [map_zero, smul_zero]
  have h2 : ∑ᶠ p, g p = ∑ᶠ q, g (q + e) := by
    rw [← finsum_mem_range (f := g) (add_left_injective e), finsum_mem_def]
    refine finsum_congr fun p => ?_
    rw [Set.indicator_apply]
    split_ifs with hp
    · rfl
    · by_contra h0
      exact hp (hs h0)
  rw [h1, finsum_add_distrib hf hg', h2]
  simp only [hg]
  rw [finsum_neg_distrib, add_neg_cancel]

/-- **The variational derivative** in the field `φ^a`, for operators modulo total derivatives and
constants. -/
def PairingData.eulerClass {T : ℕ} (G : PairingData ι H T) (a : ι) :
    In G.odd H →ₗ[ℂ] Alg G.odd H :=
  (totalsOp G.odd H).liftQ ((euler G.odd a).comp (positive G.odd H).subtype) (by
    refine iSup_le fun c => ?_
    rintro _ ⟨y, rfl⟩
    exact euler_derivative G.odd a c y.val)

/-- The variational derivative of the class of an operator is the one of the operator. -/
theorem PairingData.eulerClass_class {T : ℕ} (G : PairingData ι H T) (a : ι) (x : Alg G.odd H) :
    G.eulerClass a (G.localClass x) = euler G.odd a x := by
  change euler G.odd a (x - algebraMap ℂ _ (constant G.odd H x)) = _
  rw [map_sub, euler_scalar, sub_zero]

/-- If an operator is a total derivative, up to a constant, its variational derivatives are zero. -/
theorem PairingData.euler_class {T : ℕ} (G : PairingData ι H T) (a : ι) {x : Alg G.odd H}
    (h : G.localClass x = 0) : euler G.odd a x = 0 := by
  rw [← G.eulerClass_class, h, map_zero]

end Variational

end HTProof.Pairing.Operator
end
