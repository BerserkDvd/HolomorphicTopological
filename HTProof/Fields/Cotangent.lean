module

public import HTProof.Fields.ClassicalBracket

/-!
# Couplings which are linear in the momenta

Layers F and D of `SPEC.md`, section 4.3. The cotangent theory (`cotangent`) has fields `X^a` of
any parities and a conjugate momentum `b_a` for each of them. Consider the densities

  `F = ∑_a b_a Q^a + W`,

where `Q^a` and `W` depend only on the jets of the fields `X` (`MomentumData.density`). They contain
the gauge theories of BF type with matter, superpotentials and Chern–Simons terms. The `Q^a` are
the characteristics of an odd evolutionary vector field `𝒬` on the fields `X` (`charge`).

For such words at most one loop is possible, and it vanishes if there is a topological direction.
So for `T ≥ 1`

  `η(F ⊗ r) = (-1)^(H+T) [𝒬 F] ⊗ r²`   (`MomentumData.eta_momentum`),

and the coupling is consistent if `𝒬 Q^a = 0` for all `a` and `𝒬 W` is a total derivative up to a
constant (`MomentumData.eta_momentum_zero`). The first condition says `𝒬² = 0`. Without topological
directions the same holds if `Q^a` contains only fields of smaller height than `X^a`, because then
no loop is possible (`MomentumData.eta_lowering_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

namespace PairingData

/-- No linear combination of the fields is unpaired. -/
def Nondegenerate [Fintype ι] (G : PairingData ι H T) : Prop :=
  ∀ v : ι → ℂ, (∀ j, ∑ i, v i * G.pair i j = 0) → v = 0

section Symmetry

variable (G : PairingData ι H T)

/-- The summands of the classical bracket of a density with itself are symmetric. -/
theorem selfBracket_symm (hd : 0 < H + T) (hG : G.fields.Compatible) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (e f : ι) :
    G.pair e f • G.localClass (euler G.odd e F * euler G.odd f F) =
      G.pair f e • G.localClass (euler G.odd f F * euler G.odd e F) := by
  have hc : G.pair f e = (-1 : ℂ) ^ (H + T) * exchange G.odd e f * G.pair e f := hG e f
  by_cases h0 : G.pair e f = 0
  · rw [hc, h0, mul_zero, zero_smul, zero_smul]
  have hp := G.parity e f h0
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  rw [homogeneous_commute (hF.euler e) (hF.euler f), map_smul, smul_smul, hc, exchange_eq]
  congr 1
  rw [mul_comm]
  congr 1
  rw [hd', Nat.add_sub_cancel] at hp
  rw [hd']
  cases h1 : G.odd e <;> cases h2 : G.odd f <;>
    simp only [h1, h2, Bool.toNat_true, Bool.toNat_false, add_zero, zero_add, mul_zero, mul_one,
      pow_zero, pow_one] at hp ⊢
  · have he : Even d := by
      by_contra h
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow] at hp
      norm_num at hp
    rw [((he.add_one).mul (he.add_one)).neg_one_pow, he.add_one.neg_one_pow]
  · have he : Odd d := by
      by_contra h
      rw [(Nat.not_odd_iff_even.mp h).neg_one_pow] at hp
      norm_num at hp
    rw [(he.add_one.mul_right _).neg_one_pow, he.add_one.neg_one_pow]
  · have he : Odd d := by
      by_contra h
      rw [(Nat.not_odd_iff_even.mp h).neg_one_pow] at hp
      norm_num at hp
    rw [(he.add_one.mul_left _).neg_one_pow, he.add_one.neg_one_pow]
  · have he : Even d := by
      by_contra h
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow] at hp
      norm_num at hp
    rw [((he.add_one).add_one.mul_right _).neg_one_pow, he.add_one.neg_one_pow]
    norm_num

end Symmetry

end PairingData

section Cotangent

variable (H T) (o : κ → Bool)

/-- The parities of the fields `X^a`, and of their momenta `b_a`, which are shifted by the parity
of `H+T-1`. -/
def cotangentOdd : κ ⊕ κ → Bool :=
  Sum.elim o fun a => o a ^^ decide (Odd (H + T - 1))

/-- The free theory of the fields `X^a` (`Sum.inl a`) and their momenta `b_a` (`Sum.inr a`), with
`⟨b_a, X^a⟩ = 1`. Graded symmetry fixes `⟨X^a, b_a⟩ = ±1`. -/
abbrev cotangent : PairingData (κ ⊕ κ) H T where
  odd := cotangentOdd H T o
  pair i j := match i, j with
    | .inr a, .inl b => if a = b then 1 else 0
    | .inl a, .inr b => if a = b then
        (-1) ^ (H + T) * exchange (cotangentOdd H T o) (.inl a) (.inr a) else 0
    | _, _ => 0
  parity i j h := by
    have key (a : κ) : (-1 : ℂ) ^ ((o a).toNat + (o a ^^ decide (Odd (H + T - 1))).toNat) =
        (-1) ^ (H + T - 1) := by
      by_cases hd : Odd (H + T - 1)
      · rw [hd.neg_one_pow]
        cases o a <;> simp [hd]
      · rw [(Nat.not_odd_iff_even.mp hd).neg_one_pow]
        cases o a <;> simp [hd]
    rcases i with a | a <;> rcases j with b | b
    · exact absurd rfl h
    · by_cases hab : a = b
      · subst hab
        exact key a
      · exact absurd (ite_eq_right hab) h
    · by_cases hab : a = b
      · subst hab
        rw [add_comm]
        exact key a
      · exact absurd (ite_eq_right hab) h
    · exact absurd rfl h

/-- The propagator of the cotangent theory is graded symmetric. -/
theorem cotangent_compatible : (cotangent H T o).fields.Compatible := by
  intro i j
  change (cotangent H T o).pair j i =
    (-1 : ℂ) ^ (H + T) * exchange (cotangentOdd H T o) i j * (cotangent H T o).pair i j
  have hs (i j : κ ⊕ κ) : exchange (cotangentOdd H T o) j i = exchange (cotangentOdd H T o) i j := by
    simp only [exchange, and_comm]
  have h2 (i j : κ ⊕ κ) : exchange (cotangentOdd H T o) i j * exchange (cotangentOdd H T o) i j =
      1 := by
    unfold exchange
    split_ifs <;> norm_num
  have h1 : (-1 : ℂ) ^ (H + T) * (-1) ^ (H + T) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rcases i with a | a <;> rcases j with b | b
  · simp
  · by_cases h : a = b
    · subst h
      simp only [↓reduceIte]
      linear_combination (-h1) * exchange (cotangentOdd H T o) (.inl a) (.inr a) *
        exchange (cotangentOdd H T o) (.inl a) (.inr a) - h2 (.inl a) (.inr a)
    · simp [h, Ne.symm h]
  · by_cases h : a = b
    · subst h
      simp [hs]
    · simp [h, Ne.symm h]
  · simp

theorem cotangent_nondegenerate [Fintype κ] : (cotangent H T o).Nondegenerate := by
  intro v hv
  funext i
  rcases i with a | a
  · have h := hv (.inr a)
    rw [Fintype.sum_sum_type] at h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero] at h
    refine (mul_eq_zero.mp h).resolve_right (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    unfold exchange
    split_ifs <;> norm_num
  · have h := hv (.inl a)
    rw [Fintype.sum_sum_type] at h
    simpa using h

/-- The operators which depend only on the jets of the fields `X`. -/
def baseJets : Subalgebra ℂ (Alg (cotangentOdd H T o) H) :=
  Algebra.adjoin ℂ {y | ∃ i ∈ Set.range (Sum.inl : κ → κ ⊕ κ), ∃ p, jet _ i p = y}

variable {H T o}

theorem baseJets_jet (a : κ) (p : Fin H → ℕ) :
    jet (cotangentOdd H T o) (.inl a) p ∈ baseJets H T o :=
  Algebra.subset_adjoin ⟨_, ⟨a, rfl⟩, p, rfl⟩

theorem partialJet_base (a : κ) (p : Fin H → ℕ) {x : Alg (cotangentOdd H T o) H}
    (hx : x ∈ baseJets H T o) : partialJet (cotangentOdd H T o) (.inr a) p x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
    rw [partialJet_jet, ite_eq_right fun h => Sum.inl_ne_inr h.1]
  | algebraMap z => exact partialJet_scalar _ _ _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- The derivatives of an operator without momenta contain no momenta. -/
theorem iterD_base (p : Fin H → ℕ) {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
    iterD _ p x ∈ baseJets H T o := by
  induction p using orders_induction with
  | zero => rwa [iterD_zero]
  | step p a ih =>
    rw [iterD_step]
    generalize iterD _ p x = x at ih
    induction ih using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
      rw [step]
      exact baseJets_jet _ _
    | algebraMap z =>
      rw [derivative_scalar]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivatives.leibniz]
      exact add_mem (mul_mem hx hy') (mul_mem hx' hy)

/-- The variational derivatives in the momenta of an operator without momenta are zero. -/
theorem euler_base {O : Alg (cotangentOdd H T o) H} (hO : O ∈ baseJets H T o) (a : κ) :
    euler (cotangentOdd H T o) (.inr a) O = 0 := by
  rw [euler_partial _ _ _ fun p _ => partialJet_base a p hO]
  exact partialJet_base a 0 hO

/-- The variational derivative in a momentum of the product of a momentum and an operator without
momenta. -/
theorem euler_momentum_mul {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o)
    (c a : κ) : euler (cotangentOdd H T o) (.inr a) (jet _ (.inr c) 0 * x) =
      if c = a then x else 0 := by
  have h (p : Fin H → ℕ) : partialJet (cotangentOdd H T o) (.inr a) p
      (jet (cotangentOdd H T o) (.inr c) 0 * x) = if c = a ∧ 0 = p then x else 0 := by
    rw [partialJet_mul, partialJet_base a p hx, mul_zero, add_zero, partialJet_jet]
    simp only [Sum.inr.injEq, ite_mul, one_mul, zero_mul]
  rw [euler_partial _ _ _ fun p h0 => (h p).trans (ite_eq_right fun h' => h0 h'.2.symm), h]
  simp only [and_true]

/-- The data of a density `∑ b_a Q^a + W`: the characteristics `Q^a` of an odd evolutionary vector
field on the fields `X` and an operator `W` in the fields `X`. -/
structure MomentumData (H T : ℕ) (o : κ → Bool) where
  Q : κ → Alg (cotangentOdd H T o) H
  W : Alg (cotangentOdd H T o) H
  baseQ : ∀ a, Q a ∈ baseJets H T o
  baseW : W ∈ baseJets H T o
  parityQ : ∀ a, Homogeneous (cotangentOdd H T o) ((o a).toNat + 1) (Q a)
  parityW : Homogeneous (cotangentOdd H T o) (H + T) W

namespace MomentumData

/-- The classical bracket of two densities without momenta vanishes. -/
theorem bracket_base [Fintype κ] {O O' : Alg (cotangentOdd H T o) H} (hO : O ∈ baseJets H T o)
    (hO' : O' ∈ baseJets H T o) : (cotangent H T o).classicalBracket O O' = 0 := by
  rw [PairingData.classicalBracket_apply]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => ?_
  rcases e with a | a <;> rcases f with c | c
  · exact zero_smul _ _
  · rw [show euler (cotangent H T o).odd (.inr c) O' = 0 from euler_base hO' c, mul_zero, map_zero,
      smul_zero]
  · rw [show euler (cotangent H T o).odd (.inr a) O = 0 from euler_base hO a, zero_mul, map_zero,
      smul_zero]
  · exact zero_smul _ _

variable (D : MomentumData H T o)

theorem characteristic_parity (i : κ ⊕ κ) : Homogeneous (cotangent H T o).odd
    (((cotangent H T o).odd i).toNat + 1) (Sum.elim D.Q (fun _ => 0) i) := by
  rcases i with a | a
  · exact D.parityQ a
  · exact Homogeneous.zero

/-- The odd evolutionary vector field `𝒬` with `𝒬 X^a = Q^a` and `𝒬 b_a = 0`. -/
def charge : Alg (cotangentOdd H T o) H →ₗ[ℂ] Alg (cotangentOdd H T o) H :=
  (cotangent H T o).evolution (Sum.elim D.Q fun _ => 0) D.characteristic_parity

theorem charge_jet (a : κ) (p : Fin H → ℕ) :
    D.charge (jet _ (.inl a) p) = iterD _ p (D.Q a) := derivation_jet _ _ _ _ _ _

theorem charge_momentum (a : κ) (p : Fin H → ℕ) : D.charge (jet _ (.inr a) p) = 0 :=
  (derivation_jet _ _ _ _ _ _).trans (map_zero _)

theorem charge_mul (x y : Alg (cotangentOdd H T o) H) :
    D.charge (x * y) = D.charge x * y + twist _ 1 x * D.charge y := derivation_mul _ _ _ _ _ _

theorem charge_scalar (z : ℂ) : D.charge (algebraMap ℂ _ z) = 0 := derivation_scalar _ _ _ _ _

theorem charge_iterD (p : Fin H → ℕ) (x : Alg (cotangentOdd H T o) H) :
    D.charge (iterD _ p x) = iterD _ p (D.charge x) :=
  (cotangent H T o).evolution_iterD _ _ p x

/-- The charge of an operator without momenta contains no momenta. -/
theorem charge_base {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
    D.charge x ∈ baseJets H T o := by
  have h1 {x : Alg (cotangentOdd H T o) H} (hx : x ∈ baseJets H T o) :
      twist _ 1 x ∈ baseJets H T o := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
      rw [twist_homogeneous 1 (homogeneous_jet _ _ _)]
      exact Subalgebra.smul_mem _ (baseJets_jet _ _) _
    | algebraMap z =>
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := hx
    rw [charge_jet]
    exact iterD_base _ (D.baseQ c)
  | algebraMap z =>
    rw [charge_scalar]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [charge_mul]
    exact add_mem (mul_mem hx hy') (mul_mem (h1 hx') hy)

variable [Fintype κ]

/-- The density `∑ b_a Q^a + W`. -/
def density : Alg (cotangentOdd H T o) H :=
  ∑ a, jet (cotangentOdd H T o) (.inr a) 0 * D.Q a + D.W

theorem density_parity (hd : 0 < H + T) :
    Homogeneous (cotangentOdd H T o) (H + T) D.density := by
  refine (Homogeneous.sum _ fun a _ => ?_).add D.parityW
  refine ((homogeneous_jet _ (.inr a) 0).mul (D.parityQ a)).congr ?_
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  change (-1 : ℂ) ^ ((o a ^^ decide (Odd (H + T - 1))).toNat + ((o a).toNat + 1)) = _
  rw [hd', Nat.add_sub_cancel, ← add_assoc, pow_succ, pow_succ]
  congr 1
  by_cases h : Odd d
  · rw [h.neg_one_pow]
    cases o a <;> simp [h]
  · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
    cases o a <;> simp [h]

/-- The variational derivative in a momentum. -/
theorem euler_density (a : κ) :
    euler (cotangentOdd H T o) (.inr a) D.density = D.Q a := by
  have h (c : κ) (p : Fin H → ℕ) : partialJet (cotangentOdd H T o) (.inr a) p
      (jet (cotangentOdd H T o) (.inr c) 0 * D.Q c) = if c = a ∧ p = 0 then D.Q c else 0 := by
    rw [partialJet_mul, partialJet_base a p (D.baseQ c), mul_zero, add_zero, partialJet_jet]
    by_cases hc : c = a
    · by_cases hp : p = 0
      · simp [hc, hp]
      · simp [hc, hp, Ne.symm hp]
    · simp [hc]
  have hp (p : Fin H → ℕ) : partialJet (cotangentOdd H T o) (.inr a) p D.density =
      if p = 0 then D.Q a else 0 := by
    rw [density, map_add, map_sum, partialJet_base a p D.baseW, add_zero]
    refine (Finset.sum_congr rfl fun c _ => h c p).trans ?_
    by_cases hp : p = 0 <;> simp [hp]
  rw [euler_partial _ _ _ fun p h0 => by rw [hp, ite_eq_right h0], hp, ite_eq_left rfl]

/-- The classical bracket of the density with itself. -/
theorem selfBracket_density (hd : 0 < H + T) :
    (cotangent H T o).selfBracket D.density =
      (2 : ℂ) • (cotangent H T o).localClass (D.charge D.density) := by
  have hv := (cotangent H T o).localClass_vary _ D.characteristic_parity D.density
  have hv : (cotangent H T o).localClass (D.charge D.density) = ∑ a,
      (cotangent H T o).localClass (D.Q a * euler (cotangentOdd H T o) (.inl a) D.density) := by
    rw [Fintype.sum_sum_type] at hv
    have h0 (a : κ) : (cotangent H T o).localClass ((0 : Alg (cotangentOdd H T o) H) *
        euler (cotangentOdd H T o) (.inr a) D.density) = 0 :=
      (congrArg _ (zero_mul _)).trans (map_zero _)
    exact hv.trans ((congrArg _ (Finset.sum_eq_zero fun a _ => h0 a)).trans (add_zero _))
  have hs (a c : κ) := (cotangent H T o).selfBracket_symm hd (cotangent_compatible H T o)
    (D.density_parity hd) (.inl a) (.inr c)
  have hm (a c : κ) : (cotangent H T o).pair (.inr a) (.inl c) •
      (cotangent H T o).localClass (euler (cotangent H T o).odd (.inr a) D.density *
        euler (cotangent H T o).odd (.inl c) D.density) = if a = c then
      (cotangent H T o).localClass (D.Q a * euler (cotangentOdd H T o) (.inl c) D.density) else 0 := by
    have he : euler (cotangent H T o).odd (.inr a) D.density = D.Q a := D.euler_density a
    rw [he]
    change (if a = c then (1 : ℂ) else 0) • _ = _
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  change ∑ e, ∑ f, (cotangent H T o).pair e f • (cotangent H T o).localClass _ = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
    hs, hm, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hv, two_smul]

/-- If `𝒬` annihilates the characteristics, only the term `W` contributes to `𝒬 F`. -/
theorem charge_density (h : ∀ a, D.charge (D.Q a) = 0) : D.charge D.density = D.charge D.W := by
  rw [density, map_add, map_sum, Finset.sum_eq_zero, zero_add]
  intro a _
  rw [charge_mul, charge_momentum, h, zero_mul, mul_zero, add_zero]

variable (hd : 0 < H + T) (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)

/-- The coupling with density `∑ b_a Q^a + W` and parameter `r`. -/
def interaction : (cotangent H T o).SpaceAt P (H + T) :=
  (cotangent H T o).coupling P (D.density_parity hd) hr he

/-- Eta of a density which is linear in the momenta, when its words are at tree level. -/
theorem eta_tree {C : (n : ℕ) → (Fin n → κ ⊕ κ) → Prop} (hC : (cotangent H T o).TreeKind C)
    (hw : D.density ∈ wordSpan _ C) :
    ((cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hr he)).val =
      (-1 : ℂ) ^ (H + T) • (cotangent H T o).localClass (D.charge D.density) ⊗ₜ[ℂ] (r * r) := by
  refine ((cotangent H T o).eta_classical hd (cotangent_compatible H T o) P hC
    (D.density_parity hd) hw hr he).trans ?_
  rw [D.selfBracket_density hd, ← smul_tmul', smul_smul]
  congr 1
  ring

/-- If `𝒬² = 0` and `𝒬 W` is a total derivative up to a constant, the coupling is a zero of eta. -/
theorem eta_tree_zero {C : (n : ℕ) → (Fin n → κ ⊕ κ) → Prop} (hC : (cotangent H T o).TreeKind C)
    (hw : D.density ∈ wordSpan _ C) (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hr he) = 0 := by
  apply Subtype.ext
  rw [D.eta_tree hd P hr he hC hw, D.charge_density hQ, hW, zero_tmul, smul_zero]
  rfl

end MomentumData

section Charge

/-- At most one letter of the word is a momentum. -/
def OneMomentum (n : ℕ) (a : Fin n → κ ⊕ κ) : Prop :=
  ∀ i j, (a i).isRight = true → (a j).isRight = true → i = j

theorem cotangent_ends (i j : κ ⊕ κ) (h : (cotangent H T o).pair i j ≠ 0) :
    i.isRight = true ↔ ¬j.isRight = true := by
  rcases i with a | a <;> rcases j with b | b
  · exact absurd rfl h
  · simp
  · simp
  · exact absurd rfl h

/-- With a topological direction, words with at most one momentum are at tree level. -/
theorem treeKind_momentum (hT : 1 ≤ T) : (cotangent H T o).TreeKind OneMomentum :=
  fun _ X hX => (cotangent H T o).treeLevel_of_charge X hT (fun i => i.isRight = true)
    cotangent_ends fun r i j => hX r i j

theorem oneMomentum_base (n : ℕ) (a : Fin n → κ ⊕ κ) (h : ∀ r, a r ∈ Set.range Sum.inl) :
    OneMomentum n a := by
  intro i _ hi
  obtain ⟨c, hc⟩ := h i
  rw [← hc] at hi
  exact absurd hi (by simp)

theorem oneMomentum_cons (c : κ) (n : ℕ) (a : Fin n → κ ⊕ κ)
    (h : ∀ r, a r ∈ Set.range Sum.inl) : OneMomentum (n + 1) (Fin.cons (.inr c) a) := by
  have h0 (i : Fin (n + 1)) (hi : ((Fin.cons (.inr c) a : Fin (n + 1) → κ ⊕ κ) i).isRight = true) :
      i = 0 := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      obtain ⟨e, he⟩ := h i
      rw [Fin.cons_succ, ← he] at hi
      exact absurd hi (by simp)
  exact fun i j hi hj => (h0 i hi).trans (h0 j hj).symm

variable [Fintype κ] (D : MomentumData H T o)

theorem MomentumData.density_word : D.density ∈ wordSpan (cotangentOdd H T o) OneMomentum := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_) ?_
  · exact jet_mul_wordSpan _ _ _ (oneMomentum_cons a) (adjoin_wordSpan _ _ (D.baseQ a))
  · exact wordSpan_mono _ oneMomentum_base (adjoin_wordSpan _ _ D.baseW)

variable (hT : 1 ≤ T) (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)

/-- **Eta of a density which is linear in the momenta**, with a topological direction. -/
theorem MomentumData.eta_momentum :
    ((cotangent H T o).eta (Nat.add_pos_right H hT) (cotangent_compatible H T o) P
      (D.interaction (Nat.add_pos_right H hT) P hr he)).val =
      (-1 : ℂ) ^ (H + T) • (cotangent H T o).localClass (D.charge D.density) ⊗ₜ[ℂ] (r * r) :=
  D.eta_tree _ P hr he (treeKind_momentum hT) D.density_word

/-- **Consistency of a density which is linear in the momenta**, with a topological direction:
`𝒬² = 0` on the fields `X` and `𝒬 W` is a total derivative up to a constant. -/
theorem MomentumData.eta_momentum_zero (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).eta (Nat.add_pos_right H hT) (cotangent_compatible H T o) P
      (D.interaction (Nat.add_pos_right H hT) P hr he) = 0 :=
  D.eta_tree_zero _ P hr he (treeKind_momentum hT) D.density_word hQ hW

end Charge

section Height

variable (ht : κ → ℕ)

/-- At most one letter is a momentum, and it is higher than the other letters. -/
def Descending (n : ℕ) (a : Fin n → κ ⊕ κ) : Prop :=
  OneMomentum n a ∧ ∀ i j, (a i).isRight = true → ¬(a j).isRight = true →
    Sum.elim ht ht (a j) < Sum.elim ht ht (a i)

/-- In any dimension, words with at most one momentum, which is higher than the other letters, are
at tree level. -/
theorem treeKind_height : (cotangent H T o).TreeKind (Descending ht) := by
  refine fun _ X hX => (cotangent H T o).treeLevel_of_height X (fun i => i.isRight = true)
    cotangent_ends (fun r i j => (hX r).1 i j) (Sum.elim ht ht) ?_ fun r i j => (hX r).2 i j
  intro i j h
  rcases i with a | a <;> rcases j with b | b
  · exact absurd rfl h
  · by_cases hab : a = b
    · rw [hab]
      rfl
    · exact absurd (ite_eq_right hab) h
  · by_cases hab : a = b
    · rw [hab]
      rfl
    · exact absurd (ite_eq_right hab) h
  · exact absurd rfl h

variable [Fintype κ] (D : MomentumData H T o)

/-- The characteristics `Q^a` contain only fields which are lower than `X^a`. -/
def MomentumData.Lowering : Prop := ∀ a, D.Q a ∈ Algebra.adjoin ℂ
  {y | ∃ i ∈ (Sum.inl : κ → κ ⊕ κ) '' {c | ht c < ht a}, ∃ p, jet (cotangentOdd H T o) i p = y}

theorem MomentumData.density_lower (h : D.Lowering ht) :
    D.density ∈ wordSpan (cotangentOdd H T o) (Descending ht) := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_) ?_
  · refine jet_mul_wordSpan _ _ _ (fun n b hb => ⟨oneMomentum_cons a n b fun r => ?_, ?_⟩)
      (adjoin_wordSpan _ _ (h a))
    · obtain ⟨c, -, hc⟩ := hb r
      exact ⟨c, hc⟩
    · intro i j hi hj
      have hr (r : Fin n) : ∃ c, ht c < ht a ∧ b r = .inl c := by
        obtain ⟨c, hc, h⟩ := hb r
        exact ⟨c, hc, h.symm⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hi hj
        | succ j =>
          obtain ⟨c, hc, h⟩ := hr j
          rw [Fin.cons_succ, Fin.cons_zero, h]
          exact hc
      | succ i =>
        obtain ⟨c, -, h⟩ := hr i
        rw [Fin.cons_succ, h] at hi
        exact absurd hi (by simp)
  · refine wordSpan_mono _ (fun n b hb => ⟨oneMomentum_base n b hb, fun i _ hi => ?_⟩)
      (adjoin_wordSpan _ _ D.baseW)
    obtain ⟨c, hc⟩ := hb i
    rw [← hc] at hi
    exact absurd hi (by simp)

/-- **Consistency in any dimension**, without topological directions, when the characteristics
lower a height. For a gauge theory this is a nilpotent gauge algebra which acts nilpotently on the
matter fields. -/
theorem MomentumData.eta_lowering_zero (hd : 0 < H + T) (P : Parameters R) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) (h : D.Lowering ht) (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent H T o).localClass (D.charge D.W) = 0) :
    (cotangent H T o).eta hd (cotangent_compatible H T o) P (D.interaction hd P hr he) = 0 :=
  D.eta_tree_zero hd P hr he (treeKind_height ht) (D.density_lower ht h) hQ hW

end Height

end Cotangent

end HTProof.Pairing.Operator
end
