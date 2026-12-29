module

public import HTProof.Defect.Theory
public import HTProof.Examples.AddedFields
public import HTProof.Fields.AddedPotential
public import HTProof.Fields.SpectatorDensities

/-!
# Backgrounds in a theory which is linear in the momenta

Layer D, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a density
`F = ∑ b_a Q^a + W` which is linear in the momenta (`MomentumData`), and the defect is `ℂ^h × ℝ^t`.
Let `𝒬` be the charge with `𝒬 X^a = Q^a` and `𝒬 b_a = 0`.

**Descent.** A descent (`MomentumData.Descent`) consists of operators `O_I` without momenta, one for
each set `I` of holomorphic directions along the defect. The parity of `O_I` is that of `h+t+1+|I|`,
and

  `𝒬 O_I = ∑_j ± ∂_j O_(I ∪ j)`,

where the sum is over the directions `j` which are not in `I`, and the sign is `insertSign I j`. So
the charge of `O_∅` is a total derivative along the defect. An operator with `𝒬 O = 0` is a descent
with `O_I = 0` for `I ≠ ∅` (`Descent.ofClosed`), and for `h = 0` there are no others. For `h = 1`
there are two operators with `𝒬 O = ∂ O'` and `𝒬 O' = 0` (`Descent.ofPair`).

**The theorems.** Let `F` define a theory, and let `O_(m,I)` be such operators for the elements `m`
of a finite set `M`.

* `Descent.consistent`: the density `F + ∑ e_(m,I) (O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j))` with the
  backgrounds `e_(m,I)` and their sources `f_(m,I)` (`sourcedDensity`) defines a theory. This holds
  in every dimension, also without topological directions.
* `Descent.solution_iff`: let `δ` be a coupling on the defect without momenta of the bulk, `x` a
  small even parameter and `k_(m,n)` even parameters. The bulk with the backgrounds, with the
  parameter `x`, and the defect with the coupling `δ + ∑ ∂^n f_(m,∅) ⊗ k_(m,n)` define a theory if
  and only if

    `η_Y(F ⊗ x, δ) + (-1)^d ∑ [∂^n O_(m,∅)|_Y] ⊗ x k_(m,n) = 0`,

  where `d` is the dimension of the bulk and `n` is the order of the normal derivatives. So an
  anomaly of the defect of this form can be cancelled by backgrounds.
* `Descent.solution_add_iff`: finitely many densities `O_i` without momenta, for which every `𝒬 O_i`
  is a total derivative, can be added to the bulk with their own small even coefficients. The
  condition remains the same.

**The proof.** The fields `X^a` and `f_(m,I)` and their momenta `b_a` and `e_(m,I)` form one
cotangent theory, and the density with the backgrounds is linear in these momenta (`Descent.data`).
Its charge has the values `𝒬 X^a = Q^a` and `𝒬 f_(m,I) = O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j)`. Then
`𝒬² f_(m,I) = 0` (`Descent.charge_source`), because two directions have opposite signs in the two
orders (`sum_insertSign`). So the density solves the classical master equation, and this is
sufficient if there is a topological direction. Otherwise there can be terms with one loop, in which
all momenta are paired. Let `e_(m,I)` and `f_(m,I)` have the height `h + 1 - |I|` and the other
fields the height zero. In a word with a background this background is higher than the other
letters. So no word with a background occurs in a loop (`PairingData.loop_height`). The terms with
one loop are those of `F`, and they cancel because `F` defines a theory
(`PairingData.Consistent.add_higher`). The second theorem follows from the first one and from the
formula `FiniteCoupling.eta_sourced` for the vector field.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct Defect.Intrinsic Operator.PairingData
open scoped Classical

/-! ### Theories with more fields -/

namespace Operator

section Cotangent

variable {κ κ' : Type} {H T : ℕ} (o : κ → Bool) (o' : κ' → Bool)

/-- The fields `X^a` and their momenta as letters of a cotangent theory with more fields. -/
def intoCotangent (H T : ℕ) : LetterMap (cotangentOdd H T o) (cotangentOdd H T (Sum.elim o o')) :=
  ⟨Sum.map .inl .inl, fun _ => 1, by rintro (a | a) <;> rfl⟩

theorem intoCotangent_preserves : (intoCotangent o o' H T).Preserves (cotangent H T o)
    (cotangent H T (Sum.elim o o')) := by
  rintro (a | a) (b | b) <;> simp [intoCotangent, exchange, cotangentOdd]

/-- The cotangent theory of two sets of fields is the sum of the two cotangent theories. This is the
map of the letters. -/
def splitCotangent (H T : ℕ) : LetterMap (cotangentOdd H T (Sum.elim o o'))
    ((cotangent H T o).sum (cotangent H T o')).odd :=
  ⟨Equiv.sumSumSumComm κ κ' κ κ', fun _ => 1, by rintro ((a | a) | (a | a)) <;> rfl⟩

theorem splitCotangent_preserves : (splitCotangent o o' H T).Preserves
    (cotangent H T (Sum.elim o o')) ((cotangent H T o).sum (cotangent H T o')) := by
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
    simp [splitCotangent, exchange, cotangentOdd]

end Cotangent

end Operator

/-! ### Descent -/

namespace Operator.MomentumData

variable {κ M : Type} {h t r s : ℕ} {q : κ → Bool} (D : MomentumData (h+r) (t+s) q)

/-- **Descent along the defect.** An operator `O_∅` without momenta whose variation is a total
derivative along the defect, with operators `O_I` for the sets `I` of holomorphic directions along
the defect such that `𝒬 O_I = ∑_j ± ∂_j O_(I ∪ j)`. -/
structure Descent where
  /-- The operators `O_I`. -/
  operator : Finset (Fin h) → Alg (cotangentOdd (h+r) (t+s) q) (h+r)
  /-- They contain no momenta. -/
  base : ∀ I, operator I ∈ baseJets (h+r) (t+s) q
  /-- The parity of `O_I` is that of `h+t+1+|I|`, where `h+t` is the dimension of the defect. -/
  parity : ∀ I, Homogeneous (cotangentOdd (h+r) (t+s) q) (h+t+1+I.card) (operator I)
  /-- The variation of `O_I`. The sum is over the directions `j` which are not in `I`. -/
  closed : ∀ I, D.charge (operator I) = ∑ j ∈ Iᶜ, insertSign I j •
    (derivatives _ (h+r)).D (Fin.castAdd r j) (operator (insert j I))

namespace Descent

section Constructors

/-- **A closed operator** `O` without momenta, of the parity of `h+t+1`: its charge is zero. The
operators `O_I` with `I ≠ ∅` are zero. -/
def ofClosed {D : MomentumData (h+r) (t+s) q} {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
    (hO : O ∈ baseJets (h+r) (t+s) q) (hp : Homogeneous _ (h+t+1) O) (hc : D.charge O = 0) :
    D.Descent (h := h) where
  operator I := if I = ∅ then O else 0
  base I := by
    split_ifs
    exacts [hO, zero_mem _]
  parity I := by
    split_ifs with hI
    · rw [hI, Finset.card_empty, add_zero]
      exact hp
    · exact Homogeneous.zero
  closed I := by
    refine Eq.trans ?_ (Finset.sum_eq_zero fun j _ => ?_).symm
    · split_ifs
      exacts [hc, map_zero _]
    · rw [ite_eq_right (Finset.insert_ne_empty j I), map_zero, smul_zero]

@[simp] theorem ofClosed_empty {D : MomentumData (h+r) (t+s) q}
    {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hO : O ∈ baseJets (h+r) (t+s) q)
    (hp : Homogeneous _ (h+t+1) O) (hc : D.charge O = 0) : (ofClosed hO hp hc).operator ∅ = O :=
  (ite_eq_left rfl : (if (∅ : Finset (Fin h)) = ∅ then O else 0) = O)

theorem ofClosed_operator {D : MomentumData (h+r) (t+s) q}
    {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hO : O ∈ baseJets (h+r) (t+s) q)
    (hp : Homogeneous _ (h+t+1) O) (hc : D.charge O = 0) {I : Finset (Fin h)} (hI : I ≠ ∅) :
    (ofClosed hO hp hc).operator I = 0 :=
  (ite_eq_right hI : (if I = ∅ then O else 0) = 0)

variable {D : MomentumData (1+r) (t+s) q} {O O' : Alg (cotangentOdd (1+r) (t+s) q) (1+r)}

/-- **A pair of operators.** If there is one holomorphic direction along the defect, the descent is
a pair of operators `O` and `O'` without momenta, of the parities of `t+2` and `t+3`, with
`𝒬 O = ∂ O'` and `𝒬 O' = 0`, where `∂` is the derivative in this direction. -/
def ofPair (hO : O ∈ baseJets (1+r) (t+s) q) (hO' : O' ∈ baseJets (1+r) (t+s) q)
    (hp : Homogeneous _ (t+2) O) (hp' : Homogeneous _ (t+3) O')
    (hc : D.charge O = (derivatives _ (1+r)).D (Fin.castAdd r 0) O') (hc' : D.charge O' = 0) :
    D.Descent (h := 1) where
  operator I := if I = ∅ then O else O'
  base I := by split_ifs <;> assumption
  parity I := by
    split_ifs with hI
    · exact hp.congr (by rw [hI, Finset.card_empty]; congr 1; omega)
    · have h1 : I.card = 1 := le_antisymm (card_finset_fin_le I) (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hI))
      exact hp'.congr (by rw [h1]; congr 1; omega)
  closed I := by
    split_ifs with hI
    · subst hI
      simp [insertSign, hc]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have h1 : I = Finset.univ :=
        Finset.eq_univ_of_forall fun k => Subsingleton.elim j k ▸ hj
      rw [hc', h1, Finset.compl_univ, Finset.sum_empty]

@[simp] theorem ofPair_empty (hO : O ∈ baseJets (1+r) (t+s) q) (hO' : O' ∈ baseJets (1+r) (t+s) q)
    (hp : Homogeneous _ (t+2) O) (hp' : Homogeneous _ (t+3) O')
    (hc : D.charge O = (derivatives _ (1+r)).D (Fin.castAdd r 0) O') (hc' : D.charge O' = 0) :
    (ofPair hO hO' hp hp' hc hc').operator ∅ = O :=
  (ite_eq_left rfl : (if (∅ : Finset (Fin 1)) = ∅ then O else O') = O)

@[simp] theorem ofPair_singleton (hO : O ∈ baseJets (1+r) (t+s) q)
    (hO' : O' ∈ baseJets (1+r) (t+s) q) (hp : Homogeneous _ (t+2) O) (hp' : Homogeneous _ (t+3) O')
    (hc : D.charge O = (derivatives _ (1+r)).D (Fin.castAdd r 0) O') (hc' : D.charge O' = 0) :
    (ofPair hO hO' hp hp' hc hc').operator {0} = O' :=
  (ite_eq_right (Finset.singleton_ne_empty 0) : (if ({0} : Finset (Fin 1)) = ∅ then O else O') = O')

end Constructors

variable {D} (X : M → D.Descent)

/-! ### The cotangent theory of all fields -/

variable (M h t q) in
/-- The parities of the fields `X^a` and of the sources `f_(m,I)`. -/
abbrev fieldOdd : κ ⊕ (M × Finset (Fin h)) → Bool := Sum.elim q (sourceOdd M h t)

/-- The charge `O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j)` of the source `f_(m,I)`, in the cotangent theory
of the fields `X^a` and `f_(m,I)`. The sum is over the directions `j` which are not in `I`. -/
def sourceCharge (i : M × Finset (Fin h)) :
    Alg (cotangentOdd (h+r) (t+s) (fieldOdd M h t q)) (h+r) :=
  (intoCotangent q _ (h+r) (t+s)).alg ((X i.1).operator i.2) - ∑ j ∈ i.2ᶜ, insertSign i.2 j •
    (derivatives _ (h+r)).D (Fin.castAdd r j) (jet _ (.inl (.inr (i.1, insert j i.2))) 0)

/-- The height of a letter: `h + 1 - |I|` for the source `f_(m,I)` and the background `e_(m,I)`, and
zero for the fields `X^a` and their momenta. -/
def height : (κ ⊕ (M × Finset (Fin h))) ⊕ (κ ⊕ (M × Finset (Fin h))) → ℕ :=
  let l := Sum.elim (fun _ => 0) fun i => i.2ᶜ.card + 1
  Sum.elim l l

/-- The charge of a source contains no momenta, and only fields which are lower than the source. -/
theorem sourceCharge_lower (i : M × Finset (Fin h)) : sourceCharge X i ∈ Algebra.adjoin ℂ
    {y | ∃ c ∈ {c | c ∈ Set.range Sum.inl ∧ height c < i.2ᶜ.card + 1}, ∃ p,
      jet (cotangentOdd (h+r) (t+s) (fieldOdd M h t q)) c p = y} := by
  refine sub_mem (LetterMap.alg_mem_letterAlgebra ?_ ((X i.1).base i.2)) (sum_mem fun j hj =>
    Subalgebra.smul_mem _ ?_ _)
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, rfl⟩, Nat.succ_pos _⟩
  · rw [step]
    refine Algebra.subset_adjoin ⟨_, ⟨⟨_, rfl⟩, ?_⟩, _, rfl⟩
    change (insert j i.2)ᶜ.card + 1 < _
    rw [Finset.compl_insert]
    exact Nat.succ_lt_succ (Finset.card_erase_lt_of_mem hj)

/-- The source and its charge have opposite parities. -/
theorem sourceCharge_parity (i : M × Finset (Fin h)) :
    Homogeneous (cotangentOdd (h+r) (t+s) (fieldOdd M h t q)) ((sourceOdd M h t i).toNat + 1)
      (sourceCharge X i) := by
  rw [sourceCharge, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine (((intoCotangent q _ _ _).alg_homogeneous ((X i.1).parity i.2)).congr ?_).add
    (Homogeneous.smul _ (Homogeneous.sum _ fun j hj =>
      (((homogeneous_jet _ _ _).derivative _).congr ?_).smul _))
  · rw [pow_succ, sourceOdd, neg_one_pow_bodd, ← pow_succ]
    exact congrArg _ (by omega)
  · refine (neg_one_pow_bodd _).trans ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), ← add_assoc, pow_succ, pow_succ,
      sourceOdd, neg_one_pow_bodd]

/-- **The data of the density with the backgrounds**, which is linear in the momenta of the fields
`X^a` and `f_(m,I)`. The charge has the values `Q^a` on `X^a` and `sourceCharge` on the sources. -/
def data : MomentumData (h+r) (t+s) (fieldOdd M h t q) where
  Q := Sum.elim (fun a => (intoCotangent q _ _ _).alg (D.Q a)) (sourceCharge X)
  W := (intoCotangent q _ _ _).alg D.W
  baseQ := by
    rintro (a | i)
    · refine LetterMap.alg_mem_letterAlgebra ?_ (D.baseQ a)
      rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · refine Algebra.adjoin_mono ?_ (sourceCharge_lower X i)
      rintro _ ⟨c, hc, p, rfl⟩
      exact ⟨c, hc.1, p, rfl⟩
  baseW := by
    refine LetterMap.alg_mem_letterAlgebra ?_ D.baseW
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  parityQ := by
    rintro (a | i)
    · exact (intoCotangent q _ _ _).alg_homogeneous (D.parityQ a)
    · exact sourceCharge_parity X i
  parityW := (intoCotangent q _ _ _).alg_homogeneous D.parityW

/-- The charge of an operator of the theory without backgrounds is the one in this theory. -/
theorem charge_image (x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)) :
    (data X).charge ((intoCotangent q _ _ _).alg x) = (intoCotangent q _ _ _).alg (D.charge x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, charge_scalar, charge_scalar, map_zero]
  | j i p =>
    rw [LetterMap.alg_jet, map_smul]
    refine (one_smul _ _).trans ?_
    rcases i with a | a
    · rw [charge_jet, LetterMap.alg_iterD]
      exact (data X).charge_jet (.inl a) p
    · rw [charge_momentum, map_zero]
      exact (data X).charge_momentum (.inl a) p
  | mul x y hx hy =>
    rw [map_mul, charge_mul, charge_mul, hx, hy, map_add, map_mul, map_mul, twist_odd _ odd_one,
      twist_odd _ odd_one, LetterMap.reflect_alg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The charge squares to zero on the sources**, `𝒬² f_(m,I) = 0`. The terms with the operators
cancel by the equations for `𝒬 O_(m,I)`. The other terms are second derivatives of sources, with
opposite signs for the two orders of the directions. -/
theorem charge_source (i : M × Finset (Fin h)) : (data X).charge (sourceCharge X i) = 0 := by
  have h1 (j : Fin h) (c : κ ⊕ (M × Finset (Fin h))) : (data X).charge
      ((derivatives _ (h+r)).D (Fin.castAdd r j) (jet _ (.inl c) 0)) =
        (derivatives _ (h+r)).D (Fin.castAdd r j) ((data X).Q c) := by
    rw [step, charge_jet, zero_add, iterD_single]
  have h2 := sum_insertSign i.2 (fun j k => (derivatives _ (h+r)).D (Fin.castAdd r j)
    ((derivatives _ (h+r)).D (Fin.castAdd r k) (jet (cotangentOdd (h+r) (t+s) (fieldOdd M h t q))
      (.inl (.inr (i.1, insert k (insert j i.2)))) 0))) fun j k => by
        rw [derivatives_commute, Finset.insert_comm]
  rw [sourceCharge, map_sub, charge_image, (X i.1).closed, map_sum, map_sum,
    ← Finset.sum_sub_distrib, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, h1, LetterMap.alg_derivative, ← smul_sub, ← map_sub]
  change _ • (derivatives _ (h+r)).D _ (_ - sourceCharge X (i.1, insert j i.2)) = _
  rw [sourceCharge, sub_sub_cancel, map_sum]
  simp only [map_smul]

/-- A field and its momentum have the same height. -/
theorem height_paired (i j : (κ ⊕ (M × Finset (Fin h))) ⊕ (κ ⊕ (M × Finset (Fin h))))
    (hp : (cotangent (h+r) (t+s) (fieldOdd M h t q)).pair i j ≠ 0) : height i = height j := by
  rcases i with a | a <;> rcases j with b | b
  · exact absurd rfl hp
  · by_cases hab : a = b
    · rw [hab]
      rfl
    · exact absurd (ite_eq_right hab) hp
  · by_cases hab : a = b
    · rw [hab]
      rfl
    · exact absurd (ite_eq_right hab) hp
  · exact absurd rfl hp

section Density

variable [Fintype κ]

/-- The density without backgrounds, in terms of the letters of the larger theory. -/
theorem image_density : (intoCotangent q (sourceOdd M h t) _ _).alg D.density =
    ∑ a, jet _ (.inr (.inl a)) 0 * (intoCotangent q _ _ _).alg (D.Q a) +
      (intoCotangent q _ _ _).alg D.W := by
  rw [MomentumData.density, map_add, map_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
  exact (LetterMap.alg_jet_mul _ _ _ _).trans (one_smul _ _)

/-- The words of the density without backgrounds have at most one momentum, and their letters have
height zero. -/
theorem image_words : (intoCotangent q (sourceOdd M h t) _ _).alg D.density ∈
    wordSpan (cotangentOdd (h+r) (t+s) (fieldOdd M h t q)) fun n a =>
      OneMomentum n a ∧ ∀ i : Fin n, height (a i) = 0 := by
  have h1 {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
      (intoCotangent q (sourceOdd M h t) _ _).alg x ∈ letterAlgebra _ _
        (Set.range (Sum.inl ∘ Sum.inl)) := by
    refine LetterMap.alg_mem_letterAlgebra ?_ hx
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  have h2 {n : ℕ} {b : Fin n → (κ ⊕ (M × Finset (Fin h))) ⊕ (κ ⊕ (M × Finset (Fin h)))}
      (hb : ∀ i, b i ∈ Set.range (Sum.inl ∘ Sum.inl)) (i : Fin n) :
        b i ∈ Set.range Sum.inl ∧ height (b i) = 0 := by
    obtain ⟨a, ha⟩ := hb i
    rw [← ha]
    exact ⟨⟨_, rfl⟩, rfl⟩
  rw [image_density]
  refine add_mem (sum_mem fun a _ => ?_) ?_
  · exact jet_mul_wordSpan _ _ _ (fun n b hb => ⟨oneMomentum_cons _ n b fun i => (h2 hb i).1,
      Fin.cases rfl fun i => (h2 hb i).2⟩) (adjoin_wordSpan _ _ (h1 (D.baseQ a)))
  · exact wordSpan_mono _ (fun n b hb => ⟨oneMomentum_base n b fun i => (h2 hb i).1,
      fun i => (h2 hb i).2⟩) (adjoin_wordSpan _ _ (h1 D.baseW))

variable [Fintype M]

omit [Fintype κ] in
/-- The words with a background have no other momentum, and the background is higher than the other
letters. -/
theorem background_words : ∑ i, jet _ (.inr (.inr i)) 0 * sourceCharge X i ∈
    wordSpan (cotangentOdd (h+r) (t+s) (fieldOdd M h t q)) fun n a => OneMomentum n a ∧
      ∀ i : Fin n, (a i).isRight = true → height (a i) ≠ 0 ∧
        ∀ j : Fin n, ¬(a j).isRight = true → height (a j) < height (a i) := by
  refine sum_mem fun i _ => jet_mul_wordSpan _ _ _ (fun n b hb =>
    ⟨oneMomentum_cons _ n b fun k => (hb k).1, Fin.cases (fun _ => ⟨Nat.succ_ne_zero _,
      Fin.cases (fun h => absurd rfl h) fun k _ => (hb k).2⟩) fun k hk => ?_⟩)
        (adjoin_wordSpan _ _ (sourceCharge_lower X i))
  obtain ⟨c, hc⟩ := (hb k).1
  rw [Fin.cons_succ, ← hc] at hk
  exact absurd hk Bool.false_ne_true

/-- The density with the backgrounds as a sum of these two parts. -/
theorem data_density : (data X).density = (intoCotangent q _ _ _).alg D.density +
    ∑ i, jet _ (.inr (.inr i)) 0 * sourceCharge X i := by
  rw [image_density, MomentumData.density, Fintype.sum_sum_type, add_right_comm]
  rfl

/-- The charge of the density with the backgrounds is a total derivative, up to a constant. -/
theorem charge_class (hF : (cotangent (h+r) (t+s) q).Consistent D.density) :
    (cotangent (h+r) (t+s) (fieldOdd M h t q)).localClass
      ((data X).charge (data X).density) = 0 := by
  rw [data_density, map_add, map_sum, Finset.sum_eq_zero fun i _ => ?_, add_zero, charge_image]
  · exact map_class (G := cotangent (h+r) (t+s) q) (G' := cotangent (h+r) (t+s) (fieldOdd M h t q))
      (intoCotangent q _ _ _).alg (LetterMap.alg_derivative _) (D.classical hF)
  · rw [charge_mul, charge_source, mul_zero, add_zero]
    exact (congrArg (· * _) ((data X).charge_momentum (.inr i) 0)).trans (zero_mul _)

/-- The density with the backgrounds defines a theory, as a density in the cotangent theory of the
fields `X^a` and `f_(m,I)`. -/
theorem data_consistent (hF : (cotangent (h+r) (t+s) q).Consistent D.density) :
    (cotangent (h+r) (t+s) (fieldOdd M h t q)).Consistent (data X).density := by
  have h1 := LetterMap.consistent (intoCotangent_preserves q (sourceOdd M h t))
    (cotangent_compatible _ _ _) hF
  have h2 := ((data X).density_parity hF.pos).add (h1.homogeneous.smul (-1))
  rw [data_density, neg_one_smul, add_neg_cancel_comm] at h2
  have h3 := ((data X).selfBracket_density hF.pos).trans
    ((congrArg _ (charge_class X hF)).trans (smul_zero _))
  rw [data_density] at h3 ⊢
  exact h1.add_higher h2 cotangent_ends height_paired image_words (background_words X) h3

end Density

/-! ### The theory with the backgrounds -/

/-- The operators of the theory without backgrounds as operators of the theory with backgrounds. -/
theorem split_image (x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)) :
    (splitCotangent q (sourceOdd M h t) _ _).alg ((intoCotangent q _ _ _).alg x) =
      (intoSourced M (cotangent (h+r) (t+s) q)).alg x := by
  rw [← LetterMap.alg_comp]
  refine congrArg (fun L => LetterMap.alg L x) (LetterMap.ext (funext ?_) (funext fun _ => ?_))
  · rintro (a | a) <;> rfl
  · exact one_mul 1

/-- The charge of a source is its variation `sourceVariation`. -/
theorem split_source (i : M × Finset (Fin h)) :
    (splitCotangent q (sourceOdd M h t) _ _).alg (sourceCharge X i) =
      sourceVariation (cotangent (h+r) (t+s) q) (fun m => (X m).operator) i.1 i.2 := by
  rw [sourceCharge, sourceVariation, map_sub, split_image, map_sum]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, LetterMap.alg_derivative, LetterMap.alg_jet]
  exact congrArg (fun x => _ • (derivatives _ (h+r)).D _ x) (one_smul _ _)

variable [Fintype κ] [Fintype M]

/-- The density with the backgrounds `e_m`, which multiply the operators of the families `X m`. -/
abbrev density : Alg (sourced M (cotangent (h+r) (t+s) q)).odd (h+r) :=
  sourcedDensity (cotangent (h+r) (t+s) q) D.density fun m => (X m).operator

/-- The density `data` in terms of the letters of the theory with the backgrounds. -/
theorem split_density :
    (splitCotangent q (sourceOdd M h t) _ _).alg (data X).density = density X := by
  rw [data_density, map_add, split_image, map_sum, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun I _ => ?_)
  rw [LetterMap.alg_jet_mul, split_source]
  exact one_smul _ _

/-- **The bulk with the backgrounds is a theory**, if the bulk without them is one. -/
theorem consistent (hF : (cotangent (h+r) (t+s) q).Consistent D.density) :
    (sourced M (cotangent (h+r) (t+s) q)).Consistent (density X) := by
  rw [← split_density]
  exact LetterMap.consistent (splitCotangent_preserves q (sourceOdd M h t))
    (sum_compatible (cotangent_compatible _ _ _) (cotangent_compatible _ _ _))
      (data_consistent X hF)

section Constructors

variable {t r s : ℕ}

/-- **The density for closed operators** is `F + ∑_m e_m O_m`, if there are no holomorphic
directions along the defect. -/
theorem density_ofClosed {D : MomentumData (0+r) (t+s) q}
    {O : M → Alg (cotangentOdd (0+r) (t+s) q) (0+r)} (hO : ∀ m, O m ∈ baseJets (0+r) (t+s) q)
    (hp : ∀ m, Homogeneous _ (0+t+1) (O m)) (hc : ∀ m, D.charge (O m) = 0) :
    density (fun m => ofClosed (hO m) (hp m) (hc m)) =
      (intoSourced M (cotangent (0+r) (t+s) q)).alg D.density +
        ∑ m, backgroundField _ m ∅ * (intoSourced M (cotangent (0+r) (t+s) q)).alg (O m) := by
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => ?_)
  rw [Fintype.sum_unique, sourceVariation, Finset.sum_eq_zero fun j _ => j.elim0, sub_zero]
  exact congrArg (_ * (intoSourced M (cotangent (0+r) (t+s) q)).alg ·)
    (ofClosed_empty (hO m) (hp m) (hc m))

/-- **The density for pairs of operators** is `F + ∑_m (e_m (O_m - ∂ f'_m) + e'_m O'_m)`. Here `e_m`
is the background for the empty set, and `f'_m` and `e'_m` are the source and the background for the
set with one direction. -/
theorem density_ofPair {D : MomentumData (1+r) (t+s) q}
    {O O' : M → Alg (cotangentOdd (1+r) (t+s) q) (1+r)} (hO : ∀ m, O m ∈ baseJets (1+r) (t+s) q)
    (hO' : ∀ m, O' m ∈ baseJets (1+r) (t+s) q) (hp : ∀ m, Homogeneous _ (t+2) (O m))
    (hp' : ∀ m, Homogeneous _ (t+3) (O' m))
    (hc : ∀ m, D.charge (O m) = (derivatives _ (1+r)).D (Fin.castAdd r 0) (O' m))
    (hc' : ∀ m, D.charge (O' m) = 0) :
    density (fun m => ofPair (hO m) (hO' m) (hp m) (hp' m) (hc m) (hc' m)) =
      (intoSourced M (cotangent (1+r) (t+s) q)).alg D.density + ∑ m,
        (backgroundField _ m ∅ * ((intoSourced M (cotangent (1+r) (t+s) q)).alg (O m) -
          (derivatives _ (1+r)).D (Fin.castAdd r 0) (sourceField _ m {0})) +
            backgroundField _ m {0} * (intoSourced M (cotangent (1+r) (t+s) q)).alg (O' m)) := by
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => ?_)
  rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} from rfl,
    Finset.sum_pair (Finset.singleton_ne_empty 0).symm]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (congrArg (_ * ·) ?_)
  · simp [sourceVariation, insertSign]
  · rw [sourceVariation, show ({0} : Finset (Fin 1))ᶜ = ∅ from rfl, Finset.sum_empty, sub_zero,
      ofPair_singleton]

end Constructors

end Descent

/-! ### Defects with sources -/

/-- The words of a density which is linear in the momenta can be joined only once: they have at most
one momentum, and every pairing contains a momentum. -/
theorem density_attached [Fintype κ] : D.density ∈ wordSpan (cotangentOdd (h+r) (t+s) q)
    (AttachedLetters (cotangent (h+r) (t+s) q) fun i => i.isRight = true) := by
  refine wordSpan_mono _ (fun n a ha => ⟨ha, fun i j hp => ?_⟩) D.density_word
  rcases hp with hp | hp
  · exact (em _).imp_right fun hi => not_not.mp (mt (cotangent_ends _ _ hp).mpr hi)
  · exact (em _).imp_right fun hi => (cotangent_ends _ _ hp).mpr hi

/-- The letters of an operator without momenta are paired only with momenta. -/
theorem baseJets_spectator {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
    (hx : x ∈ baseJets (h+r) (t+s) q) : x ∈ wordSpan (cotangentOdd (h+r) (t+s) q)
      (SpectatorLetters (cotangent (h+r) (t+s) q) fun i => i.isRight = true) := by
  refine wordSpan_mono _ (fun n a ha i => ?_) (adjoin_wordSpan _ _ hx)
  obtain ⟨c, hc⟩ := ha i
  have h0 : ¬(a i).isRight = true := by
    rw [← hc]
    exact Bool.false_ne_true
  exact ⟨h0, fun j hp => hp.elim (fun hp => not_not.mp (mt (cotangent_ends _ _ hp).mpr h0))
    fun hp => (cotangent_ends _ _ hp).mpr h0⟩

variable {κ' R : Type} [Ring R] [Algebra ℂ R] {A : PairingData κ' h t} {P : Parameters R}

variable {D} [Fintype κ] [Fintype M]

/-- **The criterion for a defect with sources.** Let the density `F` define a theory in the bulk,
and let the coupling `δ` on the defect contain no momenta of the bulk. The bulk with the
backgrounds, with the parameter `x`, and the coupling `δ + ∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` on the
defect define a theory with a defect if and only if

  `η_Y(F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_(m,∅)|_Y] ⊗ x k_(m,n) = 0`,

where `d` is the dimension of the bulk. The even parameters `k_(m,n)` need not be small. -/
theorem Descent.solution_iff (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P}
    {y : Family (Label (κ ⊕ κ) κ' r) h R} (hy : Presents (cotangent (h+r) (t+s) q) A P y δ.val)
    (hy' : ∀ k a c, (y.word k).label a = .inl c → c.1.isLeft = true)
    (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n) :
    HTProof.Defect.Solution (sourced M (cotangent (h+r) (t+s) q)) A hd hc
      (consistent X hF).compatible P
      ((sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx')
      (((intoSourcedMap M (cotangent (h+r) (t+s) q) A).coupling δ).add
        (sourceCoupling _ A P k hk)) ↔
      (HTProof.Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
        ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support,
          (theory (cotangent (h+r) (t+s) q).odd A r).localClass (restrictOp _ A
            (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  have h1 := FiniteCoupling.eta_sourced_eq_zero_iff (P := P) (cotangent_compatible (h+r) (t+s) q) hA
    hd hc hF.homogeneous D.density_attached (O := fun m => (X m).operator) (fun m => (X m).parity)
    (fun m I => baseJets_spectator ((X m).base I)) hx hx' (g := 0) (zero_mem _) hy
    (fun i a c hi => by rw [Sum.not_isRight]; exact hy' i a c hi) k hk
  have h2 : (intoSourced M (cotangent (h+r) (t+s) q)).space
      (0 : (cotangent (h+r) (t+s) q).SpaceAt P (h+r+(t+s))) = 0 := Subtype.ext (map_zero _)
  rw [h2, zero_add, zero_add] at h1
  exact Iff.trans ⟨fun S => S.defect, fun S => ⟨(consistent X hF).eta_loop P hx hx' _, S⟩⟩ h1

section Potential

omit [Fintype κ] in
/-- The image of a density without momenta contains no momenta. -/
theorem Descent.intoCotangent_base {κ' : Type} (o' : κ' → Bool)
    {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
    (intoCotangent q o' (h+r) (t+s)).alg x ∈ baseJets (h+r) (t+s) (Sum.elim q o') := by
  refine LetterMap.alg_mem_letterAlgebra ?_ hx
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl⟩

/-- The coupling with the density `data` in terms of the letters of the theory with the
backgrounds. -/
theorem Descent.split_interaction (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) : LetterMap.space (F := cotangent (h+r) (t+s) (fieldOdd M h t q))
      (F' := sourced M (cotangent (h+r) (t+s) q)) (splitCotangent q (sourceOdd M h t) _ _)
        ((data X).interaction hF.pos P hx hx') =
      (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx' :=
  (LetterMap.space_coupling _ _ hx hx').trans
    (PairingData.coupling_congr _ P (split_density X) _ _ hx hx')

omit [Fintype κ] [Fintype M] in
/-- The coupling with a density `O` in terms of the letters of the theory with the backgrounds. -/
theorem Descent.split_potential {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
    (hp : Homogeneous (cotangentOdd (h+r) (t+s) q) (h+r+(t+s)) O) {k' : R} (hk : k' ∈ P.ideal)
    (hk' : P.parity k' = k') :
    LetterMap.space (F := cotangent (h+r) (t+s) (fieldOdd M h t q))
      (F' := sourced M (cotangent (h+r) (t+s) q)) (splitCotangent q (sourceOdd M h t) _ _)
        ((cotangent (h+r) (t+s) (fieldOdd M h t q)).coupling P
          ((intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous hp) hk hk') =
      (intoSourced M (cotangent (h+r) (t+s) q)).space
        ((cotangent (h+r) (t+s) q).coupling P hp hk hk') :=
  (LetterMap.space_coupling _ _ hk hk').trans
    ((PairingData.coupling_congr _ P (split_image O) _ _ hk hk').trans
      (LetterMap.space_coupling (F' := sourced M (cotangent (h+r) (t+s) q)) _ hp hk hk').symm)

variable {ν : Type} [Fintype ν] {O : ν → Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
  (hO : ∀ i, O i ∈ baseJets (h+r) (t+s) q)
  (hp : ∀ i, Homogeneous (cotangentOdd (h+r) (t+s) q) (h+r+(t+s)) (O i))
  (hQ : ∀ i, (cotangent (h+r) (t+s) q).localClass (D.charge (O i)) = 0) {x : R} {k' : ν → R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : ∀ i, k' i ∈ P.ideal)
  (hk' : ∀ i, P.parity (k' i) = k' i)

include hO hQ in
/-- **The bulk with the backgrounds and additional densities without momenta** `O_i`, with their own
coefficients `k'_i`, solves the equation of the bulk, if every `𝒬 O_i` is a total derivative, up to
a constant. -/
theorem Descent.bulk_add (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) (z : ℂ) :
    (sourced M (cotangent (h+r) (t+s) q)).eta hF.pos (consistent X hF).compatible (P.withLoop z)
      (∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx') =
          0 := by
  let C := cotangent (h+r) (t+s) (fieldOdd M h t q)
  let C' := sourced M (cotangent (h+r) (t+s) q)
  let L := splitCotangent q (sourceOdd M h t) (h+r) (t+s)
  let g (i : ν) := C.coupling P ((intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous (hp i))
    (hk i) (hk' i)
  have h1 : L.space (F := C) (F' := C') ((data X).interaction hF.pos P hx hx' + ∑ i, g i) =
      ∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        C'.coupling P (consistent X hF).homogeneous hx hx' := by
    refine (LetterMap.space_add (F := C) (F' := C') L _ _).trans ((add_comm _ _).trans ?_)
    refine congrArg₂ (· + ·) ((LetterMap.space_sum (F := C) (F' := C') L g).trans ?_)
      (split_interaction X hF hx hx')
    exact Finset.sum_congr rfl fun i _ => split_potential (M := M) (hp i) (hk i) (hk' i)
  have h2 (i : ν) : C.localClass
      ((data X).charge ((intoCotangent q (sourceOdd M h t) _ _).alg (O i))) = 0 := by
    rw [charge_image]
    exact map_class (G := cotangent (h+r) (t+s) q) (G' := C) (intoCotangent q _ _ _).alg
      (LetterMap.alg_derivative _) (hQ i)
  have h3 := (data X).eta_add_family (fun i => intoCotangent_base (sourceOdd M h t) (hO i))
    (fun i => (intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous (hp i)) hF.pos (P.withLoop z)
      hx hx' hk hk'
  rw [Finset.sum_eq_zero fun i _ => (congrArg (· ⊗ₜ[ℂ] _) (h2 i)).trans (zero_tmul _ _), smul_zero,
    add_zero] at h3
  have h4 := h3.trans (congrArg Subtype.val ((data_consistent X hF).eta_loop P hx hx' z))
  refine Subtype.ext ((congrArg (fun g => (C'.eta hF.pos
    (consistent X hF).compatible (P.withLoop z) g).val) h1).symm.trans ?_)
  exact (LetterMap.eta_space (splitCotangent_preserves q (sourceOdd M h t)) hF.pos
    (cotangent_compatible _ _ _) (consistent X hF).compatible z _).trans
      ((congrArg _ h4).trans (map_zero _))

include hO hQ in
/-- **Terms without momenta do not change the criterion.** Add to the bulk of `solution_iff`
finitely many densities `O_i` without momenta, for example a superpotential and a Chern–Simons term,
with their own small even coefficients `k'_i`. If every `𝒬 O_i` is a total derivative, up to a
constant, the condition for the backgrounds and the coupling of the defect is the same as without
them. -/
theorem Descent.solution_add_iff (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P}
    {y : Family (Label (κ ⊕ κ) κ' r) h R} (hy : Presents (cotangent (h+r) (t+s) q) A P y δ.val)
    (hy' : ∀ k a c, (y.word k).label a = .inl c → c.1.isLeft = true)
    (k : M → (Fin r → ℕ) →₀ R) (hks : ∀ m n, P.parity (k m n) = k m n) :
    HTProof.Defect.Solution (sourced M (cotangent (h+r) (t+s) q)) A hd hc
      (consistent X hF).compatible P
      (∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx')
      (((intoSourcedMap M (cotangent (h+r) (t+s) q) A).coupling δ).add
        (sourceCoupling _ A P k hks)) ↔
      (HTProof.Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
        ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support,
          (theory (cotangent (h+r) (t+s) q).odd A r).localClass (restrictOp _ A
            (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  let G := cotangent (h+r) (t+s) q
  have hG := cotangent_compatible (h+r) (t+s) q
  have hs (i) := baseJets_spectator (t := t) (s := s) (h := h) (r := r) (hO i)
  have hb : ∀ k a c, (y.word k).label a = .inl c → ¬c.1.isRight = true :=
    fun i a c hi => by rw [Sum.not_isRight]; exact hy' i a c hi
  let W := smallSpan G P (Wall.wordsWithout (fun i => i.isRight = true) (h+r))
  have h3 : smallSpan G P {x | SpectatorLetters G (fun i => i.isRight = true) x.len x.label} ≤ W :=
    Submodule.span_mono fun _ ⟨w, hw, z⟩ => ⟨w, fun a => (hw a).1, z⟩
  let g (i : ν) := G.coupling P (hp i) (hk i) (hk' i)
  have hg (S : Finset ν) : (∑ i ∈ S, g i).val ∈ W := by
    rw [Submodule.coe_sum]
    exact sum_mem fun i _ => h3 (Wall.density_mem G (hp i) (hs i) (hk i))
  have h2 (S : Finset ν) : (FiniteCoupling.eta hd hc
      (∑ i ∈ S, g i + G.coupling P hF.homogeneous hx hx') δ).val =
        (FiniteCoupling.eta hd hc (G.coupling P hF.homogeneous hx hx') δ).val := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, zero_add]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm (g i), ← ih]
      exact FiniteCoupling.eta_add_spectator_density hG hA hd hc (hp i) (hs i) (hk i) (hk' i)
        (hg S) hy hb hF.homogeneous D.density_attached hx hx'
  have h1 := FiniteCoupling.eta_sourced_eq_zero_iff (P := P) hG hA hd hc hF.homogeneous
    D.density_attached (O := fun m => (X m).operator) (fun m => (X m).parity)
    (fun m I => baseJets_spectator ((X m).base I)) hx hx' (hg Finset.univ) hy hb k hks
  rw [h2 Finset.univ, LetterMap.space_sum] at h1
  exact Iff.trans ⟨fun S => S.defect, fun S => ⟨bulk_add hO hp hQ hx hx' hk hk' X hF _, S⟩⟩ h1

end Potential

end Operator.MomentumData

end HTProof.Pairing
end
