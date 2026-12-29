module

public import HTProof.Fields.AddedFields
public import HTProof.Fields.BackgroundFields

/-!
# Descent, and the theory with backgrounds if the bulk is linear in the momenta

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

These are descent equations, as for anomalies in gauge theories (see Barnich–Brandt–Henneaux,
hep-th/0002245, sections 9.2 and 10.6, and the papers of Stora and Zumino cited there). Here only
the holomorphic derivatives along the defect occur. For the anomaly on a surface see Costello
(arXiv:1610.04144, section 12.1), and for holomorphic theories on `ℂ²`
Bomans–Garner–Williams–Wu (arXiv:2509.16737, section 3.3.3).

**The theorem** (`Descent.consistent`). Let `F` define a theory, and let `O_(m,I)` be such operators
for the elements `m` of a finite set `M`. Then the density
`F + ∑ e_(m,I) (O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j))` with the backgrounds `e_(m,I)` and their sources
`f_(m,I)` (`sourcedDensity`) defines a theory. This holds in every dimension, also without
topological directions.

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
(`PairingData.Consistent.add_higher`).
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

end Operator.MomentumData

end HTProof.Pairing
end
