module

public import HTProof.Analysis.SuperTrace
public import HTProof.Examples.HolomorphicGauge
public import HTProof.Fields.DefectMomentum

/-!
# Closed loops of chiral fields on a holomorphic defect

Layer D, for statement D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^s` and the defect is `ℂ^h` with
`h ≥ 1`. The words on the defect are `b_i c^a Y^j`, with a restricted odd field `c^a` of the bulk, a
field `Y^j` of the defect and a momentum `b_i`, and their coefficients are the entries `N_a(i, j)`
of matrices which preserve the parity. The fields `c^a` are not paired on the defect. So a graph
with a loop is a closed loop of fields `Y` through `h+1` words.

* As for the holomorphic gauge theories in `HolomorphicGauge.lean`, the sum over the fields in the
  loop is a trace of a product of matrices, times a factor which has opposite signs for even and odd
  fields. So the supertrace occurs (`ChiralDefect.chain_joined`, `ChiralDefect.superCircuit_cycle`).
* For `h = 1` the class of the terms with one loop is `-∑ Str(N_p N_q) [∂c^p c^q]`
  (`ChiralDefect.loopClass_one`).
* For every `h` it is zero if the supertrace of the product of `h+1` matrices changes its sign when
  the order of the matrices is reversed (`ChiralDefect.loopClass_zero`), because the factor is the
  same for the reversed loop (`ChiralDefect.loopValue_reverse`). Its value is computed in
  `LoopValue.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct Defect.Intrinsic
open scoped Classical

namespace ChiralDefect

open DefectData (IsMomentum line_ends not_isMomentum paired_fields)
open GaugeTheory (bilin bilin_mem trilin derivation_bilin bilin_smul_left bilin_left bilin_right
  trilin_swap anticommute sum_coord)
open PairingData (loopPart loopPart_degree loopTotal pairs_le wordBracket_loop eta_one_loop)
open HolomorphicGauge (Pairings Follows circuit rest letters letters_site term term_pairs term_loop
  factor_loop loop_cycle loop_reverse sum_words reverse reverse_twice reverse_card reverse_joined
  reverse_label circuit_cycle connected_move)
open Abelian (Place kind site Joined loopSign loopSign_not)

section Words

variable {ι α κ : Type} {h t r s n : ℕ} (G : PairingData ι (h + r) (t + s)) (o : κ → Bool)
  (g : α → Jet ι r)

/-- The gauge field `c^a` on the defect: the restriction of the field `(g a).1` of the bulk, with
the normal derivatives `(g a).2`. -/
def ghost (a : α) : Alg (line G o).odd h := jet _ (.inl (g a)) 0

/-- The field `Y^j` on the defect. -/
def matter (j : κ) : Alg (line G o).odd h := jet _ (.inr (.inl j)) 0

/-- The momentum `b_i` of the field `Y^i`. -/
def momentum (i : κ) : Alg (line G o).odd h := jet _ (.inr (.inr i)) 0

/-- The letters of the word `b_i c^a Y^j`, for `w = (i, a, j)`. -/
def letter (w : κ × α × κ) : Fin 3 → Label ι (κ ⊕ κ) r :=
  ![.inr (.inr w.1), .inl (g w.2.1), .inr (.inl w.2.2)]

variable (h) in
/-- The word `b_i c^a Y^j`. -/
def word (w : κ × α × κ) : JetWord (Label ι (κ ⊕ κ) r) h := jetWord (letter g w) fun _ => 0

theorem letter_momentum (w : κ × α × κ) (k : Fin 3) : IsMomentum (letter g w k) ↔ k = 0 := by
  fin_cases k <;> simp [letter, IsMomentum]

/-- The labels of the letters in some words `b_i c^a Y^j`. -/
def chainLetters (w : Fin (n + 1) → κ × α × κ) : Place h n → Label ι (κ ⊕ κ) r :=
  letters (fun v => .inr (.inr (w v).1)) (fun v => .inl (g (w v).2.1))
    fun v => .inr (.inl (w v).2.2)

end Words

section Loops

variable {ι α κ : Type} {h r s n : ℕ} (G : PairingData ι (h + r) (0 + s)) (o : κ → Bool)
  (g : α → Jet ι r)

/-- A closed loop of an even field on the defect with the free letters `c^(a v)`, without the
matrices of the coupling. -/
def loopValue (p : Pairings h n) (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → α) :
    In (line G o).odd h :=
  loopSign p σ (decide (Odd (h + 0 - 1))) false • rest (line G o) p fun v => .inl (g (a v))

/-- The sum over the closed paths of the permutation `σ`, with one matrix for each point, and with
the sign `-1` for the paths through odd fields. -/
def superCircuit [Fintype κ] (N : Fin (n + 1) → Matrix κ κ ℂ) (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  ∑ f : Fin (n + 1) → κ, (-1) ^ (o (f 0)).toNat * ∏ v, N v (f (σ v)) (f v)

variable {G o g} {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
  {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hg : ∀ a, G.odd (g a).1 = true)

include hJ hg

/-- A closed loop for given labels of the letters. It contributes if the momentum in each word is
that of the field in the next word. -/
theorem term_chain (hh : 0 < h) (hj : Joined p) (hc : p.val.card = n + 1)
    (hp : (graph p).Connected) (m f : Fin (n + 1) → κ) (a : Fin (n + 1) → α)
    (ho : ∀ v, o (m v) = o (f v)) : term (line G o) (chainLetters g fun v => (m v, a v, f v)) p =
      (if m = f ∘ σ then (-1) ^ (o (f 0)).toNat else 0 : ℂ) • loopValue G o g p σ a := by
  by_cases hm : m = f ∘ σ
  · subst hm
    have h0 (v : Fin (n + 1)) : o (f v) = o (f 0) := by
      obtain ⟨i, hi⟩ := (loop_cycle hJ hp 0 v).exists_nat_pow_eq
      rw [← hi]
      clear hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
        exact ho _
    have h1 (v : Fin (n + 1)) : (line G o).odd (.inr (.inr ((f ∘ σ) v))) =
        (o (f 0) ^^ decide (Odd (h + 0 - 1))) := congrArg (· ^^ _) (h0 _)
    have h2 (v : Fin (n + 1)) : (line G o).odd (.inl (g (a v))) = true := hg _
    have h3 (v : Fin (n + 1)) : (line G o).odd (.inr (.inl (f v))) = o (f 0) := h0 v
    have h4 : ∏ v, (line G o).pair (.inr (.inr ((f ∘ σ) v))) (.inr (.inl (f (σ v)))) = 1 :=
      Finset.prod_eq_one fun v _ => ite_eq_left rfl
    rw [chainLetters, term_loop _ hj hc, factor_loop (line G o) hJ (line_compatible G o) hh h1 h2
      h3, h4, one_mul, ite_eq_left rfl, loopValue, smul_smul]
    congr 1
    cases o (f 0)
    · rw [Bool.false_xor]
      simp
    · have h := loopSign_not hJ hp (decide (Odd (h + 0 - 1))) false
      rw [Bool.not_false] at h
      rw [Bool.true_xor, h]
      simp
  · rw [ite_eq_right hm, zero_smul]
    by_contra h0
    refine hm (funext fun v => ?_)
    have hl (u : Fin (n + 1)) (k : Fin 3) : chainLetters g (fun v => (m v, a v, f v))
        (site u k : Place h n) = ![.inr (.inr (m u)), .inl (g (a u)), .inr (.inl (f u))] k :=
      letters_site u k
    have h1 := label_mem p (J v)
    rw [hJ] at h1
    split_ifs at h1 with h2 <;> have h3 := term_pairs h0 h1 <;> rw [hl, hl] at h3 <;> by_contra h4
    · exact h3 (ite_eq_right fun h5 => h4 h5.symm)
    · exact h3 (ite_eq_right h4)

end Loops

section Sums

variable {ι α κ : Type} {h r s n : ℕ} (G : PairingData ι (h + r) (0 + s)) (o : κ → Bool)
  (g : α → Jet ι r) [Fintype α] [Fintype κ] (N : α → Matrix κ κ ℂ)

/-- The summand of a matching, summed over all words `b_i c^a Y^j` with the coefficients
`N_a(i, j)`. -/
def chain (p : Pairings h n) : In (line G o).odd h :=
  ∑ w : Fin (n + 1) → κ × α × κ, (∏ v, N (w v).2.1 (w v).1 (w v).2.2) •
    term (line G o) (chainLetters g w) p

/-- **The class of the terms with one loop**, from the brackets of `h+1` words `b_i c^a Y^j` with
the coefficients `N_a(i, j)`. -/
def loopClass : In (line G o).odd h :=
  loopTotal (word h g) (fun w => N w.2.1 w.1 w.2.2) (line G o)

variable {G o g N}

omit [Fintype α] [Fintype κ] in
/-- The momentum `b_i` is paired only with the field `Y^i`. -/
theorem matter_joined {p : Pairings h n} {w : Fin (n + 1) → κ × α × κ}
    (h0 : term (line G o) (chainLetters g w) p ≠ 0) : Joined p := by
  intro f hf
  have hp : (line G o).pair (chainLetters g w (ofLex f).1) (chainLetters g w (ofLex f).2) ≠ 0 :=
    term_pairs h0 hf
  rw [chainLetters, letters, letters] at hp
  generalize kind (ofLex f).1 = k at hp ⊢
  generalize kind (ofLex f).2 = l at hp ⊢
  fin_cases k <;> fin_cases l <;> simp at hp ⊢ <;> exact absurd rfl hp

/-- The class of the terms with one loop is the sum over the closed loops. -/
theorem loopClass_eq : loopClass G o g N =
    ∑ p : Pairings h h with p.val.card = h + 1 ∧ Joined p, chain G o g N p := by
  have h1 : loopClass G o g N = ∑ p : Pairings h h with p.val.card = h + 1, chain G o g N p := by
    change ∑ w : Fin (h + 1) → κ × α × κ, (∏ v, N (w v).2.1 (w v).1 (w v).2.2) •
      ∑ p : Pairings h h with p.val.card = h + 1, term (line G o) (chainLetters g w) p = _
    simp only [Finset.smul_sum]
    exact Finset.sum_comm
  rw [h1, ← Finset.filter_filter]
  symm
  refine Finset.sum_filter_of_ne fun p _ h0 => ?_
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact matter_joined (right_ne_zero_of_smul hw)

/-- **Closed loops as traces.** The value of a closed loop is a sum over the labels `a` of its free
letters, the gauge fields. It depends on the coupling by the sum over the closed paths of the
matrices `N_a`. -/
theorem chain_joined {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
    {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hg : ∀ a, G.odd (g a).1 = true)
    (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) (hh : 0 < h) (hj : Joined p)
    (hc : p.val.card = n + 1) (hp : (graph p).Connected) : chain G o g N p =
      ∑ a : Fin (n + 1) → α, superCircuit o (fun v => N (a v)) σ • loopValue G o g p σ a := by
  rw [chain, sum_words]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [superCircuit, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 (m : Fin (n + 1) → κ) : (∏ v, N (a v) (m v) (f v)) •
      term (line G o) (chainLetters g fun v => (m v, a v, f v)) p =
        (if m = f ∘ σ then (-1) ^ (o (f 0)).toNat * ∏ v, N (a v) (f (σ v)) (f v) else 0 : ℂ) •
          loopValue G o g p σ a := by
    by_cases h0 : ∏ v, N (a v) (m v) (f v) = 0
    · rw [h0, zero_smul]
      split_ifs with hm
      · subst hm
        rw [show ∏ v, N (a v) (f (σ v)) (f v) = 0 from h0, mul_zero, zero_smul]
      · rw [zero_smul]
    · rw [term_chain hJ hg hh hj hc hp m f a fun v =>
        hN _ _ _ (Finset.prod_ne_zero_iff.mp h0 v (Finset.mem_univ v)), smul_smul]
      congr 1
      split_ifs with hm
      · subst hm
        exact mul_comm _ _
      · exact mul_zero _
  simp only [h1]
  rw [Finset.sum_eq_single (f ∘ σ) (fun m _ hm => by rw [ite_eq_right hm, zero_smul])
    (fun h0 => absurd (Finset.mem_univ _) h0), ite_eq_left rfl]

end Sums

section DimensionOne

variable {ι α κ : Type} {r s : ℕ} {G : PairingData ι (1 + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ}

/-- **The terms with one loop in dimension one** are `-∑ Str(N_p N_q) [∂c^p c^q]`. -/
theorem loopClass_one (hg : ∀ a, G.odd (g a).1 = true) (hN : ∀ a i j, N a i j ≠ 0 → o i = o j) :
    loopClass G o g N = -∑ p, ∑ q, superTrace o (N p * N q) •
      (line G o).localClass ((derivatives _ 1).D 0 (ghost G o g p) * ghost G o g q) := by
  obtain ⟨σ, J, hJ, h0, h1⟩ := BetaGamma.exists_swap BetaGamma.loop_joined BetaGamma.loop_card
  have hp : (graph BetaGamma.loop).Connected :=
    ((graph BetaGamma.loop).laman_two (H := 1) (T := 0) rfl).connected one_pos
      (two_pos.trans_eq BetaGamma.loop_card.symm)
  have hz : loopSign BetaGamma.loop σ false false = -1 := by
    rw [loopSign, Abelian.signs_eq, Fin.prod_univ_two, h0, h1]
    simp [Fin.prod_univ_three, Abelian.crossings_one hJ]
  have ht (M : Fin 2 → Matrix κ κ ℂ) : superCircuit o M σ = superTrace o (M 1 * M 0) := by
    rw [superCircuit, ← (finTwoArrowEquiv κ).symm.sum_comp, Fintype.sum_prod_type, superTrace_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two, h0, h1, mul_comm (M 1 i j)]
    rfl
  rw [loopClass_eq, Finset.sum_eq_single_of_mem BetaGamma.loop
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, BetaGamma.loop_card, BetaGamma.loop_joined⟩)
    fun p hp hn => ?_]
  · rw [chain_joined hJ hg hN one_pos BetaGamma.loop_joined BetaGamma.loop_card hp,
      ← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ht, superTrace_comm (hN _), loopValue, HolomorphicGauge.rest_loop,
      show decide (Odd (1 + 0 - 1)) = false by simp, hz, neg_one_smul, smul_neg]
    rfl
  · have hp := (Finset.mem_filter.mp hp).2
    exact absurd (BetaGamma.eq_loop hp.2 hp.1) hn

end DimensionOne

section Reverse

/-- In a product of elements which commute with `P`, one factor can be multiplied by `P`. -/
theorem prod_update {M : Type*} [Monoid M] {n : ℕ} (A : Fin n → M) (k : Fin n) {P : M}
    (h : ∀ v, Commute P (A v)) :
    (List.ofFn (Function.update A k (A k * P))).prod = (List.ofFn A).prod * P := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    induction k using Fin.cases with
    | zero =>
      have h1 : Commute P (List.ofFn fun i : Fin n => A i.succ).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact h _
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      rw [mul_assoc, h1.eq, mul_assoc]
    | succ k =>
      have h1 : (fun i : Fin n => Function.update A k.succ (A k.succ * P) i.succ) =
          Function.update (fun i => A i.succ) k (A k.succ * P) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp
        · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
      rw [h1, ih (fun i => A i.succ) k fun v => h _,
        Function.update_of_ne (Fin.succ_ne_zero k).symm, mul_assoc]

/-- For even matrices the sums over the closed paths of a cycle through all points and of the
inverse cycle are the supertraces of the products of the matrices in the two cyclic orders. -/
theorem superCircuit_cycle {κ : Type} [Fintype κ] {o : κ → Bool} {n : ℕ} (hn : 0 < n)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ u v, σ.SameCycle u v) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ N : Fin (n + 1) → Matrix κ κ ℂ,
      (∀ v i j, N v i j ≠ 0 → o i = o j) →
        superCircuit o N σ = superTrace o (List.ofFn (N ∘ τ)).prod ∧
          superCircuit o N σ⁻¹ = superTrace o (List.ofFn (N ∘ τ ∘ Fin.rev)).prod := by
  obtain ⟨τ, h⟩ := circuit_cycle hn hσ
  refine ⟨τ, fun N hN => ?_⟩
  -- one of the matrices is multiplied by the matrix `E` of the signs
  let E : Matrix κ κ ℂ := Matrix.diagonal fun j => (-1) ^ (o j).toNat
  let N' := Function.update N 0 (N 0 * E)
  have hE (v : Fin (n + 1)) : Commute E (N v) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : N v i j = 0
    · rw [h0, mul_zero, zero_mul]
    · rw [hN v i j h0, mul_comm]
  have h1 (ρ : Equiv.Perm (Fin (n + 1))) : superCircuit o N ρ = circuit N' ρ := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun v => N' v (f (ρ v)) (f v))]
    simp only [N', Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    rw [Matrix.mul_diagonal]
    ring
  have h2 (A : Matrix κ κ ℂ) : (A * E).trace = superTrace o A := by
    rw [Matrix.trace, superTrace_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
  have h3 (e : Fin (n + 1) ≃ Fin (n + 1)) : N' ∘ e =
      Function.update (N ∘ e) (e.symm 0) ((N ∘ e) (e.symm 0) * E) := by
    funext v
    by_cases hv : v = e.symm 0
    · subst hv
      simp [N']
    · rw [Function.update_of_ne hv, Function.comp_apply, Function.comp_apply]
      exact Function.update_of_ne
        (fun h' => hv (e.injective (h'.trans (e.apply_symm_apply 0).symm))) _ _
  have h4 (e : Fin (n + 1) ≃ Fin (n + 1)) :
      (List.ofFn (N' ∘ e)).prod.trace = superTrace o (List.ofFn (N ∘ e)).prod := by
    rw [h3, prod_update (N ∘ e) _ fun v => hE (e v), h2]
  refine ⟨?_, ?_⟩
  · rw [h1, (h N').1]
    exact h4 τ
  · rw [h1, (h N').2]
    exact h4 (Fin.revPerm.trans τ)

end Reverse

section Cancel

variable {ι α κ : Type} {h r s n : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool}
  {g : α → Jet ι r} (hg : ∀ a, G.odd (g a).1 = true)

include hg

/-- The closed loop of an even field and the reversed loop are equal. -/
theorem loopValue_reverse {p : Pairings h n} {σ : Equiv.Perm (Fin (n + 1))}
    {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J) (hh : 0 < h) (hn : n = h)
    (hj : Joined p) (hc : p.val.card = n + 1) (hp : (graph p).Connected) (j : κ)
    (a : Fin (n + 1) → α) : loopValue G o g (reverse p) σ⁻¹ a = loopValue G o g p σ a := by
  obtain ⟨J', hJ'⟩ := reverse_label hJ
  have h1 := loop_reverse (line G o) hJ (line_compatible G o) hh hn hj hc hp
    (b := .inr (.inr j)) (f := .inr (.inl j)) (c := fun v => (.inl (g (a v)) : Label ι (κ ⊕ κ) r))
      (ite_eq_left rfl) fun v => hg (a v)
  have h2 : (line G o).odd (.inr (.inr j)) = (o j ^^ decide (Odd (h + 0 - 1))) := rfl
  have h3 : (line G o).odd (.inr (.inl j)) = o j := rfl
  rw [h2, h3] at h1
  rw [loopValue, loopValue]
  cases hoj : o j <;> rw [hoj] at h1
  · rwa [Bool.false_xor] at h1
  · have h4 := loopSign_not hJ hp (decide (Odd (h + 0 - 1))) false
    have h5 := loopSign_not hJ' (connected_move _ hp) (decide (Odd (h + 0 - 1))) false
    rw [Bool.not_false] at h4 h5
    rw [Bool.true_xor, h4, h5, neg_smul, neg_smul] at h1
    exact neg_injective h1

variable [Fintype α] [Fintype κ] {N : α → Matrix κ κ ℂ} (hN : ∀ a i j, N a i j ≠ 0 → o i = o j)

include hN

/-- A closed loop and the reversed loop cancel, if the supertraces do. -/
theorem chain_cancel (hh : 0 < h) (hn : n = h) {p : Pairings h n} (hj : Joined p)
    (hc : p.val.card = n + 1) (hD : ∀ a : Fin (n + 1) → α,
      superTrace o (List.ofFn fun k => N (a k)).prod +
        superTrace o (List.ofFn fun k => N (a k.rev)).prod = 0) :
    chain G o g N p + chain G o g N (reverse p) = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
  · have h1 (q : Pairings h n) : chain G o g N q = 0 := Finset.sum_eq_zero fun w _ =>
      hκ.elim (w 0).1
    rw [h1, h1, add_zero]
  by_cases hL : (graph p).Laman h 0
  · have hp : (graph p).Connected := hL.connected hh (by omega)
    obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
    obtain ⟨J', hJ'⟩ := reverse_label hJ
    obtain ⟨τ, hτ⟩ := superCircuit_cycle (κ := κ) (o := o) (hn ▸ hh) (loop_cycle hJ hp)
    rw [chain_joined hJ hg hN hh hj hc hp, chain_joined hJ' hg hN hh (reverse_joined hj)
      (reverse_card.trans hc) (connected_move _ hp), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 := hτ (fun v => N (a v)) fun v => hN (a v)
    rw [loopValue_reverse hg hJ hh hn hj hc hp j, h1.1, h1.2, ← add_smul]
    exact smul_eq_zero_of_left (hD (a ∘ τ)) _
  · have h1 := HolomorphicGauge.term_off_laman (line G o) hL
    have h2 := HolomorphicGauge.reverse_off_laman (line G o) (line_compatible G o) hh hL
    simp only [chain, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]

/-- **The terms with one loop cancel**, if the supertrace of the product of `h+1` matrices changes
its sign when the order of the matrices is reversed. -/
theorem loopClass_zero (hh : 0 < h) (hD : ∀ a : Fin (h + 1) → α,
    superTrace o (List.ofFn fun k => N (a k)).prod +
      superTrace o (List.ofFn fun k => N (a k.rev)).prod = 0) : loopClass G o g N = 0 := by
  rw [loopClass_eq]
  have h1 (p : Pairings h h)
      (hp : p ∈ Finset.univ.filter fun p : Pairings h h => p.val.card = h + 1 ∧ Joined p) :=
    chain_cancel (G := G) hg hN hh rfl (Finset.mem_filter.mp hp).2.2
      (Finset.mem_filter.mp hp).2.1 hD
  refine Finset.sum_involution (fun p _ => reverse p) h1 (fun p hp h0 h' => h0 ?_) (fun p hp => ?_)
    fun p _ => reverse_twice
  · have h2 := h1 p hp
    rw [h', ← two_smul ℂ] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hp := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reverse_card.trans hp.1, reverse_joined hp.2⟩

end Cancel

end ChiralDefect

end HTProof.Pairing.Examples
end
