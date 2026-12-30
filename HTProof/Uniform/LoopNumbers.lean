module

public import HTProof.Fields.WordValue
public import HTProof.Uniform.ComplexCoefficients
public import HTProof.Uniform.LocalDifferential

/-!
# The differential on local operators by the number of loops

Layer D, for statement M4 (c) of `SPEC.md`, section 8. Let the coupling be `x` times a sum of single traces with
complex coefficients, as in the gauge theories in `Examples/Quivers/`. A Laman graph with `l` loops has
`(H + T - 1) l + 1` vertices besides the local operator (`laman_loops`). So the differential `Q` on the local operators
is the sum over `l` of `x^((H + T - 1) l + 1) Q_l`, where `Q_l` belongs to the graphs with `l` loops
(`localDifferential_loops`, `localDifferential_traces`).

* `TraceFamily.loopPart_mem`: let `O` be a product of `b₀` closed words. In `Q_l(O)` there are only products of `b`
  closed words with `h` factors `ν_a` and a factor `(ħ²)^k` for which `2 k + b + h = b₀ + l`. This is Euler's relation
  for the surface of a graph (`surface_count`).
* `TraceFamily.oneLoop_trace`: so one loop maps a trace to a product of two traces, to one trace with a factor `ν_a`,
  whose value is `ħ N_a`, or, if no letter is left, to a constant with two such factors.
* `neighbours_of_closedLine`: with one loop there is a factor `ν_a` only if a letter of `O` and the next letter of its
  word are both in pairs. If `O` is a single trace, these are two different letters.
* `TraceFamily.oneLoop_traces`: one loop maps a product of two traces to terms in which the traces and the factors `ν_a`
  are together three, or one with a factor `ħ²`. The first ones come from one of the two traces, by
  `localDifferential_genus_zero`. In the others the two traces are joined to one.

For `H = 2` and `T = 0` these are the statements on the differential at one loop in Budzik–Gaiotto–Kulp–Williams–Wu–Yu,
arXiv:2306.01039, section 5.2, for the holomorphic twist of gauge theories in four dimensions. There the traces have
other factors `N`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open scoped Classical

variable {ι A : Type} {q : Types ι A} {H T : ℕ}

/-! ## Numbers of traces and of closed index lines -/

variable (odd : ι → Bool) (q H) in
/-- **Products of `b` closed words with the coefficient `(ħ²)^k ν_(a_1) ⋯ ν_(a_h)`**: their combinations. -/
def traceTerms (k b h : ℕ) : Submodule ℂ (Words odd H ⊗[ℂ] MvPolynomial (Option A) ℂ) :=
  Submodule.span ℂ {y | ∃ (r : ℕ) (i : Fin r → ι) (π : Perm (Fin r)) (Q : Jets (Fin r) H) (a : List A),
    q.Closed i π ∧ cycleCount π = b ∧ a.length = h ∧
      y = traces odd H i π Q ⊗ₜ[ℂ] (MvPolynomial.X none ^ k * (a.map fun c => MvPolynomial.X (some c)).prod)}

section Count

variable {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x)))

/-- **Euler's relation.** Twice the genus and the numbers of the new words and of the closed index lines are together
the number of the words at the vertices plus the number of the edges minus twice the number of the vertices but one. -/
theorem surface_count (hp : (graph p).Connected) : 2 * n + (2 * genus p (nextAll x) +
    cycleCount (newWords p (nextAll x)) + Fintype.card (ClosedLine p (nextAll x))) = ∑ v, (x v).words + p.val.card := by
  have h := genus_count (p := p) (owner_nextAll x) (owner_surjective x) hp
  rw [cycleCount_nextAll] at h
  omega

/-- There is at least one new word or closed index line. -/
theorem boundary_pos : 0 < cycleCount (newWords p (nextAll x)) + Fintype.card (ClosedLine p (nextAll x)) := by
  have h1 : cycleCount (Surface.boundary (places p) (nextAll x)) =
      cycleCount (newWords p (nextAll x)) + Fintype.card (ClosedLine p (nextAll x)) := Lines.cycleCount_eq _ _
  rw [← h1]
  exact cycleCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (JetWord.place (lists x) 0 ⟨0, (x 0).pos⟩).2) _

end Count

/-! ## The terms for one tuple of words -/

section Terms

variable (G : PairingData ι H T) (ε : ℂ)

/-- **The term of a matching** in the differential, without the coefficients of the words. -/
def loopTerm {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x))) :
    Words G.odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
  traces G.odd H (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x))
    (operatorJet G ε (labels (lists x)) p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ]
      surfacePolynomial p (nextAll x) q (labels (lists x))

variable (odd : ι → Bool) (q H) in
/-- The products of `b` closed words with the coefficients `(ħ²)^k ν_(a_1) ⋯ ν_(a_h)` for which `2 k + b + h` is the
given number and `b + h > 0`. -/
def eulerTerms (e : ℕ) : Submodule ℂ (Words odd H ⊗[ℂ] MvPolynomial (Option A) ℂ) :=
  ⨆ (t : ℕ × ℕ × ℕ) (_ : 0 < t.2.1 + t.2.2 ∧ 2 * t.1 + t.2.1 + t.2.2 = e), traceTerms q H odd t.1 t.2.1 t.2.2

/-- **The numbers of vertices and loops of a Laman graph**: with `l` loops there are `(H + T - 1) l + 2` vertices. -/
theorem laman_loops (hd : 0 < H + T) {n m : ℕ} {K : Graph (n + 2) m} (h : K.Laman H T) (hm : 0 < m) :
    ∃ l, m = n + 1 + l ∧ n = (H + T - 1) * l := by
  have h1 := laman_degree K hd h
  obtain ⟨D, hD⟩ : ∃ D, H + T = D + 1 := ⟨H + T - 1, by omega⟩
  rw [hD, Nat.add_sub_cancel] at h1
  rw [hD, Nat.add_sub_cancel]
  have h2 : (D + 1) * (n + 2) = D * n + 2 * D + n + 2 := by ring
  rcases Nat.eq_zero_or_pos D with rfl | h3
  · exact ⟨m - 1, by omega, by omega⟩
  have h4 : n + 1 ≤ m := by
    by_contra h5
    have h6 : D * m ≤ D * n := Nat.mul_le_mul_left D (by omega)
    omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h4
  have h5 : D * (n + 1 + l) = D * n + D + D * l := by ring
  exact ⟨l, rfl, by omega⟩

/-- The term of a matching is zero unless the matching has a Laman graph and all pairings of its pairs are not zero. -/
theorem loopTerm_support {n : ℕ} {x : Fin (n + 1) → TraceWord q H} {p : Matching (owner (lists x))}
    (h : loopTerm G ε x p ≠ 0) : p.val.Nonempty ∧ (graph p).Laman H T ∧
      ∀ e ∈ p.val, G.pair (labels (lists x) (ofLex e).1) (labels (lists x) (ofLex e).2) ≠ 0 := by
  have h1 : p.val.Nonempty ∧ (graph p).Laman H T := by
    by_contra h1
    exact h (by rw [loopTerm, operatorJet, ite_eq_right h1, LinearMap.zero_apply, map_zero, zero_tmul])
  refine ⟨h1.1, h1.2, fun e he => ?_⟩
  have h2 : ∏ e ∈ p.val, G.fields.coeff (labels (lists x)) e ≠ 0 := fun h2 =>
    h (by rw [loopTerm, operatorJet_eq_zero ε h2, LinearMap.zero_apply, map_zero, zero_tmul])
  have h3 := Finset.prod_ne_zero_iff.mp h2 e he
  rwa [show G.fields.coeff (labels (lists x)) e = G.pair (labels (lists x) (ofLex e).1) (labels (lists x) (ofLex e).2)
    from ite_eq_right (p.prop.ordered e he).ne] at h3

/-- **The numbers of traces and of factors `ν_a` for a graph with `l` loops**: if `n + 1` words and a local operator
have together `n + 1 + e` cyclic words, the term has `2 k + b + h = e + l`. -/
theorem loopTerm_mem (hd : 0 < H + T) (hq : Opposite q G) {n e l : ℕ} (x : Fin (n + 2) → TraceWord q H)
    (p : Matching (owner (lists x))) (he : ∑ v, (x v).words = n + 1 + e) (hp : p.val.card = n + 1 + l) :
    loopTerm G ε x p ∈ eulerTerms q H G.odd (e + l) := by
  by_cases h0 : loopTerm G ε x p = 0
  · rw [h0]
    exact zero_mem _
  obtain ⟨h4, h5, h6⟩ := loopTerm_support G ε h0
  have h7 := surface_count x p (h5.connected hd (Finset.card_pos.mpr h4))
  rw [he] at h7
  refine Submodule.mem_iSup_of_mem (genus p (nextAll x), cycleCount (newWords p (nextAll x)),
    Fintype.card (ClosedLine p (nextAll x))) (Submodule.mem_iSup_of_mem ⟨boundary_pos x p, by dsimp only; omega⟩ ?_)
  refine Submodule.subset_span ⟨_, _, newWords p (nextAll x),
    operatorJet G ε (labels (lists x)) p (tensorJets (jets (lists x))), (Finset.univ.toList.map fun c =>
    lineType p (nextAll x) q (labels (lists x)) c), closed_newWords (closed_nextAll x) (fun e he => hq _ _ (h6 e he)),
      rfl, by simp, ?_⟩
  rw [List.map_map, Finset.prod_map_toList]
  rfl

/-! ## The parts of the differential -/

/-- **The part of the differential with `n + 1` copies of the coupling and with `l` loops**, for a coupling which is a
sum of words `w_i` with complex coefficients `z_i`: the sum over the graphs with `n + 1` of these words, with the local
operator `O` at the last vertex, and with `n + 1 + l` edges. -/
def TraceFamily.graphPart (f : TraceFamily q H ℂ) (n l : ℕ) (O : TraceWord q H) :
    Words G.odd H ⊗[ℂ] MvPolynomial (Option A) ℂ :=
  (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ u : Fin (n + 1) → f.Index, (∏ v, f.coeff (u v)) •
    ∑ p with p.val.card = n + 1 + l, loopTerm G ε (finalWord (f.word ∘ u) O) p

/-- **The part of the differential with `l` loops.** The graphs have `(H + T - 1) l + 1` copies of the coupling. -/
def TraceFamily.loopPart (f : TraceFamily q H ℂ) (l : ℕ) (O : TraceWord q H) :
    Words G.odd H ⊗[ℂ] MvPolynomial (Option A) ℂ := f.graphPart G ε ((H + T - 1) * l) l O

/-- Other numbers of copies do not occur. -/
theorem TraceFamily.graphPart_eq_zero (hd : 0 < H + T) (f : TraceFamily q H ℂ) {n l : ℕ} (h : n ≠ (H + T - 1) * l)
    (O : TraceWord q H) : f.graphPart G ε n l O = 0 := by
  rw [graphPart, Finset.sum_eq_zero, smul_zero]
  refine fun u _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
  by_contra h0
  obtain ⟨h1, h2, -⟩ := loopTerm_support G ε h0
  obtain ⟨l', h3, h4⟩ := laman_loops hd h2 (Finset.card_pos.mpr h1)
  have h5 := (Finset.mem_filter.mp hp).2
  obtain rfl : l' = l := by omega
  exact h h4

/-- **The numbers of traces and of factors `ν_a` in the part with `l` loops.** Let the coupling be a sum of single
traces, and let `O` be a product of closed words. In the part with `l` loops of the differential of `O` there are only
products of `b` closed words with the coefficients `(ħ²)^k ν_(a_1) ⋯ ν_(a_h)` for which `2 k + b + h` is the number of
the words of `O` plus `l`. -/
theorem TraceFamily.loopPart_mem (hd : 0 < H + T) (hq : Opposite q G) {f : TraceFamily q H ℂ}
    (hf : ∀ i, (f.word i).words = 1) (l : ℕ) (O : TraceWord q H) :
    f.loopPart G ε l O ∈ eulerTerms q H G.odd (O.words + l) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp =>
    loopTerm_mem G ε hd hq _ p ?_ (Finset.mem_filter.mp hp).2))
  rw [Fin.sum_univ_castSucc, finalWord_last]
  refine congrArg (· + O.words) ?_
  refine (Finset.sum_congr rfl fun v _ => ?_).trans ((Finset.sum_const 1).trans (by simp))
  rw [finalWord_cast]
  exact hf (u v)

/-- One word or one factor `ν_a`. -/
theorem eulerTerms_one (odd : ι → Bool) :
    eulerTerms q H odd 1 ≤ traceTerms q H odd 0 1 0 ⊔ traceTerms q H odd 0 0 1 := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨k, b, h⟩ := t
  obtain ⟨h1, h2⟩ : 0 < b + h ∧ 2 * k + b + h = 1 := ht
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : (k = 0 ∧ b = 1 ∧ h = 0) ∨ (k = 0 ∧ b = 0 ∧ h = 1) := by omega
  · exact le_sup_left
  · exact le_sup_right

/-- Two words, or one word with a factor `ν_a`, or two factors. -/
theorem eulerTerms_two (odd : ι → Bool) : eulerTerms q H odd 2 ≤
    traceTerms q H odd 0 2 0 ⊔ traceTerms q H odd 0 1 1 ⊔ traceTerms q H odd 0 0 2 := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨k, b, h⟩ := t
  obtain ⟨h1, h2⟩ : 0 < b + h ∧ 2 * k + b + h = 2 := ht
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : (k = 0 ∧ b = 2 ∧ h = 0) ∨ (k = 0 ∧ b = 1 ∧ h = 1) ∨
    (k = 0 ∧ b = 0 ∧ h = 2) := by omega
  · exact le_sup_of_le_left le_sup_left
  · exact le_sup_of_le_left le_sup_right
  · exact le_sup_right

/-- Three words or factors `ν_a` together, or one of them with a factor `ħ²`. -/
theorem eulerTerms_three (odd : ι → Bool) : eulerTerms q H odd 3 ≤
    (traceTerms q H odd 0 3 0 ⊔ traceTerms q H odd 0 2 1 ⊔ traceTerms q H odd 0 1 2 ⊔
      traceTerms q H odd 0 0 3) ⊔ (traceTerms q H odd 1 1 0 ⊔ traceTerms q H odd 1 0 1) := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨k, b, h⟩ := t
  obtain ⟨h1, h2⟩ : 0 < b + h ∧ 2 * k + b + h = 3 := ht
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
    (k = 0 ∧ b = 3 ∧ h = 0) ∨ (k = 0 ∧ b = 2 ∧ h = 1) ∨ (k = 0 ∧ b = 1 ∧ h = 2) ∨ (k = 0 ∧ b = 0 ∧ h = 3) ∨
      (k = 1 ∧ b = 1 ∧ h = 0) ∨ (k = 1 ∧ b = 0 ∧ h = 1) := by omega
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right
  · exact le_sup_of_le_right le_sup_left
  · exact le_sup_of_le_right le_sup_right

section OneLoop

variable (hd : 0 < H + T) (hq : Opposite q G) {f : TraceFamily q H ℂ} (hf : ∀ i, (f.word i).words = 1)
  {O : TraceWord q H}
include hd hq hf

/-- **Without loops a trace is mapped to a trace**, or to a constant `ν_a`, if no letter is left. -/
theorem TraceFamily.tree_trace (hO : O.words = 1) :
    f.loopPart G ε 0 O ∈ traceTerms q H G.odd 0 1 0 ⊔ traceTerms q H G.odd 0 0 1 :=
  eulerTerms_one G.odd (by have h := loopPart_mem G ε hd hq hf 0 O; rwa [hO] at h)

/-- **One loop maps a trace to a product of two traces, or to one trace with a factor `ν_a`**, or to a constant with two
factors, if no letter is left. A factor `ν_a = ħ N_a` occurs only if two neighbouring letters of the trace are in pairs
(`neighbours_of_closedLine`). -/
theorem TraceFamily.oneLoop_trace (hO : O.words = 1) : f.loopPart G ε 1 O ∈
    traceTerms q H G.odd 0 2 0 ⊔ traceTerms q H G.odd 0 1 1 ⊔ traceTerms q H G.odd 0 0 2 :=
  eulerTerms_two G.odd (by have h := loopPart_mem G ε hd hq hf 1 O; rwa [hO] at h)

/-- **One loop on a product of two traces**: there are three traces or factors `ν_a` together, or one of them with a
factor `ħ²`. By `localDifferential_genus_zero` the first terms come from one of the two traces, and the other one does
not change. In the terms with `ħ²` the two traces are joined to one. -/
theorem TraceFamily.oneLoop_traces (hO : O.words = 2) : f.loopPart G ε 1 O ∈
    (traceTerms q H G.odd 0 3 0 ⊔ traceTerms q H G.odd 0 2 1 ⊔ traceTerms q H G.odd 0 1 2 ⊔
      traceTerms q H G.odd 0 0 3) ⊔ (traceTerms q H G.odd 1 1 0 ⊔ traceTerms q H G.odd 1 0 1) :=
  eulerTerms_three G.odd (by have h := loopPart_mem G ε hd hq hf 1 O; rwa [hO] at h)

end OneLoop

end Terms

/-! ## The differential as a sum over the numbers of loops -/

section Differential

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {G : PairingData ι H T} (f : TraceFamily q H ℂ) (x : R)

/-- **The coupling `x ∑ z_i w_i`** for a family of words `w_i` with complex coefficients `z_i`. -/
def TraceFamily.times : TraceFamily q H (Coeff A R) :=
  ⟨f.Index, f.finite, f.word, fun _ => 0, fun i => 1 ⊗ₜ[ℂ] (f.coeff i • x)⟩

/-- One term of the differential, with the coefficients. -/
theorem TraceFamily.operatorTerm_times (ε : ℂ) (O : TraceWord q H) {n : ℕ} (u : Fin (n + 1) → f.Index)
    (p : Matching (owner (lists (finalWord (f.word ∘ u) O)))) :
    operatorTerm G ε (finalWord ((f.times x).word ∘ u) O) (finalWord ((f.times x).parity ∘ u) 0)
      (finalWord ((f.times x).coeff ∘ u) 1) p = withParameter (x ^ (n + 1))
        ((∏ v, f.coeff (u v)) • loopTerm G ε (finalWord (f.word ∘ u) O) p) := by
  let X := finalWord (f.word ∘ u) O
  have h2 : collect (degree G.odd ∘ lists ((f.times x).word ∘ u)) ((f.times x).parity ∘ u) ((f.times x).coeff ∘ u)
      Finset.univ = (1 ⊗ₜ[ℂ] ((∏ v, f.coeff (u v)) • x ^ (n + 1)) : Coeff A R) := by
    refine Eq.trans (congrArg (collect _ _ · _) (funext fun v => ?_)) ((collect_even _ (fun v => f.coeff (u v))
      fun _ => (1 ⊗ₜ[ℂ] x : Coeff A R)).trans ?_)
    · exact tmul_smul _ _ _
    · rw [List.ofFn_const, List.prod_replicate, Algebra.TensorProduct.tmul_pow, one_pow, tmul_smul]
  have h3 : interchange (∑ i, ((f.times x).parity ∘ u) i) (O.degree G.odd) = 1 := by
    change (-1 : ℂ) ^ ((∑ _i, 0) * _) = 1
    rw [Finset.sum_const_zero, zero_mul, pow_zero]
  have h4 : tupleSurface X p R * (1 ⊗ₜ[ℂ] ((∏ v, f.coeff (u v)) • x ^ (n + 1))) =
      surfacePolynomial p (nextAll X) q (labels (lists X)) ⊗ₜ[ℂ] ((∏ v, f.coeff (u v)) • x ^ (n + 1)) :=
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl)
  unfold operatorTerm
  rw [degree_finalWord, collect_final, h2, h3, one_smul, mul_one, map_smul]
  refine (congrArg (_ ⊗ₜ[ℂ] ·) h4).trans ?_
  rw [tmul_smul, tmul_smul]
  rfl

/-- The differential of the coupling is a sum over the numbers of its copies and over the numbers of loops. -/
theorem TraceFamily.localOperator_times (hd : 0 < H + T) (ε : ℂ) (N : ℕ) (O : TraceWord q H) :
    ∀ᶠ M in Filter.atTop, (f.times x).localOperator G ε N O =
      ∑ n ∈ Finset.range N, ∑ l ∈ Finset.range M, withParameter (x ^ (n + 1)) (f.graphPart G ε n l O) := by
  have h1 : ∀ᶠ M in Filter.atTop, ∀ n ∈ Finset.range N, ∀ (u : Fin (n + 1) → f.Index)
      (p : Matching (owner (lists (finalWord (f.word ∘ u) O)))), p.val.card < M :=
    (Filter.eventually_all_finset _).mpr fun n _ => Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr
      fun p => Filter.eventually_gt_atTop _
  filter_upwards [h1] with M hM
  refine Finset.sum_congr rfl fun n hn => ?_
  have h2 (u : Fin (n + 1) → f.Index) (p : Matching (owner (lists (finalWord (f.word ∘ u) O)))) :
      loopTerm G ε (finalWord (f.word ∘ u) O) p =
        ∑ l ∈ Finset.range M, if p.val.card = n + 1 + l then loopTerm G ε (finalWord (f.word ∘ u) O) p else 0 := by
    by_cases h0 : loopTerm G ε (finalWord (f.word ∘ u) O) p = 0
    · simp only [h0, ite_self, Finset.sum_const_zero]
    obtain ⟨h3, h4, -⟩ := loopTerm_support G ε h0
    obtain ⟨l, h5, -⟩ := laman_loops hd h4 (Finset.card_pos.mpr h3)
    have h6 := hM n hn u p
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega)) fun l' _ hl => ite_eq_right (by omega),
      ite_eq_left h5]
  rw [← map_sum]
  simp only [TraceFamily.graphPart, ← Finset.smul_sum]
  rw [map_smul, Finset.sum_comm, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [← Finset.smul_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun p _ => h2 u p, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => f.operatorTerm_times x ε O u p

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- The words and coefficients define a uniform coupling, if the words have the parity `H + T` and `x` is a small even
parameter. -/
theorem TraceFamily.times_good (h1 : ∀ i, (-1 : ℂ) ^ (f.word i).degree G.odd = (-1) ^ (H + T)) {x : R}
    (hx : x ∈ P.ideal) (he : P.parity x = x) : (f.times x).Good G.odd P (fun _ => False) (H + T) := fun i =>
  ⟨h1 i, by
    change Coeff.parity A P (1 ⊗ₜ[ℂ] (f.coeff i • x)) = (-1 : ℂ) ^ 0 • 1 ⊗ₜ[ℂ] (f.coeff i • x)
    rw [Coeff.parity_tmul, map_smul, he, pow_zero, one_smul],
    .inl (Coeff.tmul_mem_ideal P _ ((P.ideal.restrictScalars ℂ).smul_mem _ hx))⟩

/-- **The differential as a sum over the numbers of loops.** Let the uniform coupling `g` be `x ∑ z_i w_i`, with closed
words `w_i` and complex coefficients `z_i`. The BRST differential of `g` on a product `O` of closed words is the finite
sum over `l` of `x^((H + T - 1) l + 1)` times the part with `l` loops. -/
theorem localDifferential_loops (h1 : ∀ i, (-1 : ℂ) ^ (f.word i).degree G.odd = (-1) ^ (H + T)) {x : R}
    (hx : x ∈ P.ideal) (he : P.parity x = x) {g : Space q G P (H + T)} (hg : g.val = (f.times x).sum G.odd)
    (O : TraceWord q H) : ∀ᶠ M in Filter.atTop, localDifferential hd hG hq g (O.operator G.odd) =
      ∑ l ∈ Finset.range M, withParameter (x ^ ((H + T - 1) * l + 1)) (f.loopPart G (loopSign (H + T)) l O) := by
  have hN := P.nil
  generalize P.bound = N at hN
  filter_upwards [f.localOperator_times (G := G) x hd (loopSign (H + T)) N O] with M hM
  rw [localDifferential_operator hd hG hq g (f.times_good h1 hx he) hg.symm hN O, hM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h2 : (H + T - 1) * l < N
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h2) fun n _ hn => by
      rw [f.graphPart_eq_zero G _ hd hn, map_zero]]
    rfl
  · have h3 : x ^ ((H + T - 1) * l + 1) = 0 := by
      have h4 : x ^ N ∈ P.ideal ^ N := Ideal.pow_mem_pow hx N
      rw [hN, Ideal.mem_bot] at h4
      exact pow_eq_zero_of_le (by omega) h4
    rw [h3, withParameter, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, Finset.sum_eq_zero fun n hn => ?_]
    rw [f.graphPart_eq_zero G _ hd (by have := Finset.mem_range.mp hn; omega), map_zero]

variable (odd : ι → Bool) (q H) in
/-- **The sums of single traces** with complex coefficients: the combinations of closed words with the parity `d`. -/
def singleTraces (d : ℕ) : Submodule ℂ (Classes odd H) :=
  Submodule.span ℂ {y | ∃ w : List (Jet ι H), (letterTypes q H).IsClosed w ∧
    (-1 : ℂ) ^ deg (letterOdd odd H) w = (-1) ^ d ∧ y = wordClass odd H (wordProduct _ [w])}

/-- Sums of single traces are sums of families of letters with a permutation which has one cycle. -/
theorem exists_family_single {odd : ι → Bool} {d : ℕ} {y : Classes odd H} (hy : y ∈ singleTraces q H odd d) :
    ∃ f : TraceFamily q H ℂ, (∀ i, (f.word i).words = 1 ∧ (-1 : ℂ) ^ (f.word i).degree odd = (-1) ^ d) ∧
      ∑ i, f.coeff i • (f.word i).class' odd = y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, h1, h2, rfl⟩ := hy
    obtain ⟨X, n, h3, h4, -, h5⟩ := exists_traceWord (odd := odd) [w] (List.cons_ne_nil _ _) (by simpa using h1)
    refine ⟨.single X 0 ((-1 : ℂ) ^ n), fun _ => ⟨h3, (congrArg _ h4).trans (by simpa using h2)⟩, ?_⟩
    change ∑ _i : Unit, (-1 : ℂ) ^ n • X.class' odd = _
    rw [Finset.univ_unique, Finset.sum_singleton, h5]
  | zero => exact ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩, fun i => i.elim, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨f.add g, Sum.forall.mpr ⟨hf, hg⟩, Fintype.sum_sum_type _⟩
  | smul z x _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨f.map (z • ·), hf, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul z _ _

/-- **The differential at a given number of loops.** Let the uniform coupling `g` be a small even parameter `x` times a
sum `y` of single traces. Let `O` be a product of closed words. Then the differential of `O` is the finite sum over the
numbers `l` of loops of `x^((H + T - 1) l + 1) Q_l`. Here `Q_l` does not depend on the parameters, and it is a
combination of products of `b` closed words with coefficients `(ħ²)^k ν_(a_1) ⋯ ν_(a_h)` for which `2 k + b + h` is the
number of the words of `O` plus `l`. -/
theorem localDifferential_traces {y : Classes G.odd H} (hy : y ∈ singleTraces q H G.odd (H + T)) (O : TraceWord q H) :
    ∃ Q : ℕ → Words G.odd H ⊗[ℂ] MvPolynomial (Option A) ℂ, (∀ l, Q l ∈ eulerTerms q H G.odd (O.words + l)) ∧
      ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}, x ∈ P.ideal → P.parity x = x →
        ∀ g : Space q G P (H + T), g.val = withParameter x (y ⊗ₜ[ℂ] 1) →
          ∀ᶠ M in Filter.atTop, localDifferential hd hG hq g (O.operator G.odd) =
            ∑ l ∈ Finset.range M, withParameter (x ^ ((H + T - 1) * l + 1)) (Q l) := by
  obtain ⟨f, hf, rfl⟩ := exists_family_single hy
  refine ⟨fun l => f.loopPart G (loopSign (H + T)) l O, fun l => f.loopPart_mem G _ hd hq (fun i => (hf i).1) l O,
    fun P x hx he g hg => localDifferential_loops f hd hG hq (fun i => (hf i).2) hx he (hg.trans ?_) O⟩
  rw [withParameter_tmul, sum_tmul, TraceFamily.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_tmul, ← tmul_smul]
  rfl

end Differential

/-! ## Neighbouring letters -/

section Neighbours

/-- **A closed index line passes between two neighbouring letters.** Let the words be divided into groups, and let `v`
be one of the groups. Let every set `S ≠ ∅` of other groups contain fewer pairs than groups, and let no letter in a pair
be a word of one letter, except in `v`. If there is a closed index line, then there is a letter `r` in `v` such that `r`
and the next letter of its word are both in pairs. -/
theorem exists_neighbours {l : ℕ} {V K B : Type} (e : Fin l ≃ V ⊕ V ⊕ K) (σ : Perm (Fin l)) (g : Fin l → B)
    (hg : ∀ x, g (σ x) = g x) (v : B) (h1 : ∀ S : Finset B, S.Nonempty → v ∉ S →
      ∃ E : Finset V, (∀ a, g (Surface.start e a) ∈ S → g (Surface.finish e a) ∈ S → a ∈ E) ∧ E.card < S.card)
    (h2 : ∀ x, x ∉ Set.range (Surface.rest e) → g x ≠ v → σ x ≠ x)
    (c : Lines.Closed (Surface.boundary e σ) (Surface.rest_injective e)) :
    ∃ r, g r = v ∧ r ∉ Set.range (Surface.rest e) ∧ σ r ∉ Set.range (Surface.rest e) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨x, rfl⟩ := Quot.exists_rep c
  let φ := Surface.boundary e σ
  have h3 (n : ℕ) : φ^[n + 1] x = σ (Surface.partner e (φ^[n] x)) := Function.iterate_succ_apply' φ n x
  have h4 (n : ℕ) : φ^[n] x ∉ Set.range (Surface.rest e) := fun ⟨k, hk⟩ => (Lines.first_eq_none φ).mp hc n k hk
  have h5 (y) (hy : Surface.partner e y ∉ Set.range (Surface.rest e)) : y ∉ Set.range (Surface.rest e) := by
    rintro ⟨k, rfl⟩
    exact hy ⟨k, (Surface.partner_rest e k).symm⟩
  -- the line is periodic
  have h6 (n : ℕ) : ∃ m, φ^[m + 1] x = φ^[n] x := by
    have h7 : φ^[orderOf φ] x = x := by rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    refine ⟨n + (orderOf φ - 1), ?_⟩
    rw [show n + (orderOf φ - 1) + 1 = n + orderOf φ by have := orderOf_pos φ; omega, Function.iterate_add_apply, h7]
  by_contra! h7
  -- `S` are the groups on the line, and `X` are the letters on the line and their partners
  let S : Finset B := (Finset.univ.filter fun y => ∃ n, φ^[n] x = y).image g
  let X : Finset (Fin l) := Finset.univ.filter fun y => (∃ n, φ^[n] x = y) ∨ ∃ n, φ^[n] x = Surface.partner e y
  have hS (n : ℕ) : g (φ^[n] x) ∈ S := Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, rfl⟩)
  have h8 : v ∉ S := fun h => by
    obtain ⟨y, hy, hv⟩ := Finset.mem_image.mp h
    obtain ⟨n, rfl⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨m, hm⟩ := h6 n
    rw [← hm, h3, hg] at hv
    refine h4 (m + 1) ?_
    rw [h3]
    exact h7 _ hv (h5 _ (by rw [Surface.partner_partner]; exact h4 m))
  have hX (y) (hy : y ∈ X) : y ∉ Set.range (Surface.rest e) ∧ g y ∈ S := by
    rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩ | ⟨n, hn⟩
    · exact ⟨h4 n, hS n⟩
    · refine ⟨h5 y (hn ▸ h4 n), ?_⟩
      have h9 := hS (n + 1)
      rwa [h3, hn, Surface.partner_partner, hg] at h9
  have hX' (y) (hy : y ∈ X) : Surface.partner e y ∈ X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Surface.partner_partner]
    exact (Finset.mem_filter.mp hy).2.symm
  obtain ⟨E, hE, h12⟩ := h1 S ⟨_, hS 0⟩ h8
  have h9 : X ⊆ E.image (Surface.start e) ∪ E.image (Surface.finish e) := fun y hy => by
    refine Surface.letter_cases e (P := fun y => y ∈ X → y ∈ E.image (Surface.start e) ∪ E.image (Surface.finish e))
      (fun a h => ?_) (fun a h => ?_) (fun k h => ((hX _ h).1 ⟨k, rfl⟩).elim) y hy
    · have h10 := hX' _ h
      rw [Surface.partner_start] at h10
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hE a (hX _ h).2 (hX _ h10).2))
    · have h10 := hX' _ h
      rw [Surface.partner_finish] at h10
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hE a (hX _ h10).2 (hX _ h).2))
  have h10 : X.card ≤ E.card + E.card := (Finset.card_le_card h9).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h11 : S.card * 2 ≤ X.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := S) fun y hy => (hX y hy).2]
    refine Finset.card_nsmul_le_sum S _ 2 fun b hb => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨n, rfl⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨m, hm⟩ := h6 n
    rw [← hm]
    have h13 : g (Surface.partner e (φ^[m] x)) = g (φ^[m + 1] x) := by rw [h3, hg]
    refine Finset.one_lt_card.mpr ⟨φ^[m + 1] x, ?_, Surface.partner e (φ^[m] x), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨_, rfl⟩⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨m, by
        rw [Surface.partner_partner]⟩⟩, h13⟩
    · rw [h3]
      refine h2 _ (h5 _ (by rw [Surface.partner_partner]; exact h4 m)) fun h => h8 ?_
      rw [← h, h13]
      exact hS _
  omega

/-- A word of one letter: if a permutation has one cycle and a fixed point, there is only one letter. -/
theorem card_of_fixed {k : ℕ} {π : Perm (Fin k)} (h : cycleCount π = 1) {i : Fin k} (hi : π i = i) (j : Fin k) :
    j = i := by
  rw [cycleCount_card] at h
  have h1 : Subsingleton (Quot fun x y => y = π x) := (Nat.card_eq_one_iff_unique.mp h).1
  let f : Quot (fun x y => y = π x) → Prop := Quot.lift (fun y => y = i) fun x y hxy => by
    obtain rfl : y = π x := hxy
    exact propext ⟨fun h => h ▸ hi, fun h => π.injective (h.trans hi.symm)⟩
  exact (congrArg f (h1.elim (Quot.mk _ j) (Quot.mk _ i))).mpr rfl

/-- In a Laman graph with one loop, a proper subset `S ≠ ∅` of the vertices contains fewer edges than vertices. -/
theorem edgeSet_lt {n m : ℕ} {K : Graph (n + 2) m} (hD : H + T = n + 1) (h : K.Laman H T) {S : Finset (Fin (n + 2))}
    (h0 : S.Nonempty) (h1 : S.card ≤ n + 1) : (K.edgeSet S).card < S.card := by
  by_contra! h2
  rcases Nat.lt_or_ge S.card 2 with h3 | h3
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by have := h0.card_pos; omega : S.card = 1)
    rw [Finset.card_singleton] at h2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h2
    obtain ⟨h4, h5⟩ := (K.mem_edgeSet _ _).mp ha
    exact K.src_ne_tgt a ((Finset.mem_singleton.mp h4).trans (Finset.mem_singleton.mp h5).symm)
  · have h4 := h.2 S h3
    rw [Graph.tau, hD, ← K.edgeSet_card] at h4
    push_cast at h4
    have h5 : (n : ℤ) * S.card ≤ n * (K.edgeSet S).card := by exact_mod_cast Nat.mul_le_mul_left n h2
    have h6 : (S.card : ℤ) ≤ n + 1 := by exact_mod_cast h1
    linarith

/-- **With one loop a word which is alone at its vertex has at least two letters.** Let a matching have a Laman graph
with one loop, that is with as many edges as vertices. Then every vertex has two edges. So if there is a single word at
a vertex, no letter of it is the next one after itself. -/
theorem nextAll_ne {n : ℕ} (hD : H + T = n + 1) (x : Fin (n + 2) → TraceWord q H)
    (p : Matching (owner (lists x))) (hp : (graph p).Laman H T) (h1 : p.val.card = n + 2)
    (r : Fin (JetWord.size (lists x))) (hr : (x (owner (lists x) r)).words = 1) : nextAll x r ≠ r := fun h => by
  -- the word has only the letter `r`, so all edges except one are between the other vertices
  let e := places p
  let g := owner (lists x)
  have h5 (r') (hr' : g r' = g r) : r' = r := by
    obtain ⟨i, hi⟩ := JetWord.place_surj (lists x) (i := g r) (j := r) rfl
    obtain ⟨j, hj⟩ := JetWord.place_surj (lists x) (i := g r) (j := r') hr'
    have h6 : (x (g r)).next i = i := by
      have h7 := nextAll_place x (g r) i
      rw [hi, h] at h7
      have h8 := (JetWord.index (lists x)).symm.injective (hi.trans h7)
      exact (eq_of_heq (Sigma.mk.inj (toLex.injective h8)).2).symm
    rw [← hi, ← hj, card_of_fixed hr h6 j]
  have h6 (a) (ha : a ∉ (graph p).edgeSet (Finset.univ.erase (g r))) :
      Surface.start e a = r ∨ Surface.finish e a = r := by
    rw [mem_edgeSet, not_and_or, Finset.mem_erase, Finset.mem_erase] at ha
    simp only [Finset.mem_univ, and_true, not_not] at ha
    exact ha.imp (fun h => h5 _ h) fun h => h5 _ h
  have h7 : (Finset.univ \ (graph p).edgeSet (Finset.univ.erase (g r))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have h7 (a b) (h : Surface.start e a = Surface.start e b) : a = b := Sum.inl_injective (e.symm.injective h)
    have h8 (a b) (h : Surface.finish e a = Surface.finish e b) : a = b :=
      Sum.inl_injective (Sum.inr_injective (e.symm.injective h))
    have h9 (a b) (h : Surface.start e a = Surface.finish e b) : False := Sum.inl_ne_inr (e.symm.injective h)
    rcases h6 a (Finset.mem_sdiff.mp ha).2 with h | h <;> rcases h6 b (Finset.mem_sdiff.mp hb).2 with h' | h'
    · exact h7 a b (h.trans h'.symm)
    · exact (h9 a b (h.trans h'.symm)).elim
    · exact (h9 b a (h'.trans h.symm)).elim
    · exact h8 a b (h.trans h'.symm)
  have h8 : (Finset.univ.erase (g r)).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  have h9 := edgeSet_lt hD hp (Finset.card_pos.mp (h8 ▸ Nat.succ_pos n)) h8.le
  have h10 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((graph p).edgeSet (Finset.univ.erase (g r))))
  rw [Finset.card_univ, Fintype.card_fin] at h10
  omega

/-- **One loop: a factor `ν_a` needs neighbouring letters.** Let there be single words of the coupling and the local
operator `O` at the last vertex, and let the matching have a Laman graph with one loop, that is with as many edges as
vertices. If there is a closed index line, then there is a letter of `O` such that this letter and the next letter of
its word are both in pairs. In a word of one letter the two are the same, but if `O` is a single word, they are two
different letters. -/
theorem neighbours_of_closedLine (hd : 0 < H + T) {n : ℕ} (x : Fin (n + 2) → TraceWord q H)
    (hx : ∀ v, v ≠ Fin.last (n + 1) → (x v).words = 1) (p : Matching (owner (lists x))) (hp : (graph p).Laman H T)
    (h1 : p.val.card = n + 2) (c : ClosedLine p (nextAll x)) : ∃ r : Fin (JetWord.size (lists x)),
      owner (lists x) r = Fin.last (n + 1) ∧ r ∉ unused p ∧ nextAll x r ∉ unused p ∧
        ((x (Fin.last (n + 1))).words = 1 → nextAll x r ≠ r) := by
  have hD : H + T = n + 1 := by
    obtain ⟨l, h2, h3⟩ := laman_loops hd hp (by omega)
    obtain rfl : l = 1 := by omega
    omega
  let e := places p
  let g := owner (lists x)
  have hs (a) : g (Surface.start e a) = (graph p).src a := rfl
  have ht (a) : g (Surface.finish e a) = (graph p).tgt a := rfl
  have h0 (r) (hr : r ∈ unused p) : r ∈ Set.range (Surface.rest e) := by
    by_contra h
    refine absurd ((partner_ne_iff (p := p) r).mp ?_) fun ⟨f, hf, hf'⟩ => (Finset.mem_filter.mp hr).2 f hf hf'
    refine Surface.letter_cases e (P := fun r => r ∉ Set.range (Surface.rest e) → Surface.partner e r ≠ r)
      (fun a _ h => ?_) (fun a _ h => ?_) (fun k h => (h ⟨k, rfl⟩).elim) r h
    · rw [Surface.partner_start] at h
      exact (graph p).src_ne_tgt a (by rw [← hs, ← ht, h])
    · rw [Surface.partner_finish] at h
      exact (graph p).src_ne_tgt a (by rw [← hs, ← ht, h])
  obtain ⟨r, h4, h5, h6⟩ := exists_neighbours e (nextAll x) g (owner_nextAll x) (Fin.last (n + 1)) (fun S hS hv => by
    have h2 := Finset.card_lt_univ_of_notMem hv
    rw [Fintype.card_fin] at h2
    exact ⟨(graph p).edgeSet S, fun a h3 h4 => (mem_edgeSet _ _ _).mpr ⟨h3, h4⟩,
      edgeSet_lt hD hp hS (Nat.le_of_lt_succ h2)⟩) (fun r _ h3 => nextAll_ne hD x p hp h1 r (hx _ h3)) c
  exact ⟨r, h4, fun h => h5 (h0 r h), fun h => h6 (h0 _ h), fun h =>
    nextAll_ne hD x p hp h1 r ((congrArg (fun v => (x v).words) h4).trans h)⟩

end Neighbours

end HTProof.Uniform
end
