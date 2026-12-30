module

public import HTProof.Uniform.LocalOperators
public import HTProof.Uniform.WordMaps

/-!
# The operator on the local operators depends only on the coupling

Layer F, statement M4 (c) of `SPEC.md`, section 8. In `LocalOperators.lean` the operator `Q` is defined for a family of
products of closed words and a product `O` of closed words. Here it is shown that `Q` depends only on the uniform
coupling which the family presents, and on the element `O` of the algebra of cyclic words. This holds for all powers of
`ħ²`.

* `TraceFamily.Good.localOperator_congr`: two families with the same sum give the same operator. The sum over the
  matchings is a linear function of the interaction at each vertex but the last one, because total derivatives at such
  a vertex give zero (`exists_vertexMap`). The interaction with its coefficient is an element of `Classes ⊗ Coeff`, and
  the sum is a linear function of this element (`exists_wordMap`).
* `TraceFamily.Good.localOperator_bound`: the sum over the number of vertices is finite.
* `TraceFamily.exists_localOperator`: the operator is a linear map on the combinations of products of closed words.

Together these statements and `TraceFamily.Good.localOperator_derivation` give M4 (c) for a uniform coupling
(`Space.exists_operator`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Function (update)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open scoped Classical

/-! ## One of the coefficients -/

section Collect

variable {S : Type} [Ring S] [Algebra ℂ S] {θ : S →ₐ[ℂ] S}

/-- The powers of the parity for an element with a parity. -/
theorem parity_pow {b : S} {s : ℕ} (hb : θ b = (-1 : ℂ) ^ s • b) (k : ℕ) :
    (θ.toLinearMap ^ k) b = (-1 : ℂ) ^ (s * k) • b := by
  induction k with
  | zero => rw [pow_zero, mul_zero, pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, AlgHom.toLinearMap_apply, hb, map_smul, ih, smul_smul, ← pow_add, Nat.mul_succ,
      add_comm s]

theorem finalWord_update {M : Type} {n : ℕ} (x : Fin n → M) (p : M) (v : Fin n) (y : M) :
    finalWord (update x v y) p = update (finalWord x p) v.castSucc y := Fin.snoc_update (α := fun _ => M) p x v y

/-- **The product of the coefficients is linear in each of them**, if the parity of the coefficient and that of the word
add up to a fixed number. -/
theorem exists_collect (d : ℕ) {n : ℕ} (f t : Fin n → ℕ) (c : Fin n → S) (v : Fin n) :
    ∃ K : S →ₗ[ℂ] S, ∀ (k s : ℕ) (b : S), (-1 : ℂ) ^ (k + s) = (-1) ^ d → θ b = (-1 : ℂ) ^ s • b →
      collect (update f v k) (update t v s) (update c v b) Finset.univ = K b := by
  induction n with
  | zero => exact v.elim0
  | succ n ih =>
    obtain ⟨f, p, rfl⟩ : ∃ f' p, f = finalWord f' p := ⟨Fin.init f, f (Fin.last n), (Fin.snoc_init_self f).symm⟩
    obtain ⟨t, r, rfl⟩ : ∃ t' r, t = finalWord t' r := ⟨Fin.init t, t (Fin.last n), (Fin.snoc_init_self t).symm⟩
    obtain ⟨c, y, rfl⟩ : ∃ c' y, c = finalWord c' y := ⟨Fin.init c, c (Fin.last n), (Fin.snoc_init_self c).symm⟩
    induction v using Fin.lastCases with
    | last =>
      let C := collect f t c Finset.univ
      refine ⟨(-1 : ℂ) ^ ((∑ i, t i) * d) • LinearMap.mulLeft ℂ C ∘ₗ θ.toLinearMap ^ ∑ i, t i, fun k s b h hb => ?_⟩
      have h1 : (-1 : ℂ) ^ ((∑ i, t i) * (k + s)) = (-1) ^ ((∑ i, t i) * d) := by
        rw [mul_comm, pow_mul, h, ← pow_mul, mul_comm]
      have h2 {M : Type} (x : Fin n → M) (p y : M) : update (finalWord x p) (Fin.last n) y = finalWord x y :=
        Fin.update_snoc_last (α := fun _ => M) p x y
      rw [h2, h2, h2, collect_final_any, LinearMap.smul_apply, LinearMap.comp_apply, parity_pow hb, map_smul,
        LinearMap.mulLeft_apply, smul_smul, ← h1, ← pow_add, interchange]
      exact congrArg (· • _) (Strings.sign_congr ⟨(∑ i, t i) * k + s * ∑ i, t i, by ring⟩)
    | cast v =>
      obtain ⟨K, hK⟩ := ih f t c v
      let m := ∑ i ∈ Finset.univ \ {v}, t i
      refine ⟨(-1 : ℂ) ^ (m * p) • LinearMap.mulRight ℂ y ∘ₗ K ∘ₗ θ.toLinearMap ^ p, fun k s b h hb => ?_⟩
      rw [← finalWord_update, ← finalWord_update, ← finalWord_update, collect_final_any,
        Finset.sum_update_of_mem (Finset.mem_univ v), hK k s b h hb, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, parity_pow hb, map_smul, map_smul, LinearMap.mulRight_apply, smul_smul, ← pow_add,
        interchange, add_mul, add_comm]

end Collect

/-! ## One of the words -/

variable {ι A : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T}
  {P : Parameters R} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

include hd hG hq in
/-- **The sum over the matchings depends only on the interaction** at a vertex which is not the last one. -/
theorem exists_vertexMap {n : ℕ} (x : Fin (n + 1) → TraceWord q H) {v : Fin (n + 1)} (hv : v ≠ Fin.last n) :
    ∃ L : Classes G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R, ∀ X : TraceWord q H,
      gluedSum q R G ε (owner (lists (update x v X))) (labels (lists (update x v X))) (nextAll (update x v X))
        (tensorJets (jets (lists (update x v X)))) = L (X.class' G.odd) := by
  let y := otherWords x v
  obtain ⟨L, hL⟩ := exists_classMap (odd := G.odd) (q := q) (H := H) (M := Words G.odd H ⊗[ℂ] Coeff A R)
    (fun k i π => slotSum q R G ε v (v.succAbove ∘ owner (lists y)) (labels (lists y)) (nextAll y)
      (tensorJets (jets (lists y))) i π)
    (fun {k k'} i π ρ Q h => slotSum_renumber ε _ hd hG hq (closed_nextAll y) h ρ Q)
    (fun {k} i π b Q _ => slotSum_total ε _ (fun s => Fin.succAbove_ne v _) hv i π b Q)
  refine ⟨L, fun X => ?_⟩
  have h1 : otherWords (update x v X) v = y := funext fun u => Function.update_of_ne (Fin.succAbove_ne v u) _ _
  have h2 : update x v X v = X := Function.update_self _ _ _
  let Ψ (y : Fin n → TraceWord q H) (O : TraceWord q H) : Words G.odd H ⊗[ℂ] Coeff A R :=
    slotSum q R G ε v (v.succAbove ∘ owner (lists y)) (labels (lists y)) (nextAll y) (tensorJets (jets (lists y)))
      O.label O.next (tensorJets O.jet)
  refine (gluedSum_tuple (update x v X) v ε hd hG hq).trans ?_
  change Ψ (otherWords (update x v X) v) (update x v X v) = _
  rw [h1, h2]
  exact (hL X).symm

variable (q G P) in
/-- The products of closed words with a coefficient and its parity, such that the parities of the two add up to
`H + T`. -/
def GoodWord : Type :=
  {y : TraceWord q H × ℕ × Coeff A R // (-1 : ℂ) ^ (y.1.degree G.odd + y.2.1) = (-1) ^ (H + T) ∧
    Coeff.parity A P y.2.2 = (-1 : ℂ) ^ y.2.1 • y.2.2}

/-- The sum over the matchings for the words `e v` and a local operator `O` at the last vertex. -/
def wordsOperator {n : ℕ} (O : TraceWord q H) (e : Fin n → GoodWord q G P) : Words G.odd H ⊗[ℂ] Coeff A R :=
  ∑ p, operatorTerm G ε (finalWord (fun v => (e v).1.1) O) (finalWord (fun v => (e v).1.2.1) 0)
    (finalWord (fun v => (e v).1.2.2) 1) p

/-- The product of the coefficient of an element with another coefficient. -/
theorem mul_coefficient {V : Type} [AddCommGroup V] [Module ℂ V] (m : V ⊗[ℂ] Coeff A R) (b : Coeff A R) :
    (LinearMap.mul' ℂ (Coeff A R)).lTensor V (TensorProduct.assoc ℂ V (Coeff A R) (Coeff A R) (m ⊗ₜ[ℂ] b)) =
      (LinearMap.mulRight ℂ b).lTensor V m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [add_tmul, map_add, map_add, h, h', map_add]
  | tmul v c => rfl

include hd hG hq in
/-- **It is a linear function of the interaction with its coefficient** at each of the other vertices. -/
theorem exists_wordMap {n : ℕ} (O : TraceWord q H) (e : Fin n → GoodWord q G P) (v : Fin n) :
    ∃ L : Classes G.odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R, ∀ y : GoodWord q G P,
      wordsOperator ε O (update e v y) = L (y.1.1.class' G.odd ⊗ₜ[ℂ] y.1.2.2) := by
  let x := finalWord (fun v => (e v).1.1) O
  let t := finalWord (fun v => (e v).1.2.1) 0
  let c := finalWord (fun v => (e v).1.2.2) 1
  obtain ⟨L, hL⟩ := exists_vertexMap (R := R) ε hd hG hq x (Fin.castSucc_lt_last v).ne
  obtain ⟨K, hK⟩ := exists_collect (θ := Coeff.parity A P) (H + T) (degree G.odd ∘ lists x) t c v.castSucc
  refine ⟨(LinearMap.mul' ℂ (Coeff A R)).lTensor _ ∘ₗ (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
    TensorProduct.map L K, fun y => ?_⟩
  have h1 {M : Type} (φ : TraceWord q H × ℕ × Coeff A R → M) (p : M) :
      finalWord (fun u => φ (update e v y u).1) p = update (finalWord (fun u => φ (e u).1) p) v.castSucc (φ y.1) :=
    (congrArg (finalWord · p) (Function.comp_update (fun y : GoodWord q G P => φ y.1) e v y)).trans
      (finalWord_update _ _ _ _)
  have h2 : degree G.odd ∘ lists (update x v.castSucc y.1.1) =
      update (degree G.odd ∘ lists x) v.castSucc (y.1.1.degree G.odd) :=
    Function.comp_update (fun X : TraceWord q H => X.degree G.odd) x v.castSucc y.1.1
  rw [wordsOperator, h1 (fun y => y.1), h1 (fun y => y.2.1), h1 (fun y => y.2.2)]
  change ∑ p, operatorTerm G ε (update x _ _) (update t _ _) (update c _ _) p = _
  rw [sum_operatorTerm, hL, h2, hK _ _ _ y.2.1 y.2.2]
  exact (mul_coefficient _ _).symm

/-! ## The operator of a coupling -/

variable {f f' : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))

include hd hG hq hf in
/-- **The operator `Q` depends only on the coupling** and not on the family of products of words which presents it. -/
theorem TraceFamily.Good.localOperator_congr (hf' : f'.Good G.odd P (fun _ => False) (H + T))
    (h : f.sum G.odd = f'.sum G.odd) (N : ℕ) (O : TraceWord q H) :
    f.localOperator G ε N O = f'.localOperator G ε N O := by
  let g (i : f.Index) : GoodWord q G P := ⟨(f.word i, f.parity i, f.coeff i), (hf i).1, (hf i).2.1⟩
  let g' (i : f'.Index) : GoodWord q G P := ⟨(f'.word i, f'.parity i, f'.coeff i), (hf' i).1, (hf' i).2.1⟩
  refine Finset.sum_congr rfl fun n _ => congrArg (_ • ·) ?_
  exact sum_tuples_eq (fun y : GoodWord q G P => y.1.1.class' G.odd ⊗ₜ[ℂ] y.1.2.2) g g' h (wordsOperator ε O)
    fun e v => exists_wordMap ε hd hG hq O e v

/-- A product of coefficients in the ideal of the parameters is in a power of this ideal. -/
theorem Coeff.prod_mem (l : List (Coeff A R)) (h : ∀ c ∈ l, c ∈ Coeff.ideal A P) :
    l.prod ∈ LinearMap.range
      (((P.ideal ^ l.length).restrictScalars ℂ).subtype.lTensor (MvPolynomial (Option A) ℂ)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨1 ⊗ₜ ⟨1, ?_⟩, LinearMap.lTensor_tmul _ _ _ _⟩
    rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | append_singleton l c ih =>
    obtain ⟨x, hx⟩ := h c (by simp)
    obtain ⟨y, hy⟩ := ih fun c hc => h c (List.mem_append_left _ hc)
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton, Submodule.pow_succ, ← hx,
      ← hy]
    clear hx hy ih h
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [map_add, mul_add]; exact add_mem hx hx'
    | tmul f r =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [map_add, add_mul]; exact add_mem hy hy'
      | tmul g s =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        exact ⟨(g * f) ⊗ₜ ⟨s.1 * r.1, Ideal.mul_mem_mul s.2 r.2⟩, LinearMap.lTensor_tmul _ _ _ _⟩

/-- The product of `n ≥ N` coefficients in the ideal of the parameters is zero, if the power `N` of the ideal is
zero. -/
theorem Coeff.collect_eq_zero {N n : ℕ} (hN : P.ideal ^ N = ⊥) (hn : N ≤ n) (s t : Fin n → ℕ)
    (c : Fin n → Coeff A R) (h : ∀ v, c v ∈ Coeff.ideal A P) : collect s t c Finset.univ = 0 := by
  have h1 := Coeff.prod_mem ((indices Finset.univ).map c) fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact h v
  have h2 : P.ideal ^ ((indices (Finset.univ : Finset (Fin n))).map c).length = ⊥ := by
    rw [List.length_map, indices_univ, List.length_ofFn]
    exact le_bot_iff.mp ((Ideal.pow_le_pow_right hn).trans hN.le)
  obtain ⟨x, hx⟩ := h1
  have h3 : ((P.ideal ^ ((indices (Finset.univ : Finset (Fin n))).map c).length).restrictScalars ℂ).subtype = 0 :=
    LinearMap.ext fun r => Ideal.mem_bot.mp (h2.le r.2)
  rw [collect, ← hx, h3, LinearMap.lTensor_zero, LinearMap.zero_apply, smul_zero]

include hf in
/-- **The operator is a finite sum.** The terms with `N` or more copies of the coupling are zero, if the power `N` of
the ideal of the parameters is zero. -/
theorem TraceFamily.Good.localOperator_bound {N N' : ℕ} (hN : P.ideal ^ N = ⊥) (h : N ≤ N') (O : TraceWord q H) :
    f.localOperator G ε N' O = f.localOperator G ε N O := by
  refine (Finset.sum_subset (Finset.range_mono h) fun n _ hn => ?_).symm
  refine (congrArg (_ • ·) (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => ?_)).trans (smul_zero _)
  have h1 : collect (degree G.odd ∘ lists (f.word ∘ u)) (f.parity ∘ u) (f.coeff ∘ u) Finset.univ = 0 :=
    Coeff.collect_eq_zero hN ((not_lt.mp fun h => hn (Finset.mem_range.mpr h)).trans (Nat.le_succ n)) _ _ _
      fun v => hf.coeff_mem (u v)
  rw [operatorTerm, degree_finalWord, collect_final, h1, zero_mul, smul_zero, mul_zero, tmul_zero]

/-! ## All local operators -/

variable (q H) in
/-- **The local operators**: the combinations of products of closed words, as elements of the algebra of cyclic words.
The product of zero words is `1`. -/
def localOperators (odd : ι → Bool) : Submodule ℂ (Words odd H) :=
  Submodule.span ℂ (insert 1 (Set.range fun O : TraceWord q H => O.operator odd))

/-- **A linear map on the local operators** from its values on letters with a permutation. Let `F i π` be a linear
function of the polynomial in the derivatives of the letters, which changes by the sign of Koszul if the letters are
written in another order. Then the value of `F` for a product of closed words depends linearly on this product as an
element of the algebra of cyclic words. Total derivatives play no role here. -/
theorem exists_operatorMap {odd : ι → Bool} {M : Type} [AddCommGroup M] [Module ℂ M]
    (F : ∀ k : ℕ, (Fin k → ι) → Perm (Fin k) → Jets (Fin k) H →ₗ[ℂ] M)
    (h1 : ∀ {k k' : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) (ρ : Fin k ≃ Fin k') (Q : Jets (Fin k) H), q.Closed i π →
      F k' (i ∘ ρ.symm) (ρ.permCongr π) (MvPolynomial.rename (Prod.map ρ id) Q) =
        letterSign (oddPlaces odd i) ρ • F k i π Q) :
    ∃ L : Words odd H →ₗ[ℂ] M, ∀ O : TraceWord q H, L (O.operator odd) = F O.len O.label O.next (tensorJets O.jet) := by
  -- every letter with its derivatives is regarded as a field without derivatives
  let F' (k : ℕ) (j : Fin k → Jet ι H) (π : Perm (Fin k)) : Jets (Fin k) 0 →ₗ[ℂ] M :=
    (LinearMap.toSpanSingleton ℂ M (F k (fun s => (j s).1) π (letterMonomial j))) ∘ₗ
      (MvPolynomial.aeval (fun _ => (0 : ℂ))).toLinearMap
  obtain ⟨L, hL⟩ := exists_classMap (odd := letterOdd odd H) (q := letterTypes q H) (H := 0) F'
    (fun {k k'} j π ρ Q h => by
      have h3 := h1 (fun s => (j s).1) π ρ (letterMonomial j) h
      rw [← letterMonomial_renumber] at h3
      let z : ℂ := MvPolynomial.aeval (fun _ => (0 : ℂ)) Q
      have h4 : MvPolynomial.aeval (fun _ => (0 : ℂ)) (MvPolynomial.rename (Prod.map ρ id) Q) = z :=
        MvPolynomial.aeval_rename _ _ _
      refine (congrArg (· • F k' _ _ _) h4).trans ((congrArg (z • ·) h3).trans (smul_comm _ _ _)))
    (fun _ _ a => a.elim0)
  let u (j : Jet ι H) : Jet (Jet ι H) 0 := (j, Fin.elim0)
  let φ : Words odd H →ₐ[ℂ] Words (letterOdd odd H) 0 := mapWords u fun _ => rfl
  refine ⟨L ∘ₗ wordClass (letterOdd odd H) 0 ∘ₗ φ.toLinearMap, fun O => ?_⟩
  rw [TraceWord.operator]
  induction tensorJets O.jet using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, map_add, hQ, hQ']
  | monomial p c =>
    let j (s : Fin O.len) : Jet ι H := (O.label s, fun a => p (s, a))
    have h3 : MvPolynomial.monomial p c = c • letterMonomial j := by
      rw [letterMonomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      exact congrArg (fun p => MvPolynomial.monomial p c) (Finsupp.ext fun x => rfl)
    rw [h3, map_smul, map_smul, map_smul]
    refine congrArg (c • ·) ?_
    let X : TraceWord (letterTypes q H) 0 := ⟨⟨O.len, O.pos, j, fun _ => 1⟩, O.next, O.closed⟩
    have h4 : tensorJets X.jet = 1 := Finset.prod_eq_one fun s _ => map_one _
    have h4' : letterMonomial (u ∘ j) = 1 := by
      rw [letterMonomial, show (Finsupp.equivFunOnFinite.symm _ : Fin O.len × Fin 0 →₀ ℕ) = 0 from
        Finsupp.ext fun x => x.2.elim0]
      rfl
    have h5 : φ (traces odd H O.label O.next (letterMonomial j)) = X.operator (letterOdd odd H) := by
      rw [TraceWord.operator, h4, ← h4', show traces odd H O.label O.next (letterMonomial j) = _ from
        traces_letterMonomial j O.next, mapWords_cycleProduct]
      exact (traces_letterMonomial (u ∘ j) O.next).symm
    have h6 : F' O.len j O.next 1 = F O.len O.label O.next (letterMonomial j) := by
      change (MvPolynomial.aeval (fun _ => (0 : ℂ)) (1 : Jets (Fin O.len) 0) : ℂ) • F O.len O.label O.next _ = _
      rw [map_one, one_smul]
    change L (wordClass _ 0 (φ _)) = _
    rw [h5, TraceWord.wordClass_operator, hL, h4]
    exact h6

include hd hG hq in
/-- **The operator `Q` is a linear map on the local operators.** Its value at the product of zero words is zero, because
a vertex without letters is not connected to the others. -/
theorem TraceFamily.exists_localOperator (f : TraceFamily q H (Coeff A R)) (N : ℕ) :
    ∃ Q : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R, Q 1 = 0 ∧
      ∀ O : TraceWord q H, f.localOperator G ε N O = Q (O.operator G.odd) := by
  have h (n : ℕ) (u : Fin (n + 1) → f.Index) : ∃ Q : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R,
      ∀ O : TraceWord q H, ∑ p, operatorTerm G ε (finalWord (f.word ∘ u) O) (finalWord (f.parity ∘ u) 0)
        (finalWord (f.coeff ∘ u) 1) p = Q (O.operator G.odd) := by
    let y := f.word ∘ u
    let C := collect (degree G.odd ∘ lists y) (f.parity ∘ u) (f.coeff ∘ u) Finset.univ
    obtain ⟨Q, hQ⟩ := exists_operatorMap (odd := G.odd) (q := q) (H := H) (M := Words G.odd H ⊗[ℂ] Coeff A R)
      (fun k i π => (-1 : ℂ) ^ ((∑ v, f.parity (u v)) * (oddPlaces G.odd i).card) •
        (LinearMap.mulRight ℂ C).lTensor _ ∘ₗ lastSum q R G ε (owner (lists y)) (labels (lists y)) (nextAll y)
          (tensorJets (jets (lists y))) i π) (fun {k k'} i π ρ Q h => by
        have h1 : (oddPlaces G.odd (i ∘ ρ.symm)).card = (oddPlaces G.odd i).card := by
          rw [card_oddPlaces, card_oddPlaces]
          exact ρ.symm.sum_comp fun s => (G.odd (i s)).toNat
        simp only [LinearMap.smul_apply, LinearMap.comp_apply]
        rw [lastSum_renumber ε _ _ hd hG hq (closed_nextAll y) h, h1, map_smul, smul_comm])
    exact ⟨Q, fun O => (sum_operatorTerm_final y _ _ O ε hd hG hq).trans (hQ O).symm⟩
  choose Q hQ using h
  let Q' := ∑ n ∈ Finset.range N, (Nat.factorial (n + 1) : ℂ)⁻¹ • ∑ u, Q n u
  refine ⟨Q' ∘ₗ withoutConstant H G.odd, by rw [LinearMap.comp_apply, withoutConstant_one, map_zero], fun O => ?_⟩
  rw [LinearMap.comp_apply, TraceWord.operator, withoutConstant_traces O.pos]
  change _ = Q' (O.operator G.odd)
  simp only [Q', TraceFamily.localOperator, hQ, LinearMap.sum_apply, LinearMap.smul_apply]

include hd hG hq in
/-- **M4 (c)** for a uniform coupling `g`. There is a linear map `Q` with the following properties. For a product `O` of
closed words `Q(O)` is the sum over the graphs with `O` at the last vertex, for every presentation of `g` as a sum of
products of closed words, and for every bound `N` on the nilpotence of the parameters. For the product of zero words
there is no such graph, and `Q(1) = 0`. For every local operator `x` the coefficient of `ħ^0` in `Q(x)` is `Q₀(x)`,
where `Q₀` is an odd derivation of the algebra of cyclic words. The coefficients of `Q(x)` and of `Q₀(x)` are
polynomials over the ideal of the parameters. -/
theorem Space.exists_operator (g : Space q G P (H + T)) :
    ∃ (Q : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R)
      (Q₀ : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Boundary A R),
      (∀ f : TraceFamily q H (Coeff A R), f.Good G.odd P (fun _ => False) (H + T) → f.sum G.odd = g.val →
        ∀ N, P.ideal ^ N = ⊥ → ∀ O : TraceWord q H, f.localOperator G ε N O = Q (O.operator G.odd)) ∧ Q 1 = 0 ∧
      (∀ x ∈ localOperators q H G.odd, Q x ∈ (Coeff.ideal A P).baseChange (Words G.odd H) ∧
        genusExpansion (Q x) 0 = Q₀ x) ∧
      IsDerivation (coeffSign P) 1 Q₀ ∧ ∀ x, Q₀ x ∈ (Boundary.ideal A P).baseChange (Words G.odd H) := by
  obtain ⟨f₀, h₀, hg₀⟩ := g.exists_family
  obtain ⟨Q, hQ1, hQ⟩ := f₀.exists_localOperator ε hd hG hq P.bound
  obtain ⟨Q₀, h1, h2, h3⟩ := h₀.localOperator_derivation ε hd hG hq P.bound
  refine ⟨Q, Q₀, fun f hf hg N hN O => ?_, hQ1, fun x hx => ?_, h1, h2⟩
  · rw [← hQ, hf.localOperator_congr ε hd hG hq h₀ (hg.trans hg₀.symm),
      ← h₀.localOperator_bound ε hN (le_max_left N P.bound), h₀.localOperator_bound ε P.nil (le_max_right N P.bound)]
  · induction hx using Submodule.span_induction with
    | mem x h =>
      rcases h with rfl | ⟨O, rfl⟩
      · rw [hQ1, h1.map_one]
        exact ⟨zero_mem _, by simp only [map_zero, Finsupp.zero_apply]⟩
      · exact ⟨hQ O ▸ h₀.localOperator_mem ε _ O, by rw [← hQ, h3]⟩
    | zero => simp only [map_zero, Finsupp.zero_apply, zero_mem, and_self]
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add]; exact add_mem hx.1 hy.1, by simp only [map_add, Finsupp.add_apply, hx.2, hy.2]⟩
    | smul z x _ hx =>
      exact ⟨by rw [map_smul]; exact Submodule.smul_of_tower_mem _ z hx.1, by
        simp only [map_smul, Finsupp.smul_apply, hx.2]⟩

end HTProof.Uniform
end
