module

public import HTProof.Fields.TransportEdges
public import HTProof.Fields.TestSigns
public import HTProof.Fields.IntrinsicReversal
public import HTProof.Fields.IntrinsicPermutationWick
public import HTProof.Fields.Wall.MatchingSums

/-!
# The value of a graph and the order of its edges, of the free letters and of the vertices

Layer F, for statement D13 of `SPEC.md`. In a sum over matchings a graph is given by pairs of
letters, the edges, and by the free letters, which are evaluated on a test field. Its value
`pairsTerm` changes by a sign

* if the free letters are listed in another order (`pairsTerm_free`),
* if the edges are renumbered and some of them are reversed (`pairsTerm_edges`),
* if the vertices are permuted (`pairsTerm_vertices`),

where the last two are true if the function of the graphs has the same property (`EdgeRule`,
`VertexRule`). At the second letter of an edge a derivative has a minus sign. So the reversal of an
edge gives a sign for every derivative on it, and these signs cancel.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open Defect.Intrinsic.Momentum (suspendedOrder reversal)
open scoped Classical

variable {ν J σ : Type} [LinearOrder σ] {odd : ν → Bool} {H T h t r s k k' l m m' n : ℕ}

/-! ### The polynomial on the edges -/

/-- **The edges are renumbered by `e`, after the reversal of the edges in `S`.** A derivative on a
reversed edge gets a minus sign. -/
theorem onMonomials_edges {M : Type} [AddCommGroup M] [Module ℂ M] (e : Fin m ≃ Fin m')
    (S : Finset (Fin m)) {A B : Fin m → MvPolynomial (Fin H) ℂ}
    {A' B' : Fin m' → MvPolynomial (Fin H) ℂ} (hA : ∀ i, A' (e i) = if i ∈ S then B i else A i)
    (hB : ∀ i, B' (e i) = if i ∈ S then A i else B i) (F : (Fin m' × Fin H →₀ ℕ) → M) :
    onMonomials F (edgeJets A' B') = onMonomials (fun q => reflectWord S (monomialWord q).get •
      F (q.mapDomain (Prod.map e id))) (edgeJets A B) := by
  have h1 : edgeJets A' B' = aeval (fun p : Fin m × Fin H =>
      C (reflect S p.1) * (X (e p.1, p.2) : Jets (Fin m') H)) (edgeJets A B) := by
    rw [edgeJets, edgeJets, map_prod, ← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 (P : MvPolynomial (Fin H) ℂ) : rename (Prod.mk (e i)) P =
        aeval (fun b => (X (e i, b) : Jets (Fin m') H)) P :=
      DFunLike.congr_fun (algHom_ext (f := rename (Prod.mk (e i))) fun b => by
        rw [rename_X, aeval_X]) P
    rw [hA, hB, map_mul, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi, reflect, map_neg, aeval_X, Function.comp_def, C_1, neg_mul,
        one_mul, neg_neg, h2]
      exact mul_comm _ _
    · simp only [ite_eq_right hi, reflect, map_neg, aeval_X, Function.comp_def, C_1, one_mul, h2]
  have h2 (P : Jets (Fin m) H) : onMonomials F (aeval (fun p : Fin m × Fin H =>
      C (reflect S p.1) * (X (e p.1, p.2) : Jets (Fin m') H)) P) = onMonomials (fun q =>
        reflectWord S (monomialWord q).get • F (q.mapDomain (Prod.map e id))) P := by
    induction P using MvPolynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | monomial q c =>
      have h3 : reflectWord S (monomialWord q).get = q.prod fun p k => reflect S p.1 ^ k := by
        rw [← monomialWord_prod, reflectWord, ← List.prod_ofFn, ← Function.comp_def (fun p :
          Fin m × Fin H => reflect S p.1), ← List.map_ofFn, List.ofFn_get]
      have h4 : aeval (fun p : Fin m × Fin H => C (reflect S p.1) * (X (e p.1, p.2) :
          Jets (Fin m') H)) (monomial q c) = monomial (q.mapDomain (Prod.map e id))
            (c * q.prod fun p k => reflect S p.1 ^ k) := by
        rw [aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
          fun _ _ _ => pow_add _ _ _, map_mul, map_finsuppProd, mul_assoc, ← Finsupp.prod_mul]
        simp only [mul_pow, map_pow]
        rfl
      rw [h4, onMonomials_monomial, onMonomials_monomial, h3, smul_smul]
  rw [h1, h2]

/-! ### The value of a graph -/

section Value

variable {V : GraphFunction n H T}

/-- The test form of the letters in another order. -/
theorem TestField.lettersForm_move (φ : TestField odd H T σ J) (y : Fin k → Placed n ν H)
    (j : Fin k → J) (τ : Equiv.Perm (Fin k)) : φ.lettersForm (y ∘ τ.symm) (j ∘ τ.symm) =
      letterSign (φ.oddForms (fun i => (y i).label) j) τ • φ.lettersForm y j := by
  funext z
  have h1 (ω : Grassmann (PosDir k H T)) : partialPull (fun i => ((y ∘ τ.symm) i).vertex)
      (Grassmann.relabel (permPosDir τ) ω) = partialPull (fun i => (y i).vertex) ω := by
    have h2 := congrFun (permForm_eq_partialJet τ fun _ : Fin k → Space H T => ω) 0
    rw [partialJet_nil] at h2
    refine (congrArg _ h2).trans ((partialPull_comp _ _ _).trans ?_)
    exact congrArg (partialPull · ω) (funext fun i => congrArg (fun i => (y i).vertex)
      (τ.symm_apply_apply i))
  have h2 := φ.differentials_move (fun i => (y i).label) j τ
  refine (congrArg₂ (· • ·) (τ.symm.prod_comp fun i => applyJet (y i).jet (φ.fn (y i).label (j i))
    (z (y i).vertex)) ((congrArg _ h2).trans ((map_smul _ _ _).trans (congrArg _ (h1 _))))).trans
      (smul_comm _ _ _)

variable [Fintype σ] [Fintype J] (φ : TestField odd H T σ J) (C : Contraction n ν)

/-- **The free letters in another order.** -/
theorem pairsTerm_free (hV : V.Linear) (A B : Fin m → Placed n ν H) {y : Fin k → Placed n ν H}
    {y' : Fin k' → Placed n ν H} (hk : 0 < k) (τ : Fin k ≃ Fin k') (hy : ∀ i, y' (τ i) = y i) :
    pairsTerm φ C V A B y' = letterSign (oddPlaces odd fun i => (y i).label) τ •
      pairsTerm φ C V A B y := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr τ
  obtain rfl : y' = y ∘ τ.symm := funext fun i => by simpa using hy (τ.symm i)
  let a (i : Fin k) := (y i).label
  rw [pairsTerm, pairsTerm, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_).symm
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl, φ.lettersForm_move]
  have hj := φ.lettersForm_test y hk j
  simp only [hV.smul hj]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [onMonomials_mul_left, smul_smul, show φ.coefficient (fun i => ((y ∘ τ.symm) i).label)
      (j ∘ τ.symm) = _ from φ.coefficient_move a j τ hn, smul_smul]
    refine congrArg (· • _) ?_
    linear_combination -(letterSign (oddPlaces odd a) τ * onMonomials _ _) *
      letterSign_sq (φ.oddForms a j) τ
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    have h2 := φ.lettersForm_zero y (i := i) hi
    simp only [hV.zero hj h2, onMonomials_eq, mul_zero, smul_zero, Finset.sum_const_zero, zero_smul]

omit [Fintype σ] [Fintype J] in
/-- **The rule for the edges.** If the edges are renumbered by `e` after the reversal of the edges
in `S`, the function is multiplied by the signs of Wick's theorem and by a sign for every derivative
on a reversed edge. The edges in `E`, which are on the wall, join vertices in `D`. -/
def _root_.HTProof.GraphFunction.EdgeRule (h t r s : ℕ) (D : Finset (Fin n))
    (V : GraphFunction n (h+r) (t+s)) : Prop :=
  ∀ {m m' : ℕ} {u v : Fin m → Fin n} {u' v' : Fin m' → Fin n} {E : Finset (Fin m)}
    {E' : Finset (Fin m')} (e : Fin m ≃ Fin m') (S : Finset (Fin m)),
    (∀ i, u' (e i) = if i ∈ S then v i else u i) → (∀ i, v' (e i) = if i ∈ S then u i else v i) →
      (∀ i, e i ∈ E' ↔ i ∈ E) → (∀ i ∈ E, u i ∈ D ∧ v i ∈ D) →
        ∀ {q : List (Fin m × Fin (h+r))} {q'}, q'.Perm (q.map (Prod.map e id)) → ∀ {b},
          IsTestData b → suspendedOrder E e h t r s * V m' u' v' E' q' b =
            reversal E S h t r s * reflectWord S q.get * V m u v E q b

/-- **The edges in another order.** -/
theorem pairsTerm_edges {D : Finset (Fin n)} (φ : TestField odd (h+r) (t+s) σ J)
    {V : GraphFunction n (h+r) (t+s)} (hV : V.EdgeRule h t r s D)
    (hC : ∀ v a v' a', C.onWall v a v' a' → C.onWall v' a' v a ∧ v ∈ D ∧ v' ∈ D)
    (e : Fin m ≃ Fin m') (S : Finset (Fin m)) {A B : Fin m → Placed n ν (h+r)}
    {A' B' : Fin m' → Placed n ν (h+r)} (hA : ∀ i, A' (e i) = if i ∈ S then B i else A i)
    (hB : ∀ i, B' (e i) = if i ∈ S then A i else B i) {y : Fin k → Placed n ν (h+r)} (hk : 0 < k)
    {E : Finset (Fin m)} (hE : E = Finset.univ.filter fun e =>
      C.onWall (A e).vertex (A e).label (B e).vertex (B e).label) :
    suspendedOrder E e h t r s • pairsTerm φ C V A' B' y =
      reversal E S h t r s • pairsTerm φ C V A B y := by
  subst hE
  simp only [pairsTerm, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  rw [onMonomials_edges e S (A := fun i => (A i).jet) (B := fun i => (B i).jet)
    (fun i => by rw [hA]; split_ifs <;> rfl) (fun i => by rw [hB]; split_ifs <;> rfl),
    ← onMonomials_mul_left, ← onMonomials_mul_left]
  refine congrArg (fun F => onMonomials F _) (funext fun q => ?_)
  have h2 := hV e S (u := fun e => (A e).vertex) (v := fun e => (B e).vertex)
    (u' := fun e => (A' e).vertex) (v' := fun e => (B' e).vertex)
    (E := Finset.univ.filter fun e => C.onWall (A e).vertex (A e).label (B e).vertex (B e).label)
    (E' := Finset.univ.filter fun e =>
      C.onWall (A' e).vertex (A' e).label (B' e).vertex (B' e).label)
    (fun i => by rw [hA]; split_ifs <;> rfl) (fun i => by rw [hB]; split_ifs <;> rfl) (fun i => ?_)
    (fun i hi => (hC _ _ _ _ (Finset.mem_filter.mp hi).2).2) (monomialWord_map _ q)
      (φ.lettersForm_test y hk j)
  · rw [smul_eq_mul, mul_left_comm, h2]
    linear_combination (reversal _ S h t r s * V m _ _ _ (monomialWord q) (φ.lettersForm y j)) *
      reflectWord_sq S (monomialWord q).get
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, hB]
    split_ifs
    · exact ⟨fun h => (hC _ _ _ _ h).1, fun h => (hC _ _ _ _ h).1⟩
    · exact Iff.rfl

omit [Fintype σ] [Fintype J] in
/-- **The rule for the vertices.** If the vertices are permuted together with the positions of the
test form, the function `V` with the factor `c` gives the function `V'`. -/
def _root_.HTProof.GraphFunction.VertexRule (V' V : GraphFunction n H T) (π : Equiv.Perm (Fin n))
    (c : ℂ) : Prop :=
  ∀ m u v E q {b}, IsTestData b → V' m (π ∘ u) (π ∘ v) E q (permForm π b) = c * V m u v E q b

/-- The same letter at the vertex with the new number. -/
def Placed.permute (π : Equiv.Perm (Fin n)) (x : Placed n ν H) : Placed n ν H :=
  ⟨π x.vertex, x.label, x.jet⟩

/-- **The vertices in another order.** -/
theorem pairsTerm_vertices {C C' : Contraction n ν} {V' : GraphFunction n H T}
    {π : Equiv.Perm (Fin n)} {c : ℂ} (hV : V'.VertexRule V π c)
    (hC : ∀ v a v' a', C'.onWall (π v) a (π v') a' ↔ C.onWall v a v' a')
    (A B : Fin m → Placed n ν H) {y : Fin k → Placed n ν H} (hk : 0 < k) :
    pairsTerm φ C' V' (fun e => (A e).permute π) (fun e => (B e).permute π)
      (fun i => (y i).permute π) = c • pairsTerm φ C V A B y := by
  have h1 (j : Fin k → J) : φ.lettersForm (fun i => (y i).permute π) j =
      permForm π (φ.lettersForm y j) := by
    funext z
    rw [permForm_eq_partialJet, partialJet_nil]
    exact ((map_smul (partialPull π) _ _).trans (congrArg _ (partialPull_comp _ _ _))).symm
  simp only [pairsTerm, Finset.smul_sum, smul_smul, h1, ← onMonomials_mul_left]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  refine congrArg (fun F => onMonomials F _) (funext fun q => ?_)
  exact (congrArg (fun E => V' m _ _ E _ _) (Finset.filter_congr fun e _ => hC _ _ _ _)).trans
    (hV m _ _ _ _ (φ.lettersForm_test y hk j))

end Value

end HTProof.Pairing
end
