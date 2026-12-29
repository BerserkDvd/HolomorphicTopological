module

public import HTProof.Fields.DefectRestrict
public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.IntrinsicWickTheory
public import HTProof.Universal.IntrinsicEdge

/-!
# One contraction between the bulk and a linear defect

Layer F, for statement D9 of `SPEC.md`, section 7. The mixed part of the vector field on the defect
is a sum over matchings of the letters at the vertices of a graph. Here is the value of a matching
with one pair, of a letter `x` at the bulk vertex and a letter `y` at the defect vertex. If `p` and
`q` are their orders and `X` and `Y` the remaining letters at the two vertices, it is

  `± ⟨x, y⟩ (-∂)^p ∂^q X · Y`, restricted to the defect,

or the same with the factors in the other order, if the defect vertex comes first
(`pairTerm_onePair`, `momentumPair`). It is an interaction on the defect, so this holds modulo total
derivatives along the defect and constants. The derivatives normal to the defect are taken before
the restriction. The factor `π^(-h)` in the weight of the edge
(`Graph.Defect.Intrinsic.mixedPoly_edge`) cancels the normalization of the interactions on the
defect.

For the calculation all letters are put in one operator algebra, that of the bulk with the fields of
the bulk and of the defect (`allFields`). The map `confine` of this algebra to the operators on the
defect is the restriction for the bulk fields. It annihilates the normal derivatives of the fields
of the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator Operator.PairingData
open scoped Classical

variable {H T k l m n : ℕ}

theorem orderedProduct_zero {B : Type} [Ring B] (f : Fin k → B) (i : Fin k) (hi : f i = 0) :
    orderedProduct f = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [orderedProduct]
    induction i using Fin.cases with
    | zero => rw [hi, zero_mul]
    | succ i => rw [ih (fun j => f j.succ) i hi, mul_zero]

section Rule

/-- The contraction along one edge: each derivative on the edge is replaced by `ε` times the
momentum of the vertex `v`. -/
def edgeRule (ε : ℂ) (w : Fin k → Fin n) (v : Fin n) : EdgeJets m (Fin k) H →ₐ[ℂ] Jets (Fin k) H :=
  aeval fun j => Sum.elim (fun _ => ε • jetAt w v j.2) (fun i => X (i, j.2)) j.1

variable (ε : ℂ) (w : Fin k → Fin n) (v : Fin n)

theorem edgeRule_monomial (p : Powers m k H) : edgeRule ε w v (monomial p (1 : ℂ)) =
    Graph.variablesOf (freeWord p) * ∏ j, ε • jetAt w v ((shiftWord p).get j).2 := by
  have h1 : (edgeRule ε w v).comp
      (rename fun i : Fin k × Fin H => ((Sum.inr i.1 : Fin m ⊕ Fin k), i.2)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [edgeRule]
  rw [show monomial p (1 : ℂ) = wordJet (shiftWord p).get (Graph.variablesOf (freeWord p)) by
    rw [← edgeSymbol_eq, ← differences_withEdges, ← edgeLift_monomial, differences_lift],
    wordJet, map_mul, map_prod]
  refine congrArg₂ (· * ·) (DFunLike.congr_fun h1 _) (Finset.prod_congr rfl fun j _ => ?_)
  simp [edgeRule]

/-- The contraction along one edge, on the letters: the paired letters are evaluated at the momentum
of `v`, with opposite signs. -/
theorem edgeRule_tensor (e : Fin l ≃ Letter 1 (Fin k)) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    edgeRule ε w v (differences 1 (Fin k) H (rename (Prod.map e id) (tensorJets u))) =
      aeval (fun c => ε • jetAt w v c) (u (e.symm (.inl 0))) *
        aeval (fun c => -(ε • jetAt w v c)) (u (e.symm (.inr (.inl 0)))) *
          ∏ i, rename (fun c => (i, c)) (u (e.symm (.inr (.inr i)))) := by
  let φ : Jets (Fin l) H →ₐ[ℂ] Jets (Fin k) H :=
    ((edgeRule ε w v).comp (differences 1 (Fin k) H)).comp (rename (Prod.map e id))
  have hφ (i : Fin l) (y : MvPolynomial (Fin H) ℂ) : φ (rename (fun c => (i, c)) y) =
      aeval (fun c => φ (X (i, c))) y := by
    have h : φ.comp (rename fun c => (i, c)) = aeval fun c => φ (X (i, c)) := by
      apply MvPolynomial.algHom_ext
      intro c
      rw [AlgHom.comp_apply, rename_X, aeval_X]
    exact DFunLike.congr_fun h y
  have hx (j : Letter 1 (Fin k)) (c : Fin H) : φ (X (e.symm j, c)) =
      Sum.elim (fun _ => ε • jetAt w v c) (Sum.elim (fun _ => -(ε • jetAt w v c))
        (fun i => X (i, c))) j := by
    simp only [φ, AlgHom.comp_apply, rename_X, Prod.map_apply, Equiv.apply_symm_apply, id_eq,
      differences, edgeRule, aeval_X]
    rcases j with j | j | j <;> simp
  have hr (i : Fin k) : (rename fun c => (i, c) :
      MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Fin k) H) = aeval fun c => X (i, c) := by
    apply MvPolynomial.algHom_ext
    intro c
    rw [rename_X, aeval_X]
  change φ (tensorJets u) = _
  rw [tensorJets, map_prod, ← Equiv.prod_comp e.symm]
  simp only [hφ, hx, hr]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one,
    ← mul_assoc]
  rfl

/-- The polynomial in the derivatives of the remaining letters `g` left by the pair `i, j` of a
letter of the first word and a letter of the second. The paired letters are evaluated at the
momentum of the word `v`: with the sign `-1` for the letter of this word, and `1` for the other
one. -/
def momentumPair (v : Fin 2) (w : Fin l → Fin 2) (i j : Fin l) (u : Fin l → MvPolynomial (Fin H) ℂ)
    (g : Fin k → Fin l) : Jets (Fin k) H :=
  aeval (fun c => (if v = 0 then -1 else 1 : ℂ) • jetAt (w ∘ g) v c) (u i) *
    aeval (fun c => -((if v = 0 then -1 else 1 : ℂ) • jetAt (w ∘ g) v c)) (u j) *
      ∏ a, rename (fun c => (a, c)) (u (g a))

end Rule

theorem realize_empty {ν : Type} (F : PairingData ν H T) (y : Fin k → ν) (hk : k = 0)
    (P : Jets (Fin k) H) : ∃ z : ℂ, (F.fields.letters y).realize P = algebraMap ℂ _ z := by
  subst hk
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨z, hz⟩ := hP
    obtain ⟨z', hz'⟩ := hQ
    exact ⟨z + z', by rw [map_add, hz, hz', map_add]⟩
  | monomial p c =>
    exact ⟨c, by rw [Letters.realize_monomial, Letters.word, orderedProduct,
      ← Algebra.algebraMap_eq_smul_one]⟩

end HTProof.Pairing

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData Graph MvPolynomial
open Graph.Defect (Momenta Probe vertexFactor vertexFactor_ne)
open Graph.Defect.Intrinsic (mixedPoly mixedMaster)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s k l m n : ℕ}
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

section Confine

/-- The fields of the bulk and of the defect together, as fields in the bulk. Only the fields of the
bulk are paired. -/
def allFields : PairingData (ι ⊕ κ) (h+r) (t+s) where
  odd := Sum.elim G.odd A.odd
  pair
    | .inl i, .inl j => G.pair i j
    | _, _ => 0
  parity := by
    rintro (i | i) (j | j) hne <;> first | exact G.parity i j hne | exact (hne rfl).elim

/-- The value on the defect of a jet of a field of the bulk or of the defect. -/
def confinedJet : ι ⊕ κ → (Fin (h+r) → ℕ) → Alg (theory G.odd A r).odd h
  | .inl i, p => jet _ (.inl (i, p ∘ Fin.natAdd h)) (p ∘ Fin.castAdd r)
  | .inr c, p => if p ∘ Fin.natAdd h = 0 then jet _ (.inr c) (p ∘ Fin.castAdd r) else 0

theorem confinedJet_commute (x y : ι ⊕ κ) (p q : Fin (h+r) → ℕ) :
    confinedJet G A x p * confinedJet G A y q =
      exchange (allFields G A).odd x y • (confinedJet G A y q * confinedJet G A x p) := by
  rcases x with i | c <;> rcases y with j | e <;> unfold confinedJet
  · exact commute (theory G.odd A r).odd (.inl (i, _)) (.inl (j, _)) _ _
  · dsimp only
    split_ifs
    · exact commute (theory G.odd A r).odd (.inl (i, _)) (.inr e) _ _
    · simp
  · dsimp only
    split_ifs
    · exact commute (theory G.odd A r).odd (.inr c) (.inl (j, _)) _ _
    · simp
  · dsimp only
    split_ifs
    · exact commute (theory G.odd A r).odd (.inr c) (.inr e) _ _
    all_goals simp

/-- The value of an operator on the defect. For the fields of the bulk it is the restriction. The
normal derivatives of the fields of the defect are zero. -/
def confine : Alg (allFields G A).odd (h+r) →ₐ[ℂ] Alg (theory G.odd A r).odd h :=
  Operator.lift _ (confinedJet G A) (confinedJet_commute G A)

theorem confine_jet (x : ι ⊕ κ) (p : Fin (h+r) → ℕ) :
    confine G A (jet _ x p) = confinedJet G A x p := lift_jet _ _ _ _ _

variable (x : Fin k → ι ⊕ κ) (hk : 0 < k)

/-- The interaction on the defect given by a polynomial in the derivatives of the letters `x`. -/
theorem realize_confine (P : Momenta k h r) :
    realize A x hk G.odd P = (vertexFactor h)⁻¹ • (theory G.odd A r).localClass
      (confine G A (((allFields G A).fields.letters x).realize P)) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, smul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, map_smul, map_smul, map_smul, realize_monomial, Letters.realize_monomial, one_smul,
      smul_comm c]
    congr 2
    rw [Letters.word, map_orderedProduct, projectWord]
    split
    · rename_i hv
      refine ((theory G.odd A r).localClass_word hk (project ∘ jetLabels x (normalIndex d))
        fun i a => d (i, Fin.castAdd r a)).trans ?_
      refine congrArg _ (congrArg orderedProduct (funext fun i => ?_))
      have hi : asJet (project (x i, normalIndex d i)) = (x i, normalIndex d i) := hv i
      refine Eq.trans ?_ (confine_jet G A (x i) fun a => d (i, a)).symm
      change jet _ (project (x i, normalIndex d i)) _ = _
      cases hx : x i with
      | inl j => rfl
      | inr c =>
        rw [hx] at hi
        exact (ite_eq_left (show normalIndex d i = 0 from (congrArg Prod.snd hi).symm)).symm
    · rename_i hv
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      refine ((congrArg _ (orderedProduct_zero (k := k) _ i ?_)).trans (map_zero _)).symm
      refine (confine_jet G A (x i) fun a => d (i, a)).trans ?_
      change asJet (project (x i, normalIndex d i)) ≠ (x i, normalIndex d i) at hi
      cases hx : x i with
      | inl j =>
        rw [hx] at hi
        exact absurd rfl hi
      | inr c =>
        rw [hx] at hi
        exact ite_eq_right fun h0 => hi (by rw [show normalIndex d i = 0 from h0]; rfl)

/-- Polynomials with the same action on all test data give the same interaction on the defect. -/
theorem realize_congr {P Q : Momenta n h r}
    (he : ∀ a : Probe n h t r s, Graph.Defect.action a P = Graph.Defect.action a Q)
    (w : Fin k → Fin n) (l : List (Fin k × Fin (h+r))) :
    realize A x hk G.odd (variablesOf l * substitute w _ P) =
      realize A x hk G.odd (variablesOf l * substitute w _ Q) := by
  refine sub_eq_zero.mp (faithful G.odd A s _ fun φ ψ => ?_)
  rw [map_sub, integral_realize, integral_realize, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← action_substitute, ← action_substitute, he]

end Confine

section Edge

/-- The sign of the single edge in the vector field, if it goes from the first vertex to the second
and `v` is the bulk vertex. -/
def singleSign (h t r s : ℕ) (v : Fin 2) : ℂ :=
  if v = 0 then (-1) ^ (h+r+(t+s)) else (-1) ^ ((h+r+(t+s)) * (h+t))

variable {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) {v : Fin 2}
  (hv : v ∉ D)

include hv in
/-- The interaction left by the single edge, with its sign in the vector field. -/
theorem realize_edge (x : Fin k → ι ⊕ κ) (hk : 0 < k) {B : Graph 2 1} (h0 : B.src 0 = 0)
    (hg : B.Connected) (E : Finset (Fin 1)) (he : E ⊆ B.edgeSet D) (w : Fin k → Fin 2)
    (Q : EdgeJets 1 (Fin k) (h+r)) :
    ((-1 : ℂ) ^ (h+t) * mixedMaster D E h t r s) •
        realize A x hk G.odd (outputSymbol D hd hu w B hg E he hc t Q) =
      singleSign h t r s v • (theory G.odd A r).localClass (confine G A
        (((allFields G A).fields.letters x).realize
          (edgeRule (if v = 0 then -1 else 1) w v Q))) := by
  have h1 : edgeRule (if v = 0 then -1 else 1) w v Q = ∑ p ∈ Q.support, Q.coeff p •
      (variablesOf (freeWord p) * substitute w (h+r)
        (∏ j, (if v = 0 then -1 else 1 : ℂ) • X (v, ((shiftWord p).get j).2))) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show monomial p (Q.coeff p) = Q.coeff p • monomial p (1 : ℂ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, edgeRule_monomial, map_prod]
    refine congrArg (fun z => Q.coeff p • (_ * z)) (Finset.prod_congr rfl fun j _ => ?_)
    rw [map_smul, substitute, aeval_X]
  have h2 : singleSign h t r s v • (theory G.odd A r).localClass (confine G A
      (((allFields G A).fields.letters x).realize (edgeRule (if v = 0 then -1 else 1) w v Q))) =
      (singleSign h t r s v * vertexFactor h) •
        realize A x hk G.odd (edgeRule (if v = 0 then -1 else 1) w v Q) := by
    rw [realize_confine, smul_smul, mul_assoc, mul_inv_cancel₀ (vertexFactor_ne h), mul_one]
  rw [h2, h1, outputSymbol, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_comm _ (Q.coeff p), smul_comm _ (Q.coeff p)]
  congr 1
  rw [edgeSymbol, ← map_smul, ← map_smul, ← mul_smul_comm, ← mul_smul_comm, ← map_smul, ← map_smul]
  refine realize_congr (s := s) G A x hk (fun a => ?_) w _
  rw [Graph.Defect.Intrinsic.mixedPoly_edge hv hg hd hu E he hc (shiftWord p).get a, h0]
  by_cases h3 : v = 0
  · subst h3
    simp [singleSign]
  · simp only [h3, Ne.symm h3, singleSign, ite_false]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Edge

section Term

variable (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (χ : Orientation)

/-- The contribution of one matching of the letters `y` with derivatives `u`, without the
coefficients of the couplings. -/
def pairTerm (w : Fin l → Fin (n+1)) (y : Fin l → ι ⊕ κ) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (p : Matching w) : Local G.odd A r :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    (χ D (graph p) (colors D w y p) * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D w y) p) •
      realize A (y ∘ freeLabel p) hp.2 G.odd
        (outputSymbol D hd hu (freeOwner p) (graph p) hp.1 (colors D w y p) (allowed D w y p) hc t
          (differences _ _ _ (arrange p (tensorJets u))))
  else 0

theorem etaTerm_pair (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    etaTerm D hd hu hc G A χ ℏ x u c p =
      pairTerm G A D hd hu hc χ (JetWord.owner x) (JetWord.labels x) (JetWord.jets x) p ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card *
          collect (JetWord.degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ) := by
  unfold etaTerm pairTerm
  split
  · exact smul_tmul' _ _ _
  · exact (zero_tmul _ _).symm

end Term

section Value

variable {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s) {v : Fin 2}
  (hv : v ∉ D) {w : Fin l → Fin 2} (hw : Monotone w) {i j : Fin l} (hi : w i = 0) (hj : w j = 1)

include hv in
theorem pair_allFields (y : Fin l → ι ⊕ κ) : wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
    (pair G A D w y) (onePair hw hi hj) = wickFactor (oddPlaces (allFields G A).odd y)
      ((allFields G A).fields.coeff y) (onePair hw hi hj) := by
  unfold wickFactor
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun e he => ?_)
  obtain rfl : e = toLex (i, j) := Finset.mem_singleton.mp he
  have hn : ¬internal w D (toLex (i, j)) := by
    rintro ⟨h2, h3⟩
    change w i ∈ D at h2
    change w j ∈ D at h3
    rw [hi] at h2
    rw [hj] at h3
    fin_cases v
    · exact hv h2
    · exact hv h3
  unfold pair Fields.coeff
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  change (match y i, y j with
    | .inl a, .inl b => G.pair a b
    | .inr a, .inr b => if internal w D (toLex (i, j)) then A.pair a b else 0
    | _, _ => 0) = (allFields G A).pair (y i) (y j)
  rcases y i with a | a <;> rcases y j with b | b
  · rfl
  · rfl
  · rfl
  · exact ite_eq_right hn

include hv in
/-- **The value of one pair**, with its sign in the vector field, in terms of the enumeration `g` of
the remaining letters. -/
theorem pairTerm_onePair (y : Fin l → ι ⊕ κ) (u : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    {g : Fin k → Fin l} (hg : StrictMono g) (hg' : ∀ a, (a ≠ i ∧ a ≠ j) ↔ ∃ b, g b = a) :
    (-1 : ℂ) ^ (h+t) • pairTerm G A D hd hu hc (masterOrientation h t r s) w y u
        (onePair hw hi hj) =
      (singleSign h t r s v * wickFactor (oddPlaces (allFields G A).odd y)
        ((allFields G A).fields.coeff y) (onePair hw hi hj)) •
        (theory G.odd A r).localClass (confine G A (((allFields G A).fields.letters (y ∘ g)).realize
          (momentumPair v w i j u g))) := by
  let p := onePair hw hi hj
  have hf := freeLabel_unique p hg (fun a => (mem_unused_onePair hw hi hj a).trans (hg' a))
    (fun {k} f => (theory G.odd A r).localClass (confine G A
      (((allFields G A).fields.letters (y ∘ f)).realize (momentumPair v w i j u f))))
  rw [← hf]
  have h0 : (graph p : Graph 2 1) = oneEdge := onePair_graph hw hi hj
  have hcon : (graph p : Graph 2 1).Connected := by rw [h0]; exact oneEdge.connected_two
  by_cases hk : 0 < (unused p).card
  · have h1 := realize_edge G A hd hu hc hv (y ∘ freeLabel p) hk (B := graph p)
      (congrArg (fun F : Graph 2 1 => F.src 0) h0) hcon (colors D w y p) (allowed D w y p)
      (freeOwner p) (differences 1 _ _ (arrange p (tensorJets u)))
    have he := Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))
    have h2 : (places p).symm (.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = i :=
      congrArg (fun e : Edge l => (ofLex e).1) he
    have h3 : (places p).symm (.inr (.inl (⟨0, Nat.one_pos⟩ : Fin 1))) = j :=
      congrArg (fun e : Edge l => (ofLex e).2) he
    have h4 : edgeRule (if v = 0 then -1 else 1) (freeOwner p) v
        (differences 1 _ _ (arrange p (tensorJets u))) = momentumPair v w i j u (freeLabel p) := by
      refine (edgeRule_tensor (if v = 0 then -1 else 1) (freeOwner p) v (places p) u).trans
        (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl)
      · exact congrArg (fun a => aeval (fun c => (if v = 0 then -1 else 1 : ℂ) •
          jetAt (freeOwner p) v c) (u a)) h2
      · exact congrArg (fun a => aeval (fun c => -((if v = 0 then -1 else 1 : ℂ) •
          jetAt (freeOwner p) v c)) (u a)) h3
    have h5 : pairTerm G A D hd hu hc (masterOrientation h t r s) w y u p =
        (mixedMaster D (colors D w y p) h t r s *
          wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D w y) p) •
        realize A (y ∘ freeLabel p) hk G.odd (outputSymbol D hd hu (freeOwner p) (graph p) hcon
          (colors D w y p) (allowed D w y p) hc t (differences _ _ _ (arrange p (tensorJets u)))) :=
      dite_eq_left ⟨hcon, hk⟩
    rw [h4] at h1
    rw [h5, pair_allFields G A hv hw hi hj, smul_smul, ← mul_assoc, mul_comm (_ * _), mul_smul]
    refine (congrArg (_ • ·) h1).trans ?_
    rw [smul_smul, mul_comm]
  · obtain ⟨z, hz⟩ := realize_empty (allFields G A) (y ∘ freeLabel p) (by omega)
      (momentumPair v w i j u (freeLabel p))
    have h1 : pairTerm G A D hd hu hc (masterOrientation h t r s) w y u p = 0 :=
      dite_eq_right fun h => hk h.2
    rw [h1, hz, AlgHom.commutes, localClass_scalar, smul_zero, smul_zero]

end Value

end HTProof.Pairing.Defect.Intrinsic
end
