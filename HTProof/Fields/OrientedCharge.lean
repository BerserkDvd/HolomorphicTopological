module

public import HTProof.Fields.DefectCharge
public import HTProof.Fields.OrientedWickTheory

/-!
# The vector field on a defect without fields of its own, when only single edges join it to the bulk

Layers F and D, for statement D9 of `SPEC.md`, section 7. The bulk has dimension `d = h+r+t+s` and
the defect dimension `h+t`, which can be zero. The letters on the defect are the restrictions
`(φ^i, n)` of the normal holomorphic derivatives `∂^n φ^i` of the bulk fields. The restriction of
operators (`restrictOp`) and the charge `{F, ·}` of a bulk density on the operators of the defect
(`bulkCharge`) are those of `DefectRestrict.lean`, in this alphabet. Under the conditions of
`DefectCharge.lean`, that is, for `2 ≤ s` or for charged densities (`Charged`), the vector field on
the coupling of the defect is

  `η(F ⊗ x, E ⊗ y) = (-1)^d [{F, E}] ⊗ x y`   (`defectEta_tree`).

So if `x y` is not zero, the equation for the coupling on the defect says that `{F, E}` is the sum
of a constant and of total derivatives along the defect. If `h = 0`, for example for a point or for
a topological line, there are no total derivatives, and `{F, E}` has to be a constant.

A defect without fields of its own is the case of an empty set of defect fields. The operators in
the two alphabets are compared by the map `dropFields`, and the vector field here is the image of
the mixed part of the other one (`etaOf_drop`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator TensorProduct Koszul Operator.PairingData Graph
open Intrinsic (Orientation fieldVariation fieldVariation_parity pairTerm etaTerm_pair mixedEta
  mixedEta_charge bulkWord SingleEdges wordPresentation word_homogeneous)
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t r s k l m n : ℕ}
variable (G : PairingData ι (h+r) (t+s))

section Drop

/-- No fields on the defect. -/
def noFields (h t : ℕ) : PairingData Empty h t where
  odd := Empty.elim
  pair := Empty.elim
  parity i := i.elim

/-- The operators on the defect in the alphabet with an empty set of defect fields, as operators in
the restricted bulk fields. -/
def dropFields :
    Alg (Intrinsic.theory G.odd (noFields h t) r).odd h →ₐ[ℂ] Alg (labels G.odd h t r).odd h :=
  Operator.lift _ (fun x q => Sum.elim (fun b => jet _ b q) Empty.elim x) (by
    rintro (b | b) (c | c) p q
    · exact commute (labels G.odd h t r).odd b c p q
    · exact c.elim
    · exact b.elim
    · exact b.elim)

theorem dropFields_jet (b : Jet ι r) (q : Fin h → ℕ) :
    dropFields G (t := t) (jet _ (.inl b) q) = jet _ b q := lift_jet _ _ _ _ _

theorem dropFields_derivative (c : Fin h)
    (x : Alg (Intrinsic.theory G.odd (noFields h t) r).odd h) :
    dropFields G ((derivatives _ h).D c x) = (derivatives _ h).D c (dropFields G x) := by
  induction x using Operator.induction _ with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j b p =>
    rcases b with b | b
    · rw [Operator.step, dropFields_jet, dropFields_jet, Operator.step]
    · exact b.elim
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem dropFields_iterD (q : Fin h → ℕ)
    (x : Alg (Intrinsic.theory G.odd (noFields h t) r).odd h) :
    dropFields G (iterD _ q x) = iterD _ q (dropFields G x) := by
  induction q using orders_induction with
  | zero => rw [iterD_zero, iterD_zero]
  | step q c ih => rw [iterD_step, dropFields_derivative, ih, iterD_step]

theorem reflect_dropFields (x : Alg (Intrinsic.theory G.odd (noFields h t) r).odd h) :
    reflectFields _ h (dropFields G x) = dropFields G (reflectFields _ h x) := by
  induction x using Operator.induction _ with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j b p =>
    rcases b with b | b
    · rw [dropFields_jet, reflect_jet, reflect_jet, map_smul, dropFields_jet]
      rfl
    · exact b.elim
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem dropFields_product (b : Fin n → Jet ι r) (q : Fin n → Fin h → ℕ) :
    dropFields G (t := t) (Operator.product _ (Sum.inl ∘ b) q) = Operator.product _ b q := by
  rw [Operator.product, Operator.product, map_orderedProduct]
  exact congrArg orderedProduct (funext fun i => dropFields_jet G (b i) (q i))

/-- The same map on interactions, the classes modulo total derivatives and constants. -/
def dropClass : Intrinsic.Local G.odd (noFields h t) r →ₗ[ℂ] Local G.odd h r :=
  (totalsOp (Intrinsic.theory G.odd (noFields h t) r).odd h).mapQ
    (totalsOp (labels G.odd h t r).odd h)
    ((remove (labels G.odd h t r).odd h).comp
      ((dropFields G (t := t)).toLinearMap.comp (positive _ h).subtype)) (by
    refine iSup_le fun c => ?_
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_iSup_of_mem c (⟨remove (labels G.odd h t r).odd h
      (dropFields G (t := t) x.val), ?_⟩ : _ ∈ LinearMap.range (partialOp _ c))
    exact (remove_derivative (labels G.odd h t r).odd c _).symm.trans
      (congrArg (remove (labels G.odd h t r).odd h) (dropFields_derivative G c x.val).symm))

theorem dropClass_local (x : Alg (Intrinsic.theory G.odd (noFields h t) r).odd h) :
    dropClass G ((Intrinsic.theory G.odd (noFields h t) r).localClass x) =
      (labels G.odd h t r).localClass (dropFields G x) := by
  change (totalsOp _ h).mkQ (remove (labels G.odd h t r).odd h
    (dropFields G (remove (Intrinsic.theory G.odd (noFields h t) r).odd h x).val)) = _
  rw [remove_val, map_sub, AlgHom.commutes, map_sub, remove_scalar, sub_zero]
  rfl

end Drop

section Restrict

/-- **Restriction of a local operator of the bulk to the defect.** The jet of order `p` of `φ^i`
becomes the jet, of the tangential part of the order, of the letter `(φ^i, n)`, where `n` is the
normal part of the order. -/
def restrictOp : Alg G.odd (h+r) →ₐ[ℂ] Alg (labels G.odd h t r).odd h :=
  Operator.lift G.odd
    (fun i p => jet (labels G.odd h t r).odd (i, p ∘ Fin.natAdd h) (p ∘ Fin.castAdd r))
    fun i j _ _ => commute (labels G.odd h t r).odd (i, _) (j, _) _ _

theorem restrictOp_jet (i : ι) (p : Fin (h+r) → ℕ) : restrictOp G (jet G.odd i p) =
    jet (labels G.odd h t r).odd (i, p ∘ Fin.natAdd h) (p ∘ Fin.castAdd r) :=
  lift_jet _ _ _ _ _

theorem dropFields_restrictOp (x : Alg G.odd (h+r)) :
    dropFields G (Intrinsic.restrictOp G (noFields h t) x) = restrictOp G x := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [Intrinsic.restrictOp_jet, dropFields_jet, restrictOp_jet]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The restriction commutes with the derivatives along the defect. -/
theorem restrictOp_iterD (q : Fin h → ℕ) (n : Fin r → ℕ) (x : Alg G.odd (h+r)) :
    restrictOp G (t := t) (iterD G.odd (Fin.append q n) x) =
      iterD _ q (restrictOp G (iterD G.odd (Fin.append 0 n) x)) := by
  rw [← dropFields_restrictOp, Intrinsic.restrictOp_iterD, dropFields_iterD, dropFields_restrictOp]

theorem reflect_restrictOp (x : Alg G.odd (h+r)) :
    reflectFields (labels G.odd h t r).odd h (restrictOp G x) =
      restrictOp G (reflectFields G.odd (h+r) x) := by
  rw [← dropFields_restrictOp, reflect_dropFields, Intrinsic.reflect_restrictOp,
    dropFields_restrictOp]

theorem restrictOp_homogeneous {x : Alg G.odd (h+r)} (hx : Homogeneous G.odd k x) :
    Homogeneous (labels G.odd h t r).odd k (restrictOp G x) := by
  rw [Homogeneous, reflect_restrictOp, hx, map_smul]

variable [Fintype ι] {F : Alg G.odd (h+r)}

/-- The values of the charge on the letters `(φ^i, n)` of the defect: the restriction of the normal
derivatives of the variation of `φ^i`. -/
def bulkCharacteristic (F : Alg G.odd (h+r)) (b : Jet ι r) : Alg (labels G.odd h t r).odd h :=
  restrictOp G (iterD G.odd (Fin.append 0 b.2) (fieldVariation G F b.1))

theorem bulkCharacteristic_parity (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (b : Jet ι r) : Homogeneous (labels G.odd h t r).odd
      (((labels G.odd h t r).odd b).toNat + 1) (bulkCharacteristic G F b) :=
  restrictOp_homogeneous G ((fieldVariation_parity G hc hF b.1).iterD _)

/-- **The charge of the bulk density on the operators of the defect**: the odd derivation
`{F, ·}`. -/
def bulkCharge (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F) :
    Alg (labels G.odd h t r).odd h →ₗ[ℂ] Alg (labels G.odd h t r).odd h :=
  (labels G.odd h t r).evolution (bulkCharacteristic G F) (bulkCharacteristic_parity G hc hF)

variable (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)

/-- The charge on a jet of a letter `(φ^i, n)`: the variation of `φ^i`, with the derivatives of the
jet along the defect and the derivatives `n` normal to it, restricted to the defect. -/
theorem bulkCharge_jet (b : Jet ι r) (q : Fin h → ℕ) : bulkCharge G hc hF (jet _ b q) =
    restrictOp G (iterD G.odd (Fin.append q b.2) (fieldVariation G F b.1)) :=
  (evolution_jet _ _ _ _ _).trans (restrictOp_iterD G q b.2 _).symm

theorem bulkCharge_mul (x y : Alg (labels G.odd h t r).odd h) : bulkCharge G hc hF (x * y) =
    bulkCharge G hc hF x * y + twist _ 1 x * bulkCharge G hc hF y := evolution_mul _ _ _ _ _

theorem bulkCharge_scalar (z : ℂ) : bulkCharge G hc hF (algebraMap ℂ _ z) = 0 :=
  evolution_scalar _ _ _ _

/-- The charge commutes with the derivatives along the defect. -/
theorem bulkCharge_iterD (q : Fin h → ℕ) (x : Alg (labels G.odd h t r).odd h) :
    bulkCharge G hc hF (iterD _ q x) = iterD _ q (bulkCharge G hc hF x) :=
  evolution_iterD _ _ _ _ _

theorem dropFields_charge (x : Alg (Intrinsic.theory G.odd (noFields h t) r).odd h) :
    dropFields G (Intrinsic.bulkCharge G (noFields h t) hc hF x) =
      bulkCharge G hc hF (dropFields G x) := by
  induction x using Operator.induction _ with
  | c z => rw [Intrinsic.bulkCharge_scalar, map_zero, AlgHom.commutes, bulkCharge_scalar]
  | j b q =>
    rcases b with b | b
    · rw [Intrinsic.bulkCharge_jet, dropFields_restrictOp, dropFields_jet, bulkCharge_jet]
    · exact b.elim
  | mul x y hx hy =>
    rw [Intrinsic.bulkCharge_mul, map_add, map_mul, map_mul, map_mul, hx, hy, bulkCharge_mul,
      twist_odd _ odd_one, twist_odd _ odd_one, reflect_dropFields]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Restrict

section Compare

/-- A connected graph with all vertices on the defect, and at least two of them, is not tight, since
each of its edges is a bulk edge. -/
theorem not_tight_full {D : Finset (Fin n)} {B : Graph n m} (hg : B.Connected) (hd : D.Nonempty)
    (hu : ¬Dᶜ.Nonempty) (hn : 1 < n) (hc : 0 < r+s) : ¬Graph.Defect.Laman D B h t r s := by
  intro hl
  have h0 := hl.1
  have h1 := edge_bound B hg
  cases m with
  | zero => omega
  | succ m =>
    rw [Graph.Defect.tau_full hd, Finset.not_nonempty_iff_eq_empty.mp hu, Finset.card_empty] at h0
    have h2 : ((h : ℤ) + t) * ((n : ℤ) - 1) ≤ ((h : ℤ) + t) * (m + 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h3 : 0 ≤ ((r : ℤ) + s - 1) * (m + 1) := mul_nonneg (by omega) (by positivity)
    push_cast at h0
    nlinarith

variable (a : Fin k → ι) (hk : 0 < k)

/-- A polynomial in the derivatives of letters of the bulk gives the same interaction on the defect
in the two alphabets. -/
theorem realize_drop (P : Graph.Defect.Momenta k h r) :
    dropClass G (Intrinsic.realize (noFields h t) (Sum.inl ∘ a) hk G.odd P) =
      realize G.odd h t r a hk P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial d c =>
    rw [show MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
      Intrinsic.realize_monomial, realize_monomial, map_smul]
    refine congrArg (fun z => c • (Graph.Defect.vertexFactor h)⁻¹ • z) ?_
    let b : Fin k → Jet ι r := fun i => (a i, normalIndex d i)
    let q : Fin k → Fin h → ℕ := fun i c => d (i, Fin.castAdd r c)
    have h1 : Intrinsic.projectWord (noFields h t) (packed (Sum.inl ∘ a) hk d) G.odd =
        (Intrinsic.theory G.odd (noFields h t) r).localClass (Operator.product _ (Sum.inl ∘ b) q) :=
      (ite_eq_left fun i => rfl).trans
        ((Intrinsic.theory G.odd (noFields h t) r).localClass_word hk (Sum.inl ∘ b) q)
    rw [h1, dropClass_local, dropFields_product]
    exact ((labels G.odd h t r).localClass_word hk b q).symm

variable {D : Finset (Fin (n+1))} (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)

/-- The interaction left by a graph without defect edges in the two alphabets. The weights agree by
`Graph.Defect.Intrinsic.action_mixedPoly_empty`. -/
theorem output_drop (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (hg : B.Connected)
    {E : Finset (Fin m)} (hE : E = ∅) (he : E ⊆ B.edgeSet D) (Q : EdgeJets m (Fin k) (h+r)) :
    dropClass G (Intrinsic.realize (noFields h t) (Sum.inl ∘ a) hk G.odd
      (Intrinsic.outputSymbol D hd hu w B hg E he hc t Q)) =
      realize G.odd h t r a hk (outputSymbol D hd w B hg hc t Q) := by
  subst hE
  rw [← realize_drop]
  refine congrArg _ ?_
  rw [Intrinsic.outputSymbol, outputSymbol, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul]
  refine congrArg _ ?_
  exact Intrinsic.realize_congr (s := s) G (noFields h t) _ hk (fun a =>
    (Graph.Defect.Intrinsic.action_mixedPoly_empty hg hd hu hc (shiftWord p).get a).symm) w _

/-- The contribution of a matching in the two alphabets. -/
theorem etaTerm_drop (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    χ D (graph p) ∅ • etaTerm D hd hc G ℏ x u c p =
      dropClass G (pairTerm G (noFields h t) D hd hu hc χ (JetWord.owner x)
        (Sum.inl ∘ JetWord.labels x) (JetWord.jets x) p) ⊗ₜ[ℂ] G.matchWeight x u c ℏ p := by
  have hE : Intrinsic.colors D (JetWord.owner x) (Sum.inl ∘ JetWord.labels x : _ → ι ⊕ Empty) p =
      ∅ := Finset.filter_false_of_mem fun i _ h => absurd h.2.1 (by simp)
  have h1 : Intrinsic.pair G (noFields h t) D (JetWord.owner x) (Sum.inl ∘ JetWord.labels x) =
      G.fields.coeff (JetWord.labels x) := rfl
  unfold etaTerm pairTerm
  split
  · rename_i hp
    have h2 := output_drop G (JetWord.labels x ∘ freeLabel p) hp.2 hd hu hc (freeOwner p) (graph p)
      hp.1 hE (Intrinsic.allowed D _ _ p) (differences _ _ _
        (arrange p (tensorJets (JetWord.jets x))))
    refine Eq.trans ?_ (congrArg (· ⊗ₜ[ℂ] _) ((map_smul _ _ _).trans (congrArg₂ (· • ·)
      (congrArg₂ (· * ·) (congrArg (χ D (graph p)) hE) (by rw [h1])) h2))).symm
    rw [smul_smul, smul_tmul']
    rfl
  · rw [map_zero, zero_tmul, smul_zero]

end Compare

section Lift

variable {C : (n : ℕ) → (Fin n → Jet ι r) → Prop}

/-- A sum of words on the defect, in the alphabet with an empty set of defect fields. -/
def liftWords (v : Operator.Words (labels G.odd h t r).odd h k C) :
    Operator.Words (Intrinsic.theory G.odd (noFields h t) r).odd h k fun _ _ => True where
  index := v.index
  finite := v.finite
  len := v.len
  label i := Sum.inl ∘ v.label i
  order := v.order
  coeff := v.coeff
  parity := v.parity
  good _ := trivial

theorem dropFields_value (v : Operator.Words (labels G.odd h t r).odd h k C) :
    dropFields G (liftWords G v).value = v.value := by
  rw [Words.value, Words.value, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg _ (dropFields_product G (v.label i) (v.order i))

theorem liftWords_homogeneous (v : Operator.Words (labels G.odd h t r).odd h k C) :
    Homogeneous (Intrinsic.theory G.odd (noFields h t) r).odd k (liftWords G v).value :=
  Homogeneous.sum _ fun i _ => (word_homogeneous (liftWords G v) i).smul _

variable {P : Parameters R} {g : G.SpaceAt P (h+r+(t+s))} (B : Presentation G P (h+r+(t+s)) g)
  (hc : 0 < r+s) (v : Operator.Words (labels G.odd h t r).odd h (h+t) C)
  (hE : Homogeneous (labels G.odd h t r).odd (h+t) v.value)
  {y : R} (hy : y ∈ P.ideal) (hy' : P.parity y = y) (χ : Orientation)

/-- **The sum over the graphs for a defect without fields of its own** is the image of the mixed
part of the vector field for an empty set of defect fields. -/
theorem etaOf_drop : etaOf B (wordPresentation (labels G.odd h t r) P v hE hy hy') χ hc =
    (dropClass G).rTensor R (mixedEta B
      (wordPresentation _ P (liftWords G v) (liftWords_homogeneous G v) hy hy') χ hc) := by
  let Y := wordPresentation (labels G.odd h t r) P v hE hy hy'
  let Y' := wordPresentation _ P (liftWords G v) (liftWords_homogeneous G v) hy hy'
  rw [etaOf, mixedEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Intrinsic.etaOrder, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  by_cases hd : (marked e).Nonempty
  · refine (dite_eq_left hd).trans ?_
    by_cases hu : (marked e)ᶜ.Nonempty
    · refine Eq.trans ?_ (congrArg _ (dite_eq_left ⟨hd, hu⟩)).symm
      let x := Sum.elim B.word (liftWord ∘ Y.word) ∘ e
      have key (X : Fin (k+2) → JetWord (ι ⊕ Empty) (h+r)) (hX : X = bulkWord Empty ∘ x) :
          ∑ p, χ (marked e) (graph p) ∅ • etaTerm (marked e) hd hc G P.hbar x
              (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p =
            (dropClass G).rTensor R (∑ p, Intrinsic.etaTerm (marked e) hd hu hc G (noFields h t) χ
              P.hbar X (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p) := by
        subst hX
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [etaTerm_drop G hd hu hc]
        exact (congrArg ((dropClass G).rTensor R) (etaTerm_pair G (noFields h t) (marked e) hd hu hc
          χ P.hbar (bulkWord Empty ∘ x) _ _ p)).symm
      refine key (Sum.elim (bulkWord Empty ∘ B.word) (Intrinsic.defectWord ∘ Y'.word) ∘ e)
        (funext fun i => ?_)
      change Sum.elim _ _ (e i) = bulkWord Empty (Sum.elim _ _ (e i))
      rcases e i with j | j <;> rfl
    · refine Eq.trans ?_ ((congrArg _ (dite_eq_right fun h => hu h.2)).trans (map_zero _)).symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : (graph p).Connected
      · rw [etaTerm_tight G _ hd _ _ _ _ p hc (not_tight_full hp hd hu (by omega) hc), smul_zero]
      · rw [show etaTerm (marked e) hd hc G P.hbar _ _ _ p = 0 from
          dite_eq_right fun h => hp h.1, smul_zero]
  · exact (dite_eq_right hd).trans
      ((congrArg _ (dite_eq_right fun h => hd h.1)).trans (map_zero _)).symm

end Lift

section Main

variable [Fintype ι] {F : Alg G.odd (h+r)} {E : Alg (labels G.odd h t r).odd h}

/-- Densities `F` in the bulk and `E` on the defect for which only single edges join the defect to
the bulk. A nonzero pairing of bulk fields is between a field of type `b` and a field which is not
of type `b`. The words of `F` have at most one letter of type `b`, and the words of `E` contain no
restriction of a field of type `b`. -/
structure Charged (F : Alg G.odd (h+r)) (E : Alg (labels G.odd h t r).odd h) (b : ι → Prop) :
    Prop where
  ends : ∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j)
  bulk : F ∈ wordSpan G.odd fun n a => ∀ i j : Fin n, b (a i) → b (a j) → i = j
  defect : E ∈ wordSpan (labels G.odd h t r).odd fun n a => ∀ i : Fin n, ¬b (a i).1

/-- **The vector field on a defect without fields of its own when the mixed graphs are single
edges.** The couplings are `F ⊗ x` in the bulk and `E ⊗ y` on the defect, which can be a point. The
vector field is the class of the charge `{F, E}`, with the sign `(-1)^d`, where `d` is the dimension
of the bulk. -/
theorem defectEta_tree (P : Parameters R) (hG : G.fields.Compatible) (hc : 0 < r+s)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (labels G.odd h t r).odd (h+t) E)
    (hm : 2 ≤ s ∨ ∃ b, Charged G F E b)
    {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y) :
    (defectEta hc (G.coupling P hF hx hx') ((labels G.odd h t r).coupling P hE hy hy')).val =
      (-1 : ℂ) ^ (h+r+(t+s)) •
        (labels G.odd h t r).localClass (bulkCharge G hc hF E) ⊗ₜ[ℂ] (x * y) := by
  have key {C : (n : ℕ) → (Fin n → ι) → Prop} {C' : (n : ℕ) → (Fin n → Jet ι r) → Prop}
      (w : Operator.Words G.odd (h+r) (h+r+(t+s)) C) (hw : w.value = F)
      (v : Operator.Words (labels G.odd h t r).odd h (h+t) C') (hv : v.value = E)
      (hS : ∀ hF, SingleEdges (wordPresentation G P w hF hx hx')
        (wordPresentation _ P (liftWords G v) (liftWords_homogeneous G v) hy hy') hc) :
      (defectEta hc (G.coupling P hF hx hx') ((labels G.odd h t r).coupling P hE hy hy')).val =
      (-1 : ℂ) ^ (h+r+(t+s)) •
        (labels G.odd h t r).localClass (bulkCharge G hc hF E) ⊗ₜ[ℂ] (x * y) := by
    subst hw hv
    rw [defectEta_eq (wordPresentation G P w hF hx hx')
      (wordPresentation (labels G.odd h t r) P v hE hy hy') hG hc]
    have h1 := congrArg ((dropClass G).rTensor R) (mixedEta_charge G (noFields h t) hc P w
      (liftWords G v) hF (liftWords_homogeneous G v) hx hx' hy hy' hG (hS hF))
    rw [map_smul, map_smul, LinearMap.rTensor_tmul, dropClass_local, dropFields_charge,
      dropFields_value, ← etaOf_drop G _ hc v hE hy hy'] at h1
    exact h1
  rcases hm with hs | ⟨b, hb⟩
  · obtain ⟨w, hw⟩ := exists_words G.odd (mem_wordSpan G.odd F) hF
    obtain ⟨v, hv⟩ := exists_words _ (mem_wordSpan (labels G.odd h t r).odd E) hE
    exact key w hw v hv fun _ => Intrinsic.singleEdges_two _ _ hc hs
  · obtain ⟨w, hw⟩ := exists_words G.odd hb.bulk hF
    obtain ⟨v, hv⟩ := exists_words _ hb.defect hE
    exact key w hw v hv fun _ => Intrinsic.singleEdges_charged _ _ hc b hb.ends
      (fun i a a' => w.good i.val a a') fun j a c hc => Sum.inl.inj hc ▸ v.good j.val a

end Main

end HTProof.Pairing.Defect.Oriented
end
