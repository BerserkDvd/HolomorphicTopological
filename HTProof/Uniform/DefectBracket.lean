module

public import HTProof.Fields.IntrinsicWickExistence
public import HTProof.Fields.ListedWeight
public import HTProof.Uniform.DefectFields

/-!
# Graphs with vertices in the bulk and on a defect

Layer F, for statements M1 and M6 of `SPEC.md`, section 8. Products of closed words of the bulk and on the defect are
placed at the vertices of a tight graph with vertices of both kinds. The contribution of a matching to the vector field
on the coupling of the defect is `defectTerm`. The signs, the pairings and the integral of the graph are those of the
theory of the fields `φ_i` and `ψ_k` without indices, as in section 7. The remaining letters are in the new words of M1
(`traceOperator`), and the weight of the surface is in the place of the powers of the loop parameter.

By `value_defectTerm` its value is the sum over all indices of the contributions of the matching for the words in the
entries of the matrices.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (wholeSign)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Words on the defect from polynomials in the derivatives -/

section Operator

variable {ι κ C I : Type} {h t r s k : ℕ} {q : Types ι C} {q' : Types κ C} {τ : I → C}

/-- Two sums over indices are equal if the letters have the same types and the functions agree. -/
theorem traceSum_congr {M : Type*} [AddCommMonoid M] {ι₁ ι₂ : Type} {q₁ : Types ι₁ C} {q₂ : Types ι₂ C} [Fintype I]
    {i₁ : Fin k → ι₁} {i₂ : Fin k → ι₂} {π : Perm (Fin k)}
    (h : ∀ s, q₁.src (i₁ s) = q₂.src (i₂ s) ∧ q₁.tgt (i₁ s) = q₂.tgt (i₂ s)) {Φ₁ : (Fin k → Entry q₁ τ) → M}
    {Φ₂ : (Fin k → Entry q₂ τ) → M} (hΦ : ∀ (p : Fin k → I)
      (h₁ : ∀ s, τ (p s) = q₁.src (i₁ s) ∧ τ (p (π s)) = q₁.tgt (i₁ s))
      (h₂ : ∀ s, τ (p s) = q₂.src (i₂ s) ∧ τ (p (π s)) = q₂.tgt (i₂ s)),
        Φ₁ (fun s => ⟨(i₁ s, p s, p (π s)), h₁ s⟩) = Φ₂ fun s => ⟨(i₂ s, p s, p (π s)), h₂ s⟩) :
    traceSum i₁ π Φ₁ = traceSum i₂ π Φ₂ :=
  Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => forall_congr' fun s => by rw [(h s).1, (h s).2]) _ _
    fun p => hΦ p.1 _ _

/-- **A polynomial in the derivatives of the letters `x i` as words on the defect**, along the cycles of the
permutation `π`. A monomial gives the words in the letters with these derivatives, restricted to the defect. It gives
zero if a field of the defect has a normal derivative. This is `letterOperator` for words. -/
def traceOperator (A : PairingData κ h t) (x : Fin k → ι ⊕ κ) (π : Perm (Fin k)) (hk : 0 < k) (odd : ι → Bool) :
    Graph.Defect.Momenta k h r →ₗ[ℂ] Classes (theory odd A r).odd h :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    if ∀ i, asJet (project ((packed x hk d).label i)) = (packed x hk d).label i then
      traceClass (theory odd A r).odd h (project ∘ (packed x hk d).label) π
        (jetClass _ _ (tensorJets (packed x hk d).jet))
    else 0

theorem traceOperator_monomial (A : PairingData κ h t) (x : Fin k → ι ⊕ κ) (π : Perm (Fin k)) (hk : 0 < k)
    (odd : ι → Bool) (d : Fin k × Fin (h + r) →₀ ℕ) : traceOperator A x π hk odd (MvPolynomial.monomial d 1) =
      if ∀ i, asJet (project ((packed x hk d).label i)) = (packed x hk d).label i then
        traceClass (theory odd A r).odd h (project ∘ (packed x hk d).label) π
          (jetClass _ _ (tensorJets (packed x hk d).jet))
      else 0 :=
  Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

/-- The restriction of a letter to the defect has the same types. -/
theorem project_types (j : Jet (ι ⊕ κ) r) : (defectTypes q q' r).src (project j) = (q.sum q').src j.1 ∧
    (defectTypes q q' r).tgt (project j) = (q.sum q').tgt j.1 := by
  rcases j with ⟨i | i, b⟩ <;> exact ⟨rfl, rfl⟩

/-- The restriction of an entry to the defect is the entry of the restricted letter. -/
theorem labelEntry_project (j : ι ⊕ κ) (b : Fin r → ℕ) (a a' : I)
    (h₁ : τ a = (defectTypes q q' r).src (project (j, b)) ∧ τ a' = (defectTypes q q' r).tgt (project (j, b)))
    (h₂ : τ a = (q.sum q').src j ∧ τ a' = (q.sum q').tgt j) :
    labelEntry ⟨(project (j, b), a, a'), h₁⟩ = project (splitEntry ⟨(j, a, a'), h₂⟩, b) := by
  rcases j with i | i <;> rfl

variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype I] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **A linear map of the words of a polynomial.** Let `W` be a linear map whose values on the words along the
permutation `π`, in letters with the same types as the `x s`, are the sums over the indices of the values of `V` on the
interactions of the entries. The same is true for the words of a polynomial in the derivatives. -/
theorem map_traceOperator {M : Type} [AddCommGroup M] [Module ℂ M] {x : Fin k → ι ⊕ κ} {π : Perm (Fin k)} (hk : 0 < k)
    (hπ : (q.sum q').Closed x π) (W : Classes (theory G.odd A r).odd h →ₗ[ℂ] M)
    (V : In (theory (G.matrices q τ).odd (A.matrices q' τ) r).odd h →ₗ[ℂ] M)
    (hW : ∀ i : Fin k → Label ι κ r, (∀ s, (defectTypes q q' r).src (i s) = (q.sum q').src (x s)) →
      (defectTypes q q' r).Closed i π → ∀ K, W (traceClass (theory G.odd A r).odd h i π K) = traceSum i π fun y =>
        V ((theory (G.matrices q τ).odd (A.matrices q' τ) r).realizeClass ((Names.defect G A).name ∘ y) K))
    (Q : Graph.Defect.Momenta k h r) : W (traceOperator A x π hk G.odd Q) = traceSum x π fun y =>
      V (letterOperator (A.matrices q' τ) (splitEntry ∘ y) hk (G.matrices q τ).odd Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, hQ, hQ']
    simp only [map_add]
    exact Finset.sum_add_distrib.symm
  | monomial d z =>
    have h0 : MvPolynomial.monomial d z = z • (MvPolynomial.monomial d (1 : ℂ) : Graph.Defect.Momenta k h r) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    let F := theory (G.matrices q τ).odd (A.matrices q' τ) r
    let Ψ (y : Fin k → Entry (q.sum q') τ) : M :=
      V (projectWord (A.matrices q' τ) (packed (splitEntry ∘ y) hk d) (G.matrices q τ).odd)
    have h8 (y : Fin k → Entry (q.sum q') τ) : V (letterOperator (A.matrices q' τ) (splitEntry ∘ y) hk
        (G.matrices q τ).odd (MvPolynomial.monomial d z)) = z • Ψ y := by
      rw [h0, map_smul, letterOperator_monomial, map_smul]
    have h9 : traceSum x π (fun y => V (letterOperator (A.matrices q' τ) (splitEntry ∘ y) hk (G.matrices q τ).odd
        (MvPolynomial.monomial d z))) = z • traceSum x π Ψ :=
      Eq.trans (Finset.sum_congr rfl fun p _ => h8 _) Finset.smul_sum.symm
    refine Eq.trans ?_ h9.symm
    rw [h0, map_smul, map_smul, traceOperator_monomial]
    refine congrArg (z • ·) ?_
    -- the letters with normal derivatives
    have h1 (y : Fin k → Entry (q.sum q') τ) (hy : ∀ i, (y i).1.1 = x i) :
        (∀ i, asJet (project ((packed (splitEntry ∘ y) hk d).label i)) = (packed (splitEntry ∘ y) hk d).label i) ↔
          ∀ i, asJet (project ((packed x hk d).label i)) = (packed x hk d).label i := by
      refine forall_congr' fun i => ?_
      change asJet (project (splitEntry (y i), normalIndex d i)) = (splitEntry (y i), normalIndex d i) ↔
        asJet (project (x i, normalIndex d i)) = (x i, normalIndex d i)
      rw [← hy i]
      obtain ⟨⟨j | j, p, p'⟩, h⟩ := y i
      · exact iff_of_true rfl rfl
      · constructor <;> intro h' <;>
          exact Prod.ext rfl (show (0 : Fin r → ℕ) = normalIndex d i from congrArg Prod.snd h')
    by_cases hv : ∀ i, asJet (project ((packed x hk d).label i)) = (packed x hk d).label i
    · rw [ite_eq_left hv]
      have h2 : (defectTypes q q' r).Closed (project ∘ (packed x hk d).label) π := fun s =>
        (project_types _).2.trans ((hπ s).trans (project_types ((packed x hk d).label (π s))).1.symm)
      refine (hW _ (fun s => (project_types ((packed x hk d).label s)).1) h2 _).trans (traceSum_congr (Φ₂ := Ψ)
        (fun s => project_types ((packed x hk d).label s)) fun p h₁ h₂ => congrArg V ?_)
      refine Eq.trans ?_ (ite_eq_left ((h1 (fun s => ⟨(x s, p s, p (π s)), h₂ s⟩) fun _ => rfl).mpr hv)).symm
      refine congrArg (fun a => F.realizeClass a (jetClass k h (tensorJets (packed x hk d).jet))) (funext fun i => ?_)
      exact labelEntry_project (x i) (normalIndex d i) (p i) (p (π i)) (h₁ i) (h₂ i)
    · rw [ite_eq_right hv, map_zero]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      exact (congrArg V (ite_eq_right ((h1 (fun s => ⟨(x s, p.1 s, p.1 (π s)), p.2 s⟩) fun _ => rfl).not.mpr hv))).trans
        (map_zero V)

/-- **The value of the words of a polynomial** is the sum over the indices of the interactions of the entries. -/
theorem value_traceOperator (P : Parameters R) {x : Fin k → ι ⊕ κ} {π : Perm (Fin k)} (hk : 0 < k)
    (hπ : (q.sum q').Closed x π) (Q : Graph.Defect.Momenta k h r) (c : Coeff C R) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P
      (traceOperator A x π hk G.odd Q ⊗ₜ[ℂ] c) = traceSum x π fun y =>
        letterOperator (A.matrices q' τ) (splitEntry ∘ y) hk (G.matrices q τ).odd Q ⊗ₜ[ℂ]
          (P.hbar ^ (cycleCount π - 1) * Coeff.value P (sizes τ) c) :=
  map_traceOperator hk hπ ((value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P).comp
    ((TensorProduct.mk ℂ _ (Coeff C R)).flip c)) ((TensorProduct.mk ℂ _ R).flip
      (P.hbar ^ (cycleCount π - 1) * Coeff.value P (sizes τ) c))
        (fun _ _ hi K => value_traceClass _ (Names.defect G A) P hi K c) Q

end Operator

/-! ## Matchings of letters of both kinds -/

section Term

variable {ι κ C I : Type} {h t r s n : ℕ} {q : Types ι C} {q' : Types κ C} {τ : I → C} {R : Type} [Ring R] [Algebra ℂ R]

/-- The pairing of two letters of the bulk or of the defect. The letters of the defect are paired only if `b` holds,
that is, if both are at vertices on the defect. -/
def jointPair (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (b : Prop) : ι ⊕ κ → ι ⊕ κ → ℂ
  | .inl i, .inl j => G.pair i j
  | .inr i, .inr j => if b then A.pair i j else 0
  | _, _ => 0

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

theorem pair_eq {l : ℕ} (D : Finset (Fin (n + 1))) (w : Fin l → Fin (n + 1)) (a : Fin l → ι ⊕ κ) {e : Edge l}
    (he : (ofLex e).1 ≠ (ofLex e).2) : Pairing.Defect.Intrinsic.pair G A D w a e =
      jointPair G A (internal w D e) (a (ofLex e).1) (a (ofLex e).2) := by
  rw [Pairing.Defect.Intrinsic.pair, ite_eq_right he]
  rcases a (ofLex e).1 with i | i <;> rcases a (ofLex e).2 with j | j <;> rfl

theorem jointPair_entries (b : Prop) (y z : Entry (q.sum q') τ) :
    jointPair (G.matrices q τ) (A.matrices q' τ) b (splitEntry y) (splitEntry z) =
      if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then jointPair G A b y.1.1 z.1.1 else 0 := by
  obtain ⟨⟨i | i, p, p'⟩, h⟩ := y <;> obtain ⟨⟨j | j, r, r'⟩, h'⟩ := z
  · rfl
  · exact (ite_self (0 : ℂ)).symm
  · exact (ite_self (0 : ℂ)).symm
  · change (if b then (if p = r' ∧ p' = r then A.pair i j else 0) else 0) =
      if p = r' ∧ p' = r then (if b then A.pair i j else 0) else 0
    split_ifs <;> rfl

theorem opposite_jointPair (hq : Opposite q G) (hq' : Opposite q' A) (b : Prop) (i j : ι ⊕ κ)
    (h : jointPair G A b i j ≠ 0) : (q.sum q').src i = (q.sum q').tgt j ∧ (q.sum q').tgt i = (q.sum q').src j := by
  rcases i with i | i <;> rcases j with j | j
  · exact hq i j h
  · exact (h rfl).elim
  · exact (h rfl).elim
  · refine hq' i j fun h' => h ?_
    change (if b then A.pair i j else 0) = 0
    rw [h', ite_self]

variable (G A)

/-- **The contribution of a matching** to the vector field on the coupling of the defect, for products `x v` of closed
words with the coefficients `c v`, whose parities are `u v`. The vertices in `D` are on the defect. The signs, the
pairings and the contraction with the integral of the graph are as in section 7 of `SPEC.md`. The contribution is zero
unless the graph is connected and tight, there are vertices of both kinds and a letter remains. -/
def defectTerm (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x))) :
    Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
  let a := labels (lists x)
  let Γ := graph p
  let E := colors D (owner (lists x)) a p
  if hp : Γ.Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D Γ E h t r s then
    (masterOrientation h t r s D Γ E * wholeSign D h t r s *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) a) p) •
      (traceOperator A (a ∘ freeLabel p) (newWords p (nextAll x)) hp.2.1 G.odd
        (contraction D (freeOwner p) Γ t s (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))) ⊗ₜ[ℂ]
          (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ))
  else 0

variable {G A}

/-- The odd letters among the entries of the matrices are those of the letters without indices. -/
theorem oddPlaces_name {l : ℕ} {ι ν : Type} {q : Types ι C} {odd : ι → Bool} {o : ν → Bool} (e : Names q τ odd o)
    {i : Fin l → ι} {π : Perm (Fin l)} (h : q.Closed i π) (y : Typed τ (q.src ∘ i)) :
    oddPlaces o (e.name ∘ entries h y) = oddPlaces odd i :=
  Finset.filter_congr fun s _ => by
    rw [Function.comp_apply, e.odd_eq]
    rfl

variable [Fintype I]

/-- **The sum over all indices for one matching** of the contributions of the words in the entries of the matrices, with
arbitrary coefficients `b v`. The signs, the pairings and the integral are those for the words without indices, the
remaining letters are entries of matrices along the new words, and every closed index line gives the number of the
indices of its type. -/
theorem sum_weightTerm (hq : Opposite q G) (hq' : Opposite q' A) (ħ : R) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (b : Fin (n + 1) → R)
    (p : Matching (owner (lists x))) (hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), weightTerm D (G.matrices q τ) (A.matrices q' τ)
      (masterOrientation h t r s) ħ (fun v => (x v).entry (Names.joint G A) (y v)) u b p =
      (masterOrientation h t r s D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) *
        wholeSign D h t r s * wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x)))
          (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x))) p) •
        traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun y =>
          letterOperator (A.matrices q' τ) (splitEntry ∘ y) hp.2.1 (G.matrices q τ).odd
            (contraction D (freeOwner p) (graph p) t s
              (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))) ⊗ₜ[ℂ]
              ((∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) (q.sum q') (labels (lists x)) c)) •
                (ħ ^ loops (n + 1) p.val.card *
                  collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u b Finset.univ)) := by
  let a := labels (lists x)
  let w := owner (lists x)
  let hσ := closed_nextAll x
  let Q := contraction D (freeOwner p) (graph p) t s (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  let f := degree (Sum.elim G.odd A.odd) ∘ lists x
  let o := oddPlaces (Sum.elim G.odd A.odd) a
  let F := theory (G.matrices q τ).odd (A.matrices q' τ) r
  let e : Names (q.sum q') τ (Sum.elim G.odd A.odd) (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) :=
    Names.joint G A
  have hE (y : Typed τ ((q.sum q').src ∘ a)) : colors D w (splitEntry ∘ entries hσ y) p = colors D w a p := by
    have h1 (l : ι ⊕ κ) (b b' : I) (h2) : (splitEntry (q := q) (q' := q') (τ := τ) ⟨(l, b, b'), h2⟩).isRight =
      l.isRight := by
      rcases l with i | i <;> rfl
    refine Finset.filter_congr fun i _ => ?_
    change internal w D (label p i) ∧ (splitEntry _).isRight = true ∧ (splitEntry _).isRight = true ↔ _
    rw [entries, entries, h1, h1]
    rfl
  -- the contribution for given letters
  let L (c : Fin (JetWord.size (lists x)) → Entry q τ ⊕ Entry q' τ) (v : R) :
      Local (G.matrices q τ).odd (A.matrices q' τ) r ⊗[ℂ] R :=
    listedWeight D (G.matrices q τ) (A.matrices q' τ) (masterOrientation h t r s) ħ v (w := w) c (jets (lists x)) p
  have h1 (y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label)) : weightTerm D (G.matrices q τ) (A.matrices q' τ)
      (masterOrientation h t r s) ħ (fun v => (x v).entry e (y v)) u b p =
        L (splitEntry ∘ entries hσ (joinIndices x y)) (collect f u b Finset.univ) :=
    congrArg₂ L (labels_entry x e y) (congrArg (fun f => collect f u b Finset.univ)
      (funext fun v => (x v).degree_entry e (y v)))
  refine (Finset.sum_congr rfl fun y _ => h1 y).trans ?_
  let z : ℂ := masterOrientation h t r s D (graph p) (colors D w a p) * wholeSign D h t r s *
    signs o (grouped w) (grouped (rankOf p))
  let Φ (y : Fin (unused p).card → Entry (q.sum q') τ) : R →ₗ[ℂ] In F.odd h ⊗[ℂ] R := z • TensorProduct.mk ℂ _ R
    (letterOperator (A.matrices q' τ) (splitEntry ∘ y) hp.2.1 (G.matrices q τ).odd Q)
  have h2 (y : Typed τ ((q.sum q').src ∘ a)) (v : R) : L (splitEntry ∘ entries hσ y) v =
      (∏ d ∈ p.val, jointPair (G.matrices q τ) (A.matrices q' τ) (internal w D d)
        (splitEntry (entries hσ y (ofLex d).1)) (splitEntry (entries hσ y (ofLex d).2))) •
          Φ (entries hσ y ∘ freeLabel p) (ħ ^ loops (n + 1) p.val.card * v) := by
    have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair (G.matrices q τ) (A.matrices q' τ) D w
        (splitEntry ∘ entries hσ y) d = ∏ d ∈ p.val, jointPair (G.matrices q τ) (A.matrices q' τ) (internal w D d)
          (splitEntry (entries hσ y (ofLex d).1)) (splitEntry (entries hσ y (ofLex d).2)) :=
      Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
    have h4 : oddPlaces (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (splitEntry ∘ entries hσ y) = o :=
      oddPlaces_name e hσ y
    dsimp only [L]
    unfold listedWeight
    simp only [hE]
    rw [dite_eq_left hp, wickFactor, h3, h4, ← mul_assoc, mul_comm (_ * _) (∏ d ∈ p.val, _), mul_smul]
    rfl
  let Z : R := ħ ^ loops (n + 1) p.val.card * collect f u b Finset.univ
  refine ((Finset.sum_congr rfl fun y _ => h2 (joinIndices x y) _).trans (sum_matching_of x p
    (fun d => jointPair G A (internal w D d)) (fun d y z => jointPair (G.matrices q τ) (A.matrices q' τ)
      (internal w D d) (splitEntry y) (splitEntry z)) (fun d => jointPair_entries _)
        (fun d => opposite_jointPair hq hq' _) Φ Z)).trans ?_
  have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G A D w a d =
      ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
  let Z' : R := (∏ c : ClosedLine p (nextAll x), sizes τ (lineType p (nextAll x) (q.sum q') a c)) • Z
  let Ψ (y : Fin (unused p).card → Entry (q.sum q') τ) : In F.odd h ⊗[ℂ] R :=
    letterOperator (A.matrices q' τ) (splitEntry ∘ y) hp.2.1 (G.matrices q τ).odd Q ⊗ₜ[ℂ] Z'
  have h5 : traceSum (a ∘ freeLabel p) (newWords p (nextAll x)) (fun y => Φ y Z') =
      z • traceSum (a ∘ freeLabel p) (newWords p (nextAll x)) Ψ := traceSum_smul _ _ z Ψ
  have h6 : masterOrientation h t r s D (graph p) (colors D w a p) * wholeSign D h t r s * wickFactor o
      (Pairing.Defect.Intrinsic.pair G A D w a) p =
        (∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2)) * z := by
    rw [wickFactor, h3, ← mul_assoc, mul_comm]
  refine (congrArg (_ • ·) h5).trans ((smul_smul _ _ _).trans ?_)
  exact congrArg (· • traceSum (a ∘ freeLabel p) (newWords p (nextAll x)) Ψ) h6.symm

/-- The contributions of a matching are zero for all indices, if its graph is not connected and tight with vertices of
both kinds or no letter remains. -/
theorem sum_weightTerm_zero (ħ : R) (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r))
    (u : Fin (n + 1) → ℕ) (b : Fin (n + 1) → R) (p : Matching (owner (lists x)))
    (hp : ¬((graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s)) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), weightTerm D (G.matrices q τ) (A.matrices q' τ)
      (masterOrientation h t r s) ħ (fun v => (x v).entry (Names.joint G A) (y v)) u b p = 0 := by
  let e : Names (q.sum q') τ (Sum.elim G.odd A.odd) (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) :=
    Names.joint G A
  refine Finset.sum_eq_zero fun y _ => ?_
  have h1 : weightTerm D (G.matrices q τ) (A.matrices q' τ) (masterOrientation h t r s) ħ
      (fun v => (x v).entry e (y v)) u b p = listedWeight D (G.matrices q τ) (A.matrices q' τ)
        (masterOrientation h t r s) ħ (collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u b Finset.univ)
          (w := owner (lists x)) (splitEntry ∘ entries (closed_nextAll x) (joinIndices x y)) (jets (lists x)) p :=
    congrArg₂ (fun c v => listedWeight D (G.matrices q τ) (A.matrices q' τ) (masterOrientation h t r s) ħ v
      (w := owner (lists x)) c (jets (lists x)) p) (labels_entry x e y)
        (congrArg (fun f => collect f u b Finset.univ) (funext fun v => (x v).degree_entry e (y v)))
  refine h1.trans (dite_eq_right fun h2 => hp ?_)
  have h3 (l : ι ⊕ κ) (b b' : I) (h2) : (splitEntry (q := q) (q' := q') (τ := τ) ⟨(l, b, b'), h2⟩).isRight =
    l.isRight := by
    rcases l with i | i <;> rfl
  have h4 : colors D (owner (lists x)) (splitEntry ∘ entries (closed_nextAll x) (joinIndices x y)) p =
      colors D (owner (lists x)) (labels (lists x)) p := by
    refine Finset.filter_congr fun i _ => ?_
    change internal _ D (label p i) ∧ (splitEntry _).isRight = true ∧ (splitEntry _).isRight = true ↔ _
    rw [entries, entries, h3, h3]
    rfl
  rw [h4] at h2
  exact h2

/-- **The value for one matching.** The sum over all indices of the contributions of a matching for the words in the
entries of the matrices is the value of its contribution for the words without indices. -/
theorem value_defectTerm (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), weightTerm D (G.matrices q τ) (A.matrices q' τ)
      (masterOrientation h t r s) P.hbar (fun v => (x v).entry (Names.joint G A) (y v)) u
        (fun v => P.hbar ^ ((x v).words - 1) * Coeff.value P (sizes τ) (c v)) p =
      value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (defectTerm G A D x u c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s
  swap
  · rw [sum_weightTerm_zero P.hbar D x u _ p hp, show defectTerm G A D x u c p = 0 from dite_eq_right hp, map_zero]
  rw [sum_weightTerm hq hq' P.hbar D x u _ p hp, show defectTerm G A D x u c p = _ from dite_eq_left hp, map_smul]
  by_cases hz : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists x)))
    (Pairing.Defect.Intrinsic.pair G A D (owner (lists x)) (labels (lists x))) p = 0
  · rw [hz, mul_zero, zero_smul, zero_smul]
  have hc := closed_newWords (closed_nextAll x) fun d hd => opposite_jointPair hq hq' _ _ _
    (by rw [← pair_eq D (owner (lists x)) (labels (lists x)) (p.prop.ordered d hd).ne]
        exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) d hd)
  refine congrArg (_ • ·) (Eq.trans ?_ (value_traceOperator P hp.2.1 hc _ _).symm)
  refine congrArg (traceSum _ _) (funext fun y => congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  exact weight_matching x p hp.1 hp.2.1 P _ u c

end Term

end HTProof.Uniform
end
