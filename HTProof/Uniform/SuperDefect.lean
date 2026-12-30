module

public import HTProof.Uniform.DefectExpansion
public import HTProof.Uniform.SuperEta

/-!
# Supermatrices in the bulk and on a defect

Layer F, for statement M7 of `SPEC.md`, section 8, with one defect. The fields of the bulk and those of the defect are
divided into blocks, whose types are in the same set `B` with the map `ρ : B → C`. The letters on the defect are the
fields of the bulk with their normal derivatives, and the fields of the defect. A block of a normal derivative of `φ_i`
is the normal derivative of a block of `φ_i` (`SuperNames.defect`), and the pairing on the defect is that of the
supertrace (`SuperNames.defect_respects`). In a graph with vertices of both kinds all words are written in the letters
of the bulk and of the defect together (`SuperNames.joint`).

By `defectTerm_super` the terms of one matching for the words in the blocks, summed over the types of all indices, are
the image under `S` of the term of the matching. Hence the same holds for the sum over the graphs
(`TraceFamily.defectEta_super`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (wholeSign)
open Strings.Lines (Typed)
open scoped Classical

variable {ι κ C B R : Type} [Ring R] [Algebra ℂ R] {h t r s n k : ℕ} {q : Types ι C} {q' : Types κ C} {ρ : B → C}
  {ϖ : B → Bool}

/-! ## The blocks of the letters -/

section Names

variable (ϖ) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- **The names of the blocks of both kinds** in graphs with vertices in the bulk and on the defect. -/
def SuperNames.joint : SuperNames (q.sum q') ρ ϖ (Sum.elim G.odd A.odd)
    (Sum.elim (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ).odd) ((superTypes q ρ).sum (superTypes q' ρ)) where
  name := splitEntry
  odd_eq := by rintro ⟨⟨i | i, p, p'⟩, h⟩ <;> rfl
  src_eq := by rintro ⟨⟨i | i, p, p'⟩, h⟩ <;> rfl
  tgt_eq := by rintro ⟨⟨i | i, p, p'⟩, h⟩ <;> rfl

/-- **The names of the blocks on the defect**: the theory on the defect for the blocks contains the blocks of the
letters on the defect. -/
def SuperNames.defect : SuperNames (defectTypes q q' r) ρ ϖ (theory G.odd A r).odd
    (theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r).odd
      (defectTypes (superTypes q ρ) (superTypes q' ρ) r) where
  name := labelEntry
  odd_eq := by rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ <;> rfl
  src_eq := by rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ <;> rfl
  tgt_eq := by rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ <;> rfl

/-- The pairing on the defect is that of the supertrace of a product of two matrices. The fields of the bulk are not
paired. -/
theorem SuperNames.defect_respects :
    (SuperNames.defect (q := q) (q' := q') (ρ := ρ) (r := r) ϖ G A).Respects
      (F := theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r) := by
  have h0 (b : Prop) [Decidable b] (z : ℂ) : (0 : ℂ) = if b then z * 0 else 0 := by rw [mul_zero, ite_self]
  rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ ⟨⟨⟨j, b'⟩ | j, r, r'⟩, h'⟩
  exacts [h0 _ _, h0 _ _, h0 _ _, rfl]

variable {G A}

/-- **The pairing of the blocks of both kinds** is that of the supertrace. -/
theorem jointPair_super (b : Prop) (y z : Entry (q.sum q') ρ) :
    jointPair (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) b (splitEntry y) (splitEntry z) =
      if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then
        blockSign ϖ (Sum.elim G.odd A.odd) y z * jointPair G A b y.1.1 z.1.1 else 0 := by
  have h0 (b : Prop) [Decidable b] (z : ℂ) : (0 : ℂ) = if b then z * 0 else 0 := by rw [mul_zero, ite_self]
  obtain ⟨⟨i | i, p, p'⟩, h⟩ := y <;> obtain ⟨⟨j | j, r, r'⟩, h'⟩ := z
  · rfl
  · exact h0 _ _
  · exact h0 _ _
  · by_cases hb : b
    · change (if b then _ else 0) = if _ then _ * (if b then A.pair i j else 0) else 0
      rw [ite_eq_left hb, ite_eq_left hb]
      rfl
    · change (if b then _ else 0) = if _ then _ * (if b then A.pair i j else 0) else 0
      rw [ite_eq_right hb, ite_eq_right hb]
      exact h0 _ _

end Names

/-! ## The words -/

section Words

/-- Two products of closed words are equal if they have the same letters and the same order of the letters. -/
theorem TraceWord.eq_of_word {ι A : Type} {q : Types ι A} {H : ℕ} {X Y : TraceWord q H}
    (h : X.toJetWord = Y.toJetWord) (h' : HEq X.next Y.next) : X = Y := by
  obtain ⟨W, π, hπ⟩ := X
  obtain ⟨W', π', hπ'⟩ := Y
  cases h
  cases h'
  rfl

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- The words in the blocks, for a product of words on the defect. -/
theorem defectTrace_super (X : TraceWord (defectTypes q q' r) h)
    (p : Typed ρ ((q.sum q').src ∘ (defectTrace X).label)) :
    defectTrace (X.super (SuperNames.defect ϖ G A) (defectIndices X p)) =
      (defectTrace X).super (SuperNames.joint ϖ G A) p :=
  TraceWord.eq_of_word (defectTrace_entry (G := G) (A := A) X p) HEq.rfl

/-- The sign of the supertraces for a product of words on the defect. -/
theorem defectTrace_sign (X : TraceWord (defectTypes q q' r) h) (p : Typed ρ ((q.sum q').src ∘ (defectTrace X).label)) :
    traceSign ϖ (theory G.odd A r).odd X.next (entries X.closed (defectIndices X p)) =
      traceSign ϖ (Sum.elim G.odd A.odd) (defectTrace X).next (entries (defectTrace X).closed p) := by
  refine congrArg (fun y => superSign y (fun s => parityBit (ϖ (p.1 s))) X.next) (funext fun s => ?_)
  change parityBit ((theory G.odd A r).odd (X.label s)) = parityBit (Sum.elim G.odd A.odd (asJet (X.label s)).1)
  rcases X.label s with ⟨i, b⟩ | i <;> rfl

variable [Fintype B] (ϖ) (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))

/-- The words in the blocks for both families together: a product of words with a choice of the types of the indices is
a product of words of the bulk or on the defect with a choice of these types. -/
def superIndex : ((jointTraces f f').super (SuperNames.joint (ρ := ρ) ϖ G A)).Index ≃
    (f.super (SuperNames.self (r := ρ) ϖ G)).Index ⊕ (f'.super (SuperNames.defect (ρ := ρ) ϖ G A)).Index where
  toFun
    | ⟨.inl i, p⟩ => .inl ⟨i, p⟩
    | ⟨.inr i, p⟩ => .inr ⟨i, defectIndices (f'.word i) p⟩
  invFun
    | .inl ⟨i, p⟩ => ⟨.inl i, p⟩
    | .inr ⟨i, p⟩ => ⟨.inr i, (defectIndices (f'.word i)).symm p⟩
  left_inv := by
    rintro ⟨i | i, p⟩
    · rfl
    · exact congrArg (Sigma.mk (Sum.inr i)) ((defectIndices (f'.word i)).symm_apply_apply p)
  right_inv := by
    rintro (⟨i, p⟩ | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) ((defectIndices (f'.word i)).apply_symm_apply p))

/-- The family of the words of both kinds in the blocks. -/
theorem superFamily_index (x : ((jointTraces f f').super (SuperNames.joint (ρ := ρ) ϖ G A)).Index) :
    let y := jointTraces (f.super (SuperNames.self (r := ρ) ϖ G)) (f'.super (SuperNames.defect (ρ := ρ) ϖ G A))
    let z := (jointTraces f f').super (SuperNames.joint (ρ := ρ) ϖ G A)
    y.word (superIndex ϖ G A f f' x) = z.word x ∧ y.parity (superIndex ϖ G A f f' x) = z.parity x ∧
      y.coeff (superIndex ϖ G A f f' x) = z.coeff x := by
  obtain ⟨i | i, p⟩ := x
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨defectTrace_super G A (f'.word i) p, rfl, congrArg (· • _) (defectTrace_sign G A (f'.word i) p)⟩

theorem superIndex_kind (x : ((jointTraces f f').super (SuperNames.joint (ρ := ρ) ϖ G A)).Index) :
    (superIndex ϖ G A f f' x).isRight = x.1.isRight := by
  obtain ⟨i | i, p⟩ := x <;> rfl

end Words

/-! ## Words on the defect from polynomials in the derivatives -/

section Operator

variable [Fintype B] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- **The supertraces of the words of a polynomial in the derivatives of the letters.** -/
theorem superClass_traceOperator {x : Fin k → ι ⊕ κ} {π : Perm (Fin k)} (hk : 0 < k) (hπ : (q.sum q').Closed x π)
    (Q : Graph.Defect.Momenta k h r) :
    superClass h (SuperNames.defect (q := q) (q' := q') (ρ := ρ) ϖ G A) (traceOperator A x π hk G.odd Q) =
      traceSum x π fun y : Fin k → Entry (q.sum q') ρ => traceSign ϖ (Sum.elim G.odd A.odd) π y •
        traceOperator (A.supermatrices q' ρ ϖ) (splitEntry ∘ y) π hk (G.supermatrices q ρ ϖ).odd Q := by
  let e := SuperNames.defect (q := q) (q' := q') (ρ := ρ) (r := r) ϖ G A
  let F := theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, hQ, hQ']
    simp only [map_add, smul_add]
    exact Finset.sum_add_distrib.symm
  | monomial d z =>
    have h0 : MvPolynomial.monomial d z = z • (MvPolynomial.monomial d (1 : ℂ) : Graph.Defect.Momenta k h r) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    let Ψ (y : Fin k → Entry (q.sum q') ρ) : Classes F.odd h := traceSign ϖ (Sum.elim G.odd A.odd) π y •
      traceOperator (A.supermatrices q' ρ ϖ) (splitEntry ∘ y) π hk (G.supermatrices q ρ ϖ).odd
        (MvPolynomial.monomial d 1)
    have h8 (y : Fin k → Entry (q.sum q') ρ) : traceSign ϖ (Sum.elim G.odd A.odd) π y • traceOperator
        (A.supermatrices q' ρ ϖ) (splitEntry ∘ y) π hk (G.supermatrices q ρ ϖ).odd (MvPolynomial.monomial d z) =
          z • Ψ y := by
      rw [h0, map_smul, smul_comm]
    have h9 : traceSum x π (fun y => traceSign ϖ (Sum.elim G.odd A.odd) π y • traceOperator (A.supermatrices q' ρ ϖ)
        (splitEntry ∘ y) π hk (G.supermatrices q ρ ϖ).odd (MvPolynomial.monomial d z)) = z • traceSum x π Ψ :=
      Eq.trans (Finset.sum_congr rfl fun p _ => h8 _) Finset.smul_sum.symm
    refine Eq.trans ?_ h9.symm
    rw [h0, map_smul, map_smul, traceOperator_monomial]
    refine congrArg (z • ·) ?_
    -- the letters with normal derivatives
    have h1 (y : Fin k → Entry (q.sum q') ρ) (hy : ∀ i, (y i).1.1 = x i) :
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
      refine (superClass_trace e hk h2 _).trans (traceSum_congr (Φ₂ := Ψ)
        (fun s => project_types ((packed x hk d).label s)) fun p h₁ h₂ => ?_)
      dsimp only [Ψ]
      rw [traceOperator_monomial]
      refine Eq.trans ?_ (congrArg (_ • ·) (ite_eq_left ((h1 (fun s => ⟨(x s, p s, p (π s)), h₂ s⟩)
        fun _ => rfl).mpr hv)).symm)
      refine congrArg₂ (· • ·) ?_ (congrArg (fun a => traceClass F.odd h a π (jetClass k h (tensorJets
        (packed x hk d).jet))) (funext fun i =>
          labelEntry_project (x i) (normalIndex d i) (p i) (p (π i)) (h₁ i) (h₂ i)))
      refine congrArg (fun y => superSign y (fun s => parityBit (ϖ (p s))) π) (funext fun s => ?_)
      change parityBit ((theory G.odd A r).odd (project (x s, normalIndex d s))) =
        parityBit (Sum.elim G.odd A.odd (x s))
      rcases x s with i | i <;> rfl
    · rw [ite_eq_right hv, map_zero]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      dsimp only [Ψ]
      rw [traceOperator_monomial]
      exact smul_eq_zero_of_right _ (ite_eq_right ((h1 (fun s => ⟨(x s, p.1 s, p.1 (π s)), p.2 s⟩)
        fun _ => rfl).not.mpr hv))

end Operator

/-! ## One matching -/

section Term

variable [Fintype B] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} (hq : Opposite q G) (hq' : Opposite q' A)
  (D : Finset (Fin (n + 1))) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ)
  (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists x)))
include hq hq'

/-- **M7 for one matching with vertices of both kinds.** The contributions of a matching for the words in the blocks,
with the signs of the supertraces, summed over the types of all indices, are the image under `S` of the contribution of
the matching. -/
theorem defectTerm_super : ∑ y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label), defectTerm (G.supermatrices q ρ ϖ)
    (A.supermatrices q' ρ ϖ) D (fun v => (x v).super (SuperNames.joint ϖ G A) (y v)) u (fun v =>
      traceSign ϖ (Sum.elim G.odd A.odd) (x v).next (entries (x v).closed (y v)) • superCoeff R ρ ϖ (c v)) p =
        superMap R (SuperNames.defect ϖ G A) (defectTerm G A D x u c p) := by
  let a := labels (lists x)
  let w := owner (lists x)
  let nx := nextAll x
  let G' := G.supermatrices q ρ ϖ
  let A' := A.supermatrices q' ρ ϖ
  let F := theory G'.odd A' r
  let e := SuperNames.joint (q := q) (q' := q') (ρ := ρ) ϖ G A
  let e' := SuperNames.defect (q := q) (q' := q') (ρ := ρ) ϖ G A
  let Q := contraction D (freeOwner p) (graph p) t s (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  let V := superCoeff R ρ ϖ (collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ)
  let Laman (E : Finset (Fin p.val.card)) : Prop := (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧
    Dᶜ.Nonempty ∧ Graph.Defect.Intrinsic.Laman D (graph p) E h t r s
  -- the contribution for given letters
  let term (b : Fin (JetWord.size (lists x)) → Entry q ρ ⊕ Entry q' ρ) (v : Coeff B R) :
      Classes F.odd h ⊗[ℂ] Coeff B R :=
    if hp : Laman (colors D w b p) then
      (masterOrientation h t r s D (graph p) (colors D w b p) * wholeSign D h t r s *
        wickFactor (oddPlaces (Sum.elim G'.odd A'.odd) b) (Pairing.Defect.Intrinsic.pair G' A' D w b) p) •
        (traceOperator A' (b ∘ freeLabel p) (newWords p nx) hp.2.1 G'.odd Q ⊗ₜ[ℂ]
          (surface p nx ((superTypes q ρ).sum (superTypes q' ρ)) b R * v))
    else 0
  have h1 (y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label)) : defectTerm G' A' D (fun v => (x v).super e (y v)) u
      (fun v => traceSign ϖ (Sum.elim G.odd A.odd) (x v).next (entries (x v).closed (y v)) • superCoeff R ρ ϖ (c v)) p =
        term (splitEntry ∘ entries (closed_nextAll x) (joinIndices x y))
          ((∏ v, traceSign ϖ (Sum.elim G.odd A.odd) (x v).next (entries (x v).closed (y v))) • V) := by
    refine Eq.trans (b := term (labels (lists fun v => (x v).super e (y v))) _) rfl (congrArg₂ term
      (labels_super e x y) ?_)
    refine (collect_super e x y u _).trans ((collect_scalars _ _ _ _).trans ?_)
    exact congrArg (_ • ·) (collect_map _ _ _ _ _).symm
  have hE (y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label)) :
      colors D w (splitEntry ∘ entries (closed_nextAll x) (joinIndices x y)) p = colors D w a p :=
    colors_entries D w (closed_nextAll x) (joinIndices x y) p
  by_cases hp : Laman (colors D w a p)
  swap
  · rw [show defectTerm G A D x u c p = 0 from dite_eq_right hp, map_zero]
    refine Finset.sum_eq_zero fun y _ => (h1 y).trans (dite_eq_right ?_)
    rw [hE y]
    exact hp
  let z₀ : ℂ := masterOrientation h t r s D (graph p) (colors D w a p) * wholeSign D h t r s
  -- the contribution for the remaining blocks and the polynomial of the surface
  let Φ (z : Fin (unused p).card → Entry (q.sum q') ρ) :
      MvPolynomial (Option B) ℂ →ₗ[ℂ] Classes F.odd h ⊗[ℂ] Coeff B R :=
    z₀ • (TensorProduct.mk ℂ _ _ (traceOperator A' (splitEntry ∘ z) (newWords p nx) hp.2.1 G'.odd Q)).comp
      ((LinearMap.mulRight ℂ V).comp ((TensorProduct.mk ℂ _ R).flip 1))
  have h2 (y : ∀ v, Typed ρ ((q.sum q').src ∘ (x v).label)) (z : ℂ) :
      term (splitEntry ∘ entries (closed_nextAll x) (joinIndices x y)) (z • V) =
        z • (signs (oddPlaces (blockOdd ϖ (Sum.elim G.odd A.odd)) (entries (closed_nextAll x) (joinIndices x y)))
            (grouped w) (grouped (rankOf p)) * ∏ d ∈ p.val, jointPair G' A' (internal w D d)
              (splitEntry (entries (closed_nextAll x) (joinIndices x y) (ofLex d).1))
                (splitEntry (entries (closed_nextAll x) (joinIndices x y) (ofLex d).2))) •
          Φ (entries (closed_nextAll x) (joinIndices x y) ∘ freeLabel p) (surfacePolynomial p nx
            (superTypes (q.sum q') ρ) (entries (closed_nextAll x) (joinIndices x y))) := by
    let b := entries (closed_nextAll x) (joinIndices x y)
    have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G' A' D w (splitEntry ∘ b) d =
        ∏ d ∈ p.val, jointPair G' A' (internal w D d) (splitEntry (b (ofLex d).1)) (splitEntry (b (ofLex d).2)) :=
      Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
    have h4 : oddPlaces (Sum.elim G'.odd A'.odd) (splitEntry ∘ b) = oddPlaces (blockOdd ϖ (Sum.elim G.odd A.odd)) b :=
      Finset.filter_congr fun s _ => iff_of_eq (congrArg (· = true) (e.odd_eq (b s)))
    have h5 : surface p nx ((superTypes q ρ).sum (superTypes q' ρ)) (splitEntry ∘ b) R =
        surfacePolynomial p nx (superTypes (q.sum q') ρ) b ⊗ₜ[ℂ] 1 := surface_super e p nx b
    dsimp only [term]
    simp only [hE]
    rw [dite_eq_left hp, wickFactor, h3, h4, h5, mul_smul_comm, tmul_smul, smul_comm]
    refine congrArg (z • ·) ?_
    rw [mul_comm z₀, mul_smul]
    rfl
  refine (Finset.sum_congr rfl fun y _ => (h1 y).trans (h2 y _)).trans ((sum_blocks x p
    (fun d => jointPair G A (internal w D d)) (fun d y z => jointPair G' A' (internal w D d) (splitEntry y)
      (splitEntry z)) (fun d => jointPair_super ϖ _) (fun d => opposite_jointPair hq hq' _) Φ).trans ?_)
  have h3 : ∏ d ∈ p.val, Pairing.Defect.Intrinsic.pair G A D w a d =
      ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => pair_eq D w _ (p.prop.ordered d hd).ne
  let X : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
    traceOperator A (a ∘ freeLabel p) (newWords p nx) hp.2.1 G.odd Q ⊗ₜ[ℂ]
      (tupleSurface x p R * collect (degree (Sum.elim G.odd A.odd) ∘ lists x) u c Finset.univ)
  have h5 : superMap R e' (defectTerm G A D x u c p) =
      (signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w) (grouped (rankOf p)) *
        ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2)) •
          z₀ • superMap R e' X := by
    rw [show defectTerm G A D x u c p = (z₀ * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (Pairing.Defect.Intrinsic.pair G A D w a) p) • X from dite_eq_left hp, map_smul, wickFactor, h3, smul_smul,
        mul_comm z₀]
  refine Eq.trans ?_ h5.symm
  by_cases hz : ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2) = 0
  · have h4 : signs (oddPlaces (Sum.elim G.odd A.odd) a) (grouped w) (grouped (rankOf p)) *
      ∏ d ∈ p.val, jointPair G A (internal w D d) (a (ofLex d).1) (a (ofLex d).2) = 0 := by rw [hz, mul_zero]
    exact (congrArg (· • _) h4).trans ((zero_smul ℂ _).trans ((congrArg (· • _) h4).trans (zero_smul ℂ _)).symm)
  refine congrArg (_ • ·) ?_
  have hc := closed_newWords (closed_nextAll x) fun d hd =>
    opposite_jointPair hq hq' _ _ _ (Finset.prod_ne_zero_iff.mp hz d hd)
  have h4 : superCoeff R ρ ϖ (tupleSurface x p R) =
      superVariables ρ ϖ (surfacePolynomial p nx (q.sum q') a) ⊗ₜ[ℂ] 1 := superCoeff_tmul _ _ _ _
  dsimp only [X]
  rw [superMap, TensorProduct.map_tmul, superClass_traceOperator G A hp.2.1 hc, AlgHom.toLinearMap_apply, map_mul, h4,
    traceSum, traceSum, sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← smul_tmul', smul_comm]
  rfl

end Term

/-! ## Families of words -/

section Family

variable [Fintype B] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} (hq : Opposite q G) (hq' : Opposite q' A)
  (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (N : ℕ)

/-- A sum over the tuples of words of both kinds in the blocks, as a sum over the tuples of products of words and over
the types of the indices. -/
theorem sum_superIndex {M : Type*} [AddCommMonoid M] (Θ : (Fin n → (f.super (SuperNames.self (r := ρ) ϖ G)).Index ⊕
      (f'.super (SuperNames.defect (ρ := ρ) ϖ G A)).Index) → M) :
    ∑ e, Θ e = ∑ u : Fin n → f.Index ⊕ f'.Index,
      ∑ y : ∀ v, Typed ρ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label),
        Θ fun v => superIndex ϖ G A f f' ⟨u v, y v⟩ := by
  refine ((Equiv.arrowCongr (Equiv.refl (Fin n)) (superIndex (ρ := ρ) ϖ G A f f')).sum_comp Θ).symm.trans ?_
  exact sum_tuples (S := fun i => Typed ρ ((q.sum q').src ∘ ((jointTraces f f').word i).label)) fun e =>
    Θ fun v => superIndex ϖ G A f f' (e v)

/-- The data of a tuple of words in the blocks. -/
theorem superTuple_congr {M : Type*} (Θ : Finset (Fin n) →
      (Fin n → TraceWord ((superTypes q ρ).sum (superTypes q' ρ)) (h+r)) → (Fin n → ℕ) → (Fin n → Coeff B R) → M)
    (u : Fin n → f.Index ⊕ f'.Index)
    (y : ∀ v, Typed ρ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label)) :
    let j := jointTraces (f.super (SuperNames.self (r := ρ) ϖ G)) (f'.super (SuperNames.defect (ρ := ρ) ϖ G A))
    let v (i : Fin n) := superIndex ϖ G A f f' ⟨u i, y i⟩
    Θ (marked v) (j.word ∘ v) (j.parity ∘ v) (j.coeff ∘ v) =
      Θ (marked u) (fun i => ((jointTraces f f').word (u i)).super (SuperNames.joint ϖ G A) (y i))
        ((jointTraces f f').parity ∘ u) fun i => traceSign ϖ (Sum.elim G.odd A.odd)
          ((jointTraces f f').word (u i)).next (entries ((jointTraces f f').word (u i)).closed (y i)) •
            superCoeff R ρ ϖ ((jointTraces f f').coeff (u i)) := by
  have h1 (i : Fin n) := superFamily_index ϖ G A f f' ⟨u i, y i⟩
  have h2 : marked (fun i => superIndex ϖ G A f f' ⟨u i, y i⟩) = marked u :=
    Finset.filter_congr fun i _ => iff_of_eq (congrArg (· = true) (superIndex_kind ϖ G A f f' ⟨u i, y i⟩))
  have h3 {D D' : Finset (Fin n)} {X X' : Fin n → TraceWord ((superTypes q ρ).sum (superTypes q' ρ)) (h+r)}
      {a a' : Fin n → ℕ} {c c' : Fin n → Coeff B R} (hD : D = D') (hX : X = X') (ha : a = a') (hc : c = c') :
      Θ D X a c = Θ D' X' a' c' := by rw [hD, hX, ha, hc]
  exact h3 h2 (funext fun i => (h1 i).1) (funext fun i => (h1 i).2.1) (funext fun i => (h1 i).2.2)

include hq hq'

/-- **M7 for the sum over the graphs with vertices of both kinds.** -/
theorem TraceFamily.mixedEta_super : (f.super (SuperNames.self ϖ G)).mixedEta (G.supermatrices q ρ ϖ)
    (A.supermatrices q' ρ ϖ) (f'.super (SuperNames.defect ϖ G A)) N =
      superMap R (SuperNames.defect ϖ G A) (f.mixedEta G A f' N) := by
  rw [TraceFamily.mixedEta, TraceFamily.mixedEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, sum_superIndex]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  refine (Finset.sum_congr rfl fun y _ => superTuple_congr f f' (fun D x a c => ∑ p, defectTerm (G.supermatrices q ρ ϖ)
    (A.supermatrices q' ρ ϖ) D x a c p) u y).trans ?_
  let term (y : ∀ v, Typed ρ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label))
      (p : Matching (owner (lists ((jointTraces f f').word ∘ u)))) :=
    defectTerm (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) (marked u)
      (fun v => ((jointTraces f f').word (u v)).super (SuperNames.joint ϖ G A) (y v)) ((jointTraces f f').parity ∘ u)
        (fun v => traceSign ϖ (Sum.elim G.odd A.odd) ((jointTraces f f').word (u v)).next
          (entries ((jointTraces f f').word (u v)).closed (y v)) • superCoeff R ρ ϖ ((jointTraces f f').coeff (u v))) p
  refine Eq.trans (b := ∑ y, ∑ p, term y p) rfl (Finset.sum_comm.trans ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => defectTerm_super hq hq' (marked u) ((jointTraces f f').word ∘ u)
    ((jointTraces f f').parity ∘ u) ((jointTraces f f').coeff ∘ u) p

/-- **M7 for families of words of the bulk and of the defect.** The vector field on the coupling of the defect for the
words in the blocks is the image under `S` of the vector field. -/
theorem TraceFamily.defectEta_super : (f.super (SuperNames.self ϖ G)).defectEta (G.supermatrices q ρ ϖ)
    (A.supermatrices q' ρ ϖ) (f'.super (SuperNames.defect ϖ G A)) N =
      superMap R (SuperNames.defect ϖ G A) (f.defectEta G A f' N) := by
  rw [TraceFamily.defectEta, TraceFamily.defectEta, map_add, map_smul, TraceFamily.mixedEta_super hq hq']
  exact congrArg (· + _) (TraceFamily.eta_super _ (SuperNames.defect_respects ϖ G A) (opposite_theory hq') _ f' N)

omit hq hq' in
/-- The bound for the number of vertices is the same for the words in the blocks. -/
theorem TraceFamily.vertexBound_super (P : Parameters R) :
    (f.super (SuperNames.self (r := ρ) ϖ G)).vertexBound P ≤ f.vertexBound P := by
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ 1)) 2
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => (f.word i).len) (Finset.mem_univ i.1)

end Family

end HTProof.Uniform
end
