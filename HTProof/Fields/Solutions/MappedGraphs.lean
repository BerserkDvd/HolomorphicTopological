module

public import HTProof.Fields.ListedWeight
public import HTProof.Fields.Solutions.FieldMap
public import HTProof.Fields.Solutions.MappedBrackets

/-!
# Naturality of the vector field on the coupling of a defect under maps of the fields

Layer F, for statement D21 of `SPEC.md`. Let a map of the fields of a theory with a defect preserve
the pairings (`FieldMap.Preserves`). Then the vector field on the coupling of the defect for the
images of the couplings is the image of the vector field. Here this is proved for families of words
with any coefficients and for a defect of any codimension (`FieldMap.finite_eta`).

The mixed part of the vector field is a sum over graphs with vertices in the bulk and on the defect.
In the contribution of a matching the factors of two paired letters give the pairing of the old
letters, and the factors of the remaining letters give the map of the interactions
(`FieldMap.listedWeight_map`). If the product of the pairings is not zero, the edges have the same
kinds for the old and for the new letters (`FieldMap.colors_map`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.FieldMap

open Operator Operator.JetWord TensorProduct Koszul Operator.PairingData MvPolynomial Graph
open Graph.Defect.Intrinsic (wholeSign)
open Defect.Intrinsic.Finite (jointWord)
open scoped Classical

variable {ι ι' κ κ' R : Type} [Ring R] [Algebra ℂ R] {h t r s n l : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {G' : PairingData ι' (h+r) (t+s)}
  {A' : PairingData κ' h t} {M : FieldMap G A G' A'}

/-! ### The pairs of a matching -/

/-- The pairing of two fields in a graph. Two fields on the defect are paired only if their points
are on the defect. This is the condition `b`. -/
def pairingIf (b : Prop) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) :
    ι ⊕ κ → ι ⊕ κ → ℂ
  | .inl i, .inl j => G.pair i j
  | .inr i, .inr j => if b then A.pair i j else 0
  | _, _ => 0

section Pairs

variable (hM : M.Preserves)

include hM

theorem pairingIf_map (b : Prop) (x y : ι ⊕ κ) : M.joint.scale x * M.joint.scale y *
    pairingIf b G' A' (M.joint.label x) (M.joint.label y) = pairingIf b G A x y := by
  have h1 := hM.pair x y
  rcases x with i | i <;> rcases y with j | j
  · exact h1
  · change _ * jointPairing G' A' (.inl (M.bulk.label i)) (M.defect.label j) = 0 at h1
    change _ * pairingIf b G' A' (.inl (M.bulk.label i)) (M.defect.label j) = 0
    revert h1
    rcases M.defect.label j with y | y <;> exact id
  · change _ * jointPairing G' A' (M.defect.label i) (.inl (M.bulk.label j)) = 0 at h1
    change _ * pairingIf b G' A' (M.defect.label i) (.inl (M.bulk.label j)) = 0
    revert h1
    rcases M.defect.label i with x | x <;> exact id
  · have h2 := hM.kind i j
    change M.defect.scale i * M.defect.scale j *
      jointPairing G' A' (M.defect.label i) (M.defect.label j) = A.pair i j at h1
    change M.defect.scale i * M.defect.scale j *
      pairingIf b G' A' (M.defect.label i) (M.defect.label j) = if b then A.pair i j else 0
    have h3 (hn : ¬((M.defect.label i).isRight ∧ (M.defect.label j).isRight)) : A.pair i j = 0 :=
      by_contra fun h0 => hn (h2 h0)
    rcases h4 : M.defect.label i with x | x <;> rcases h5 : M.defect.label j with y | y <;>
      rw [h4, h5] at h1 h3
    · rw [h3 (by simp), ite_self]
      exact h1.trans (h3 (by simp))
    · rw [h3 (by simp), ite_self]
      exact mul_zero _
    · rw [h3 (by simp), ite_self]
      exact mul_zero _
    · change _ * (if b then A'.pair x y else 0) = _
      split_ifs
      · exact h1
      · exact mul_zero _

theorem pairingIf_kind {b : Prop} {x y : ι ⊕ κ} (hn : pairingIf b G A x y ≠ 0) :
    ((M.joint.label x).isRight ∧ (M.joint.label y).isRight) ↔ (x.isRight ∧ y.isRight) := by
  rcases x with i | i <;> rcases y with j | j
  · exact Iff.rfl
  · exact absurd rfl hn
  · exact absurd rfl hn
  · change (if b then A.pair i j else 0) ≠ 0 at hn
    split_ifs at hn with hb
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hM.kind i j hn⟩
    · exact absurd rfl hn

variable {D : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ) {e : Edge l}

/-- The pairing of the two new letters of a pair. -/
theorem pair_map (he : (ofLex e).1 < (ofLex e).2) :
    M.joint.scale (a (ofLex e).1) * M.joint.scale (a (ofLex e).2) *
      pair G' A' D w (M.joint.label ∘ a) e = pair G A D w a e := by
  unfold pair
  rw [ite_eq_right he.ne, ite_eq_right he.ne]
  exact pairingIf_map hM (internal w D e) _ _

/-- The new letters of a pair have the kind of the old letters, if the pairing is not zero. -/
theorem intrinsicEdge_map (hn : pair G A D w a e ≠ 0) :
    intrinsicEdge D w (M.joint.label ∘ a) e ↔ intrinsicEdge D w a e := by
  unfold pair at hn
  split at hn
  · exact absurd rfl hn
  · exact and_congr_right fun _ => pairingIf_kind hM (b := internal w D e) hn

/-- **The kinds of the edges** are the same, if the product of the pairings is not zero. -/
theorem colors_map (p : Matching w) (hn : ∏ e ∈ p.val, pair G A D w a e ≠ 0) :
    colors D w (M.joint.label ∘ a) p = colors D w a p :=
  Finset.filter_congr fun i _ => intrinsicEdge_map hM a
    fun h0 => hn (Finset.prod_eq_zero (label_mem p i) h0)

end Pairs

/-! ### The contribution of a matching -/

/-- The contribution of an admissible graph. Here `C` is the set of the edges with the propagator of
the fields on the defect. -/
theorem listedWeight_admissible {D : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)} {χ : Orientation}
    {ℏ b : R} {a : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ} {p : Matching w}
    {C : Finset (Fin p.val.card)} (hC : colors D w a p = C)
    (hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) C h t r s) :
    listedWeight D G A χ ℏ b a z p = (χ D (graph p) C * wholeSign D h t r s *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
        (letterOperator A (a ∘ freeLabel p) hp.2.1 G.odd (contraction D (freeOwner p) (graph p) t s
          (differences _ _ _ (arrange p (tensorJets z)))) ⊗ₜ[ℂ]
            (ℏ ^ loops (n+1) p.val.card * b)) := by
  subst hC
  exact dite_eq_left hp

/-- **The contribution of a matching** for the new letters, with the factors of all letters in the
coefficient, is the image of the contribution for the old letters. The fields on the defect are at
points of the defect and have no normal derivatives. -/
theorem listedWeight_map (hM : M.Preserves) {D : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)}
    (χ : Orientation) (ℏ b : R) (a : Fin l → ι ⊕ κ) (z : Fin l → MvPolynomial (Fin (h+r)) ℂ)
    (hz : ∀ i, (a i).isRight → w i ∈ D ∧ z i ∈ supported ℂ {j : Fin (h+r) | j.val < h})
    (p : Matching w) :
    listedWeight D G' A' χ ℏ ((∏ i, M.joint.scale (a i)) • b) (M.joint.label ∘ a) z p =
      (M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)).rTensor R
        (listedWeight D G A χ ℏ b a z p) := by
  have h1 : (∏ e ∈ p.val, M.joint.scale (a (ofLex e).1) * M.joint.scale (a (ofLex e).2)) *
      ∏ e ∈ p.val, pair G' A' D w (M.joint.label ∘ a) e = ∏ e ∈ p.val, pair G A D w a e := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e he => pair_map hM a (p.prop.ordered e he)
  have h2 : oddPlaces (Sum.elim G'.odd A'.odd) (M.joint.label ∘ a) =
      oddPlaces (Sum.elim G.odd A.odd) a :=
    Finset.filter_congr fun i _ => by rw [Function.comp_apply, M.joint.odd_eq]
  have h3 := prod_letters p fun i => M.joint.scale (a i)
  by_cases hn : ∏ e ∈ p.val, pair G A D w a e = 0
  · -- the product of the pairings is zero
    have e1 : listedWeight D G A χ ℏ b a z p = 0 := by
      unfold listedWeight
      split_ifs
      · rw [wickFactor, hn, mul_zero, mul_zero, zero_smul]
      · rfl
    rw [e1, map_zero]
    unfold listedWeight
    split_ifs
    · rw [wickFactor, h3, mul_smul_comm, tmul_smul, smul_smul]
      refine (congrArg (· • _) ?_).trans (zero_smul ℂ _)
      linear_combination (χ D (graph p) (colors D w (M.joint.label ∘ a) p) * wholeSign D h t r s *
        signs (oddPlaces (Sum.elim G'.odd A'.odd) (M.joint.label ∘ a)) (grouped w)
          (grouped (rankOf p)) * ∏ j, M.joint.scale (a (freeLabel p j))) * h1.trans hn
    · rfl
  · have hc := colors_map hM a p hn
    by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
        Graph.Defect.Intrinsic.Laman D (graph p) (colors D w a p) h t r s
    · have e1 := listedWeight_admissible (G := G') (A := A') (χ := χ) (ℏ := ℏ)
        (b := (∏ i, M.joint.scale (a i)) • b) (a := M.joint.label ∘ a) (z := z) hc hp
      have e2 := listedWeight_admissible (G := G) (A := A) (χ := χ) (ℏ := ℏ) (b := b) (a := a)
        (z := z) (p := p) rfl hp
      refine e1.trans (Eq.trans ?_ (congrArg _ e2).symm)
      have e3 := M.letterOperator_map (fun i => a (freeLabel p i)) hp.2.1
        (contraction_supported (t := t) (s := s) (Γ := graph p)
          (B := fun i => (a (freeLabel p i)).isRight = true) (fun i hi => (hz _ hi).1)
            (jets_supported (B := fun i => (a i).isRight = true) p fun i hi => (hz i hi).2))
      rw [map_smul, LinearMap.rTensor_tmul]
      refine Eq.trans ?_ (congrArg (fun x => _ • x ⊗ₜ[ℂ] _) e3.symm)
      rw [wickFactor, wickFactor, h2, ← h1, h3, ← smul_tmul', mul_smul_comm, tmul_smul, smul_smul,
        smul_smul]
      exact congrArg₂ (· • ·) (by ring) rfl
    · rw [listedWeight_else hc hp, listedWeight_else rfl hp, map_zero]

/-! ### Families of words -/

section Families

variable (M) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R)

omit [Ring R] [Algebra ℂ R] in
/-- A field on the defect in a tuple of words is at a point of the defect, and it has no normal
derivatives. -/
theorem jointWord_field (e : Fin (n+1) → b.Index ⊕ y.Index)
    (i : Fin (size (jointWord b y ∘ e))) (hi : (JetWord.labels (jointWord b y ∘ e) i).isRight) :
    JetWord.owner (jointWord b y ∘ e) i ∈ marked e ∧
      jets (jointWord b y ∘ e) i ∈ supported ℂ {j : Fin (h+r) | j.val < h} := by
  obtain ⟨j, hj⟩ := place_surj (jointWord b y ∘ e)
    (rfl : JetWord.owner (jointWord b y ∘ e) i = JetWord.owner (jointWord b y ∘ e) i)
  rw [← hj, labels_place] at hi
  rw [← hj, jets_place, owner_place]
  generalize JetWord.owner (jointWord b y ∘ e) i = v at j hi
  have h1 (x : b.Index ⊕ y.Index) (j : Fin (jointWord b y x).len)
      (hi : ((jointWord b y x).label j).isRight) : x.isRight ∧
        (jointWord b y x).jet j ∈ supported ℂ {j : Fin (h+r) | j.val < h} := by
    rcases x with x | x
    · exact absurd hi Bool.false_ne_true
    · refine ⟨rfl, ?_⟩
      change (asJet ((y.word x).label j)).1.isRight at hi
      change rename (Fin.castAdd r) ((y.word x).jet j) *
        ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ (asJet ((y.word x).label j)).2 a ∈ _
      rcases h2 : (y.word x).label j with c | c <;> rw [h2] at hi
      · exact absurd hi Bool.false_ne_true
      · rw [show ∏ a, MvPolynomial.X (Fin.natAdd h a) ^
            (asJet (.inr c : Label ι κ r)).2 a = (1 : MvPolynomial (Fin (h+r)) ℂ) from
          Finset.prod_eq_one fun a _ => pow_zero _, mul_one, rename_eq_aeval]
        refine aeval_supported (s := Set.univ) (fun a _ => X_supported a.isLt) ?_
        rw [supported_univ]
        exact Algebra.mem_top
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 (e v) j hi).1⟩, (h1 (e v) j hi).2⟩

/-- The words of the images of the two families. -/
theorem jointWord_map (x : b.Index ⊕ y.Index) :
    jointWord (M.bulk.family b) (M.letters.family y) x = M.joint.word (jointWord b y x) := by
  rcases x with x | x
  · rfl
  · exact (M.joint_defectWord (y.word x)).symm

/-- The coefficients of the images of the two families. -/
theorem joint_coeff (x : b.Index ⊕ y.Index) :
    Sum.elim (M.bulk.family b).coeff (M.letters.family y).coeff x =
      M.joint.weight (jointWord b y x) • Sum.elim b.coeff y.coeff x := by
  rcases x with x | x
  · rfl
  · exact congrArg (· • y.coeff x) (M.weight_defectWord (y.word x)).symm

variable {M}

/-- **The contribution of a tuple of words** for the images of the words is the image of the
contribution. -/
theorem etaTuple_map (hM : M.Preserves) (ℏ : R) (χ : Orientation) (hc : 0 < r+s)
    (e : Fin (n+1) → b.Index ⊕ y.Index) :
    Finite.etaTuple (G := G') (A := A') ℏ (M.bulk.family b) (M.letters.family y) χ hc e =
      (M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)).rTensor R
        (Finite.etaTuple (G := G) (A := A) ℏ b y χ hc e) := by
  let x := jointWord b y ∘ e
  have h1 : (Finite.jointFamily (M.bulk.family b) (M.letters.family y)).word ∘ e =
      M.joint.word ∘ x := funext fun i => M.jointWord_map b y (e i)
  have h2 : (Finite.jointFamily (M.bulk.family b) (M.letters.family y)).coeff ∘ e =
      fun i => M.joint.weight (x i) • Sum.elim b.coeff y.coeff (e i) :=
    funext fun i => M.joint_coeff b y (e i)
  have h3 : degree (Sum.elim G'.odd A'.odd) ∘ M.joint.word ∘ x =
      degree (Sum.elim G.odd A.odd) ∘ x := funext fun i => M.joint.word_degree (x i)
  have h4 : ∏ i, M.joint.weight (x i) = ∏ j, M.joint.scale (JetWord.labels x j) :=
    (Wave.prod_places x fun i _ => M.joint.scale i).symm
  refine (Finite.etaTuple_weight (G := G') (A := A') ℏ (M.bulk.family b) (M.letters.family y) χ hc
    e).trans (Eq.trans ?_ (congrArg _ (Finite.etaTuple_weight (G := G) (A := A) ℏ b y χ hc
      e).symm))
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Eq.trans ?_ (listedWeight_map hM χ ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ x)
    (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) Finset.univ) (JetWord.labels x)
      (jets x) (jointWord_field b y e) p)
  rw [← h4, ← collect_smul, ← h3]
  rfl

/-- **Naturality of the vector field on the coupling of a defect** of any codimension: for families
of words with any coefficients, the vector field for the images of the words is the image of the
vector field. -/
theorem finite_eta (hM : M.Preserves) (ℏ : R) (hd : 0 < h+t) (hc : 0 < r+s) (N : ℕ) :
    Finite.eta (G := G') (A := A') ℏ (M.bulk.family b) (M.letters.family y) hd hc N =
      (M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)).rTensor R
        (Finite.eta (G := G) (A := A) ℏ b y hd hc N) := by
  rw [Finite.eta, Finite.eta, map_add, map_smul, map_sum]
  refine congrArg₂ (· + ·) (LetterMap.finiteEta_family hM.letters hd _ y N) (congrArg (_ • ·)
    (Finset.sum_congr rfl fun k _ => ?_))
  rw [map_smul, map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => etaTuple_map b y hM ℏ _ hc e)

end Families

end HTProof.Pairing.Defect.Intrinsic.FieldMap
end
