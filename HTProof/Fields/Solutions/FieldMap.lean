module

public import HTProof.Fields.DefectRestrict
public import HTProof.Fields.JointWord
public import HTProof.Fields.Solutions.LetterMap
public import HTProof.Fields.Solutions.NormalDerivatives

/-!
# Maps of the fields of a theory with a defect

Layer F, for statement D21 of `SPEC.md`. A map of the fields of a theory with a defect
(`Defect.Intrinsic.FieldMap`) replaces the fields of the bulk by multiples of fields of the bulk of
another theory, and the fields on the defect by multiples of fields on the defect or of restrictions
of fields of the bulk. The codimension of the defect is arbitrary.

* `FieldMap.joint` is the map of the fields of the bulk and of the defect together, and
  `FieldMap.letters` is the map of the letters on the defect. These are the restrictions of the
  fields of the bulk with their normal derivatives, and the fields on the defect.
* `FieldMap.Preserves`: the pairings are preserved, and a field on the defect which goes to the
  restriction of a field of the bulk is not paired.
* `FieldMap.letterOperator_map`: the interaction given by the letters which remain in a graph. A
  field on the defect has no normal derivatives, but its image can have them. So this holds for
  polynomials in the derivatives without normal derivatives of the fields on the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData MvPolynomial
open scoped Classical

variable {ι ι' κ κ' R : Type} {h t r s k n l : ℕ}

/-- The pairing of two fields of the bulk or of two fields on the defect. Other fields are not
paired. -/
def jointPairing (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) : ι ⊕ κ → ι ⊕ κ → ℂ
  | .inl i, .inl j => G.pair i j
  | .inr i, .inr j => A.pair i j
  | _, _ => 0

/-- The restriction of a field of the bulk without normal derivatives, or a field on the defect. -/
def restrictedLabel (r : ℕ) : ι ⊕ κ → Label ι κ r := Sum.elim (fun i => .inl (i, 0)) .inr

/-- **A map of the fields of a theory with a defect.** A field of the bulk goes to a multiple of a
field of the bulk. A field on the defect goes to a multiple of a field on the defect or of the
restriction of a field of the bulk. -/
structure FieldMap (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (G' : PairingData ι' (h+r) (t+s)) (A' : PairingData κ' h t) where
  bulk : LetterMap G.odd G'.odd
  defect : LetterMap A.odd (Sum.elim G'.odd A'.odd)

namespace FieldMap

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {G' : PairingData ι' (h+r) (t+s)}
  {A' : PairingData κ' h t} (M : FieldMap G A G' A')

/-- The map of the fields of the bulk and of the fields on the defect together. -/
def joint : LetterMap (Sum.elim G.odd A.odd) (Sum.elim G'.odd A'.odd) where
  label := Sum.elim (Sum.inl ∘ M.bulk.label) M.defect.label
  scale := Sum.elim M.bulk.scale M.defect.scale
  odd_eq := by
    rintro (i | i)
    exacts [M.bulk.odd_eq i, M.defect.odd_eq i]

/-- **The map of the letters on the defect**: the restrictions of the fields of the bulk with their
normal derivatives, and the fields on the defect. -/
def letters : LetterMap (theory G.odd A r).odd (theory G'.odd A' r).odd where
  label := Sum.elim (fun c => .inl (M.bulk.label c.1, c.2)) (restrictedLabel r ∘ M.defect.label)
  scale := Sum.elim (fun c => M.bulk.scale c.1) M.defect.scale
  odd_eq := by
    rintro (c | i)
    · exact M.bulk.odd_eq c.1
    · refine Eq.trans ?_ (M.defect.odd_eq i)
      change (theory G'.odd A' r).odd (restrictedLabel r (M.defect.label i)) = _
      rcases M.defect.label i with j | j <;> rfl

/-- The restriction to the defect commutes with maps of the fields. -/
theorem restrictOp_alg (x : Alg G.odd (h+r)) :
    restrictOp G' A' (M.bulk.alg x) = M.letters.alg (restrictOp G A x) := by
  induction x using Operator.induction with
  | c z => simp only [AlgHom.commutes]
  | j i p =>
    rw [LetterMap.alg_jet, map_smul, restrictOp_jet, restrictOp_jet, LetterMap.alg_jet]
    rfl
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The pairings are preserved**, and a field on the defect which is paired goes to a field on the
defect. -/
structure Preserves : Prop where
  pair : ∀ x y, M.joint.scale x * M.joint.scale y *
    jointPairing G' A' (M.joint.label x) (M.joint.label y) = jointPairing G A x y
  kind : ∀ i j, A.pair i j ≠ 0 → (M.defect.label i).isRight ∧ (M.defect.label j).isRight

/-- The map of the fields of the bulk preserves the pairings. -/
theorem Preserves.bulk (hM : M.Preserves) : M.bulk.Preserves G G' :=
  fun i j => hM.pair (.inl i) (.inl j)

variable {M} in
/-- The map of the letters on the defect preserves the pairings of the theory on the defect, in
which only the fields on the defect are paired. -/
theorem Preserves.letters (hM : M.Preserves) :
    M.letters.Preserves (theory G.odd A r) (theory G'.odd A' r) := by
  rintro (c | i) (d | j)
  · exact mul_zero _
  · change _ * (theory G'.odd A' r).pair (.inl _) (restrictedLabel r (M.defect.label j)) = 0
    rcases M.defect.label j with x | x <;> exact mul_zero _
  · change _ * (theory G'.odd A' r).pair (restrictedLabel r (M.defect.label i)) (.inl _) = 0
    rcases M.defect.label i with x | x <;> exact mul_zero _
  · have h1 := hM.pair (.inr i) (.inr j)
    have h2 := hM.kind i j
    change M.defect.scale i * M.defect.scale j *
      jointPairing G' A' (M.defect.label i) (M.defect.label j) = A.pair i j at h1
    change M.defect.scale i * M.defect.scale j * (theory G'.odd A' r).pair
      (restrictedLabel r (M.defect.label i)) (restrictedLabel r (M.defect.label j)) = A.pair i j
    have h3 (hn : ¬((M.defect.label i).isRight ∧ (M.defect.label j).isRight)) : A.pair i j = 0 :=
      by_contra fun h0 => hn (h2 h0)
    rcases h4 : M.defect.label i with x | x <;> rcases h5 : M.defect.label j with y | y <;>
      rw [h4, h5] at h1 h3
    · exact (mul_zero _).trans (h3 (by simp)).symm
    · exact (mul_zero _).trans (h3 (by simp)).symm
    · exact (mul_zero _).trans (h3 (by simp)).symm
    · exact h1

/-! ### Words -/

section Words

/-- A word of the bulk. -/
theorem joint_bulkWord (x : JetWord ι (h+r)) :
    M.joint.word (bulkWord κ x) = bulkWord κ' (M.bulk.word x) := rfl

theorem weight_bulkWord (x : JetWord ι (h+r)) :
    M.joint.weight (bulkWord κ x) = M.bulk.weight x := rfl

/-- A letter on the defect as a field with normal derivatives. -/
theorem asJet_letters (c : Label ι κ r) : asJet (M.letters.label c) =
    (M.joint.label (asJet c).1, (asJet c).2) := by
  rcases c with c | i
  · rfl
  · change asJet (restrictedLabel r (M.defect.label i)) = (M.defect.label i, 0)
    rcases M.defect.label i with j | j <;> rfl

theorem scale_letters (c : Label ι κ r) :
    M.letters.scale c = M.joint.scale (asJet c).1 := by
  rcases c with c | i <;> rfl

/-- A word on the defect. -/
theorem joint_defectWord (x : JetWord (Label ι κ r) h) :
    M.joint.word (defectWord x) = defectWord (M.letters.word x) := by
  have h1 (i : Fin x.len) := M.asJet_letters (x.label i)
  have h2 : (fun i => M.joint.label (asJet (x.label i)).1) =
      fun i => (asJet (M.letters.label (x.label i))).1 := funext fun i => by rw [h1]
  have h3 : (fun i => rename (Fin.castAdd r) (x.jet i) *
      ∏ a, X (Fin.natAdd h a) ^ (asJet (x.label i)).2 a : Fin x.len → _) = fun i =>
      rename (Fin.castAdd r) (x.jet i) *
        ∏ a, X (Fin.natAdd h a) ^ (asJet (M.letters.label (x.label i))).2 a :=
    funext fun i => by rw [h1]
  exact congrArg₂ (fun a b => (⟨x.len, x.pos, a, b⟩ : JetWord (ι' ⊕ κ') (h+r))) h2 h3

theorem weight_defectWord (x : JetWord (Label ι κ r) h) :
    M.joint.weight (defectWord x) = M.letters.weight x :=
  Finset.prod_congr rfl fun i _ => (M.scale_letters (x.label i)).symm

end Words

/-! ### The interaction of the remaining letters -/

section Operators

/-- The interaction of letters with given derivatives, if the fields on the defect have no normal
derivatives. -/
theorem projectWord_map (a : Fin k → ι ⊕ κ) (hk : 0 < k) (d : Fin k × Fin (h+r) →₀ ℕ)
    (hd : ∀ i, (a i).isRight → normalIndex d i = 0) :
    M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)
      (projectWord A (packed a hk d) G.odd) =
        (∏ i, M.joint.scale (a i)) • projectWord A' (packed (M.joint.label ∘ a) hk d) G'.odd := by
  have h1 (i : Fin k) : asJet (project (a i, normalIndex d i)) = (a i, normalIndex d i) := by
    have h2 := hd i
    revert h2
    rcases a i with c | c <;> intro h2
    · rfl
    · exact Prod.ext rfl (h2 rfl).symm
  have h3 (i : Fin k) : asJet (project (M.joint.label (a i), normalIndex d i)) =
      (M.joint.label (a i), normalIndex d i) := by
    have h2 := hd i
    revert h2
    rcases a i with c | c <;> intro h2
    · rfl
    · change asJet (project (M.defect.label c, normalIndex d i)) = (M.defect.label c, _)
      rcases M.defect.label c with b | b
      · rfl
      · exact Prod.ext rfl (h2 rfl).symm
  have h4 (i : Fin k) : M.letters.label (project (a i, normalIndex d i)) =
      project (M.joint.label (a i), normalIndex d i) := by
    have h2 := hd i
    revert h2
    rcases a i with c | c <;> intro h2
    · rfl
    · change restrictedLabel r (M.defect.label c) = project (M.defect.label c, normalIndex d i)
      rw [h2 rfl]
      rcases M.defect.label c with b | b <;> rfl
  have h5 (i : Fin k) : M.letters.scale (project (a i, normalIndex d i)) =
      M.joint.scale (a i) := by
    rcases a i with c | c <;> rfl
  have e1 : projectWord A (packed a hk d) G.odd = (theory G.odd A r).wordClass
      ⟨k, hk, fun i => project (a i, normalIndex d i), (packed a hk d).jet⟩ := ite_eq_left h1
  have e2 : projectWord A' (packed (M.joint.label ∘ a) hk d) G'.odd =
      (theory G'.odd A' r).wordClass
        ⟨k, hk, fun i => project (M.joint.label (a i), normalIndex d i), (packed a hk d).jet⟩ :=
    ite_eq_left h3
  rw [e1, e2, M.letters.onIn_word]
  refine congrArg₂ (· • ·) (Finset.prod_congr rfl fun i _ => h5 i) (congrArg _ ?_)
  exact congrArg (fun b => (⟨k, hk, b, (packed a hk d).jet⟩ : JetWord (Label ι' κ' r) h))
    (funext h4)

/-- **The interaction of the remaining letters** in a graph, if the fields on the defect have no
normal derivatives. -/
theorem letterOperator_map (a : Fin k → ι ⊕ κ) (hk : 0 < k) {Q : Graph.Defect.Momenta k h r}
    (hQ : Q ∈ supported ℂ (tangentAt h r fun i => (a i).isRight = true)) :
    M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)
      (letterOperator A a hk G.odd Q) =
        (∏ i, M.joint.scale (a i)) • letterOperator A' (M.joint.label ∘ a) hk G'.odd Q := by
  rw [mem_supported] at hQ
  rw [Q.as_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [show monomial d (Q.coeff d) = Q.coeff d • monomial d (1 : ℂ) by
    rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, map_smul, letterOperator_monomial,
    letterOperator_monomial, M.projectWord_map a hk d fun i hi => funext fun b => ?_, smul_comm]
  by_contra h0
  have h1 : (i, Fin.natAdd h b) ∈ Q.vars :=
    (mem_vars_iff_mem_support _).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h0⟩
  have h2 : (Fin.natAdd h b).val < h := hQ (Finset.mem_coe.mpr h1) hi
  rw [Fin.val_natAdd] at h2
  omega

end Operators

end FieldMap

end HTProof.Pairing.Defect.Intrinsic
end
