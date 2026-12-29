module

public import HTProof.Fields.ContractionMap
public import HTProof.Fields.CrossMatching
public import HTProof.Fields.WallSelection

/-!
# The interaction given by the letters which remain in a graph for a wall

Layer F, for the vector field of statements D8, D12 and D13 of `SPEC.md`. The contribution of a
graph to the vector field is an interaction in the letters which are not paired. The weight of the
graph is a polynomial in the momenta of the vertices, and in the interaction the momentum of a
vertex is replaced by the sum of the derivatives of the letters at this vertex. If there are no
holomorphic normal directions, this is the realization of the polynomial by the letters on the wall
(`letterOperator_realize`). The interactions given by the polynomials of degree zero and one are
`letterOperator_one` and `letterOperator_X`.

Some of the lemmas hold for all dimensions:

* `contraction_eq`: the contraction with the weight of a graph is a linear map of the kind which is
  studied in `ContractionMap.lean`. The case without derivatives is `contraction_one`.
* `letterOperator_conserved`: if there are no holomorphic normal directions, a polynomial in the
  derivatives of the letters gives the interaction zero if it vanishes on all momenta with the sum
  zero, because total derivatives are zero as interactions (`letterOperator_total`).
* `eval_substitute`, `sum_remainder_zero`: the momenta of the vertices for given momenta of the
  letters.

For the wall `ℂ` in `ℂ × ℝ`, `(h,t,r,s) = (1,0,0,1)`, and a matching which is given by a map from
one group of letters to a second one (`CrossMatching.lean`) this file also contains the graph
(`crossGraph`), the order of the letters by pairs (`crossRank`) and the sign of a tight graph
(`wall_master`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator JetWord Koszul Graph TensorProduct
open Graph.Defect.Intrinsic (mixedMaster relativePoly)
open HTProof.Pairing.Defect (substitute)
open scoped Classical

/-! ### The contraction for few derivatives -/

section Weight

variable {n m k h t r s : ℕ} (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) (Γ : Graph (n+1) m)

/-- The contraction with the weight of a graph is linear in the polynomial in the shifts of the
edges and in the derivatives of the remaining letters. -/
theorem contraction_eq (Q : EdgeJets m (Fin k) (h+r)) : contraction D w Γ t s Q =
    contractionMap (fun l => substitute w _ (relativePoly D Γ l.get t s)) Q :=
  (onMonomials_eq _ Q).symm

/-- For letters without derivatives only the weight without derivatives in the shifts occurs. -/
theorem contraction_one : contraction D w Γ t s (1 : EdgeJets m (Fin k) (h+r)) =
    substitute w _ (relativePoly D Γ ([] : List (Fin m × Fin (h+r))).get t s) :=
  (contraction_eq D w Γ _).trans (contractionMap_one _)

end Weight

/-! ### The momenta of the vertices -/

section Momenta

variable {n k H : ℕ} (w : Fin k → Fin (n+1)) {μ : Fin k × Fin H → ℂ}

/-- The value of a polynomial in the momenta of the vertices, if the momentum of a vertex is the sum
of the momenta of the letters at this vertex. -/
theorem eval_substitute (μ : Fin k × Fin H → ℂ) (Q : Jets (Fin (n+1)) H) :
    MvPolynomial.eval μ (substitute w H Q) =
      MvPolynomial.eval (fun i => remainder w μ i.1 i.2) Q := by
  rw [substitute, eval_aeval]
  exact congrArg (fun f => MvPolynomial.eval f Q) (funext fun i => eval_jetAt w μ i.1 i.2)

/-- If the total momentum of the letters is zero, so is the sum of the momenta of the vertices. -/
theorem sum_remainder_zero (hμ : Conserved μ) : ∑ u, remainder w μ u = 0 :=
  funext fun a => (Finset.sum_apply a _ _).trans ((sum_remainder w μ a).trans (hμ a))

end Momenta

section Letters

variable {ι κ : Type} {h t k : ℕ} (A : PairingData κ h t) (x : Fin k → ι ⊕ κ) (hk : 0 < k)
  (odd : ι → Bool)

/-- The letter of the theory on the defect without normal derivatives. -/
def wallLabel : ι ⊕ κ → Label ι κ 0 := Sum.elim (fun i => .inl (i, 0)) .inr

/-- The letters on a wall are the letters of both theories, because there are no normal
derivatives. -/
def wallEquiv (ι κ : Type) : ι ⊕ κ ≃ Label ι κ 0 where
  toFun := wallLabel
  invFun a := (asJet a).1
  left_inv i := by rcases i with i | i <;> rfl
  right_inv a := by
    rcases a with ⟨i, q⟩ | i
    · exact congrArg (fun q => Sum.inl (i, q)) (Subsingleton.elim _ _)
    · rfl

/-- If there are no holomorphic normal directions, a monomial in the derivatives of the letters is
the product of the letters with these derivatives. -/
theorem letterOperator_product (d : Fin k × Fin (h+0) →₀ ℕ) :
    letterOperator A x hk odd (MvPolynomial.monomial d 1) = (theory odd A 0).localClass
      (product (theory odd A 0).odd (wallLabel ∘ x) fun i c => d (i, Fin.castAdd 0 c)) := by
  have h1 (i : Fin k) : project ((packed x hk d).label i) = wallLabel (x i) := by
    change project (x i, normalIndex d i) = _
    rcases x i with c | c
    · exact congrArg (fun p => Sum.inl (c, p)) (Subsingleton.elim _ _)
    · rfl
  have h2 (i : Fin k) : asJet (project ((packed x hk d).label i)) = (packed x hk d).label i := by
    rw [h1]
    change _ = (x i, normalIndex d i)
    rcases x i with c | c <;> exact congrArg (Prod.mk _) (Subsingleton.elim _ _)
  have h3 : project ∘ (packed x hk d).label = wallLabel ∘ x := funext h1
  rw [letterOperator_monomial]
  refine (ite_eq_left h2).trans ?_
  rw [← (theory odd A 0).localClass_word hk, h3]
  rfl

/-- A polynomial in the derivatives of the letters `x`, as an interaction on the wall. -/
theorem letterOperator_realize (Q : Graph.Defect.Momenta k h 0) :
    letterOperator A x hk odd Q =
      (theory odd A 0).realizeClass (wallLabel ∘ x) (jetClass k h (Q : Jets (Fin k) h)) := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => exact (map_add _ _ _).trans ((congrArg₂ _ hP hQ).trans (map_add
      ((theory odd A 0).realizeClass (wallLabel ∘ x) ∘ₗ jetClass k h) _ _).symm)
  | monomial p z =>
    rw [show MvPolynomial.monomial p z = z • MvPolynomial.monomial p (1 : ℂ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, letterOperator_product]
    refine Eq.trans ?_ (map_smul ((theory odd A 0).realizeClass (wallLabel ∘ x) ∘ₗ jetClass k h)
      z _).symm
    refine congrArg (z • ·) (congrArg (theory odd A 0).localClass ?_)
    exact ((((theory odd A 0).fields.letters (wallLabel ∘ x)).realize_monomial p 1).trans
      (one_smul _ _)).symm

/-- The interaction given by the letters without derivatives. -/
theorem letterOperator_one : letterOperator A x hk odd (1 : Graph.Defect.Momenta k h 0) =
    (theory odd A 0).localClass (product (theory odd A 0).odd (wallLabel ∘ x) fun _ => 0) :=
  letterOperator_product A x hk odd 0

/-- The interaction given by the letters with one derivative of the letter `i`. -/
theorem letterOperator_X (i : Fin k) (c : Fin h) :
    letterOperator A x hk odd (MvPolynomial.X (i, Fin.castAdd 0 c)) = (theory odd A 0).localClass
      (product (theory odd A 0).odd (wallLabel ∘ x) (Pi.single i (Pi.single c 1))) := by
  refine (letterOperator_product A x hk odd (Finsupp.single (i, Fin.castAdd 0 c) 1)).trans ?_
  refine congrArg (fun p => (theory odd A 0).localClass (product _ (wallLabel ∘ x) p)) ?_
  funext j c'
  by_cases hj : j = i
  · subst hj
    by_cases hc : c' = c
    · subst hc
      simp
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hc]
      exact Finsupp.single_eq_of_ne fun h => hc (Fin.castAdd_injective _ _ (Prod.ext_iff.mp h).2)
  · rw [Pi.single_eq_of_ne hj]
    exact Finsupp.single_eq_of_ne fun h => hj (Prod.ext_iff.mp h).1

end Letters

/-! ### Total derivatives along the defect -/

section Total

variable {ι κ : Type} {k h t r : ℕ} (A : PairingData κ h t) (x : Fin k → ι ⊕ κ) (hk : 0 < k)
  (odd : ι → Bool)

/-- **A total derivative along the defect is zero as an interaction.** -/
theorem letterOperator_total (a : Fin h) (P : Graph.Defect.Momenta k h r) :
    letterOperator A x hk odd ((∑ i, MvPolynomial.X (i, Fin.castAdd r a)) * P) = 0 := by
  have h1 := HTProof.Pairing.Defect.Intrinsic.Momentum.pack_total odd A x hk P a
  rw [letterOperator, LinearMap.smul_apply, ← HTProof.Pairing.Defect.Intrinsic.Momentum.pack_class]
  refine (congrArg _ ?_).trans (smul_zero _)
  refine (congrArg _ h1).trans ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range _ from ⟨_, rfl⟩)

/-- A polynomial which vanishes on conserved momenta gives the interaction zero, because it is a sum
of multiples of total derivatives (`mem_totals_iff`). -/
theorem letterOperator_conserved {P : Graph.Defect.Momenta k h 0}
    (hP : ∀ μ, Conserved μ → MvPolynomial.eval μ P = 0) : letterOperator A x hk odd P = 0 := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((mem_totals_iff P).mpr hP)
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mul_comm]
  exact letterOperator_total A x hk odd (r := 0) a (Q a)

end Total

/-! ### The sign of the order of the letters -/

section Sign

variable {l n x : ℕ}

/-- The sign of the order of the odd letters by pairs, relative to the order by vertices, as an
integer. -/
def orderSign (odd : Fin l → Bool) (w : Fin l → Fin (n+1)) (ρ : Fin l → Fin (x+1)) : ℤ :=
  ∏ i, ∏ j, if odd i = true ∧ odd j = true ∧ i < j ∧ ¬(w i ≤ w j ↔ ρ i ≤ ρ j) then -1 else 1

/-- The sign of the order of the odd letters in the Wick factor. -/
theorem signs_order {ν : Type} {odd : ν → Bool} (a : Fin l → ν) {q : Fin l → Bool}
    (hq : ∀ i, odd (a i) = q i) (w : Fin l → Fin (n+1)) (ρ : Fin l → Fin (x+1)) :
    signs (oddPlaces odd a) (grouped w) (grouped ρ) = (orderSign q w ρ : ℂ) := by
  have h1 {N : ℕ} (v : Fin l → Fin N) (i j : Fin l) (hij : i < j) :
      grouped v i j ↔ v i ≤ v j := by
    rw [grouped, le_iff_lt_or_eq, and_iff_left hij]
  rw [signs, oddPlaces, orderSign, Int.cast_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.cast_prod, Finset.prod_filter, hq]
  split_ifs with hi
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [hq]
    by_cases hj : q j = true
    · by_cases hij : i < j
      · rw [ite_eq_left hj, ite_eq_left hij, Koszul.flip, h1 w i j hij, h1 ρ i j hij]
        by_cases h2 : w i ≤ w j ↔ ρ i ≤ ρ j
        · rw [ite_eq_left h2, ite_eq_right fun h => h.2.2.2 h2, Int.cast_one]
        · rw [ite_eq_right h2, ite_eq_left ⟨hi, hj, hij, h2⟩, Int.cast_neg, Int.cast_one]
      · rw [ite_eq_left hj, ite_eq_right hij, ite_eq_right fun h => hij h.2.2.1, Int.cast_one]
    · rw [ite_eq_right hj, ite_eq_right fun h => hj h.2.1, Int.cast_one]
  · refine (Finset.prod_eq_one fun j _ => ?_).symm
    rw [ite_eq_right fun h => hi h.1, Int.cast_one]

/-- The number of the pair of the letter `j` of the second group, or `x` if the letter remains. -/
def crossRank {m : ℕ} (g : Fin x → Fin m) (j : Fin m) : Fin (x+1) :=
  ((List.finRange x).find? fun i => decide (g i = j)).elim (Fin.last x) Fin.castSucc

theorem crossRank_apply {m : ℕ} {g : Fin x → Fin m} (hg : Function.Injective g) (i : Fin x) :
    crossRank g (g i) = i.castSucc := by
  rw [crossRank]
  rcases h : (List.finRange x).find? fun i' => decide (g i' = g i) with _ | i'
  · exact absurd (List.find?_eq_none.mp h i (List.mem_finRange i)) (by simp)
  · have h1 : decide (g i' = g i) = true := List.find?_some (p := fun i' => decide (g i' = g i)) h
    rw [hg (of_decide_eq_true h1)]
    rfl

theorem crossRank_last {m : ℕ} {g : Fin x → Fin m} {j : Fin m} (hj : ∀ i, g i ≠ j) :
    crossRank g j = Fin.last x := by
  rw [crossRank, List.find?_eq_none.mpr fun i _ => by simpa using hj i]
  rfl

end Sign

section Wall

variable {ι κ R : Type} {n x m y : ℕ} [Ring R] [Algebra ℂ R] {D : Finset (Fin (n+1))}
  {G : PairingData ι (1+0) (0+1)} {A : PairingData κ 1 0} {ℏ b : R} {a : Fin (x+m) → ι ⊕ κ}
  {w : Fin (x+m) → Fin (n+1)} {g : Fin x → Fin m}

/-- The graph of the matching which is given by the map `g`. -/
def crossGraph (hs : ∀ i, w (Fin.castAdd m i) ≠ w (Fin.natAdd x (g i))) : Graph (n+1) x where
  src i := w (Fin.castAdd m i)
  tgt i := w (Fin.natAdd x (g i))
  src_ne_tgt := hs

/-- The sign of a graph with `x` bulk edges and without edges on the wall. -/
theorem wall_master : mixedMaster D (∅ : Finset (Fin x)) 1 0 0 1 *
    (-1) ^ ((1+0) * (1 + (1+0+(0+1) - 1) * (∅ᶜ : Finset (Fin x)).card)) =
      (-1) ^ ((x+1).choose 2 + x * D.card + x) := by
  have h1 : Graph.Defect.Intrinsic.evenEdges (∅ : Finset (Fin x)) 1 0 0 1 = x := by
    simp [Graph.Defect.Intrinsic.evenEdges]
  have h2 : Graph.Defect.Intrinsic.oddVertices D 1 0 0 1 = D.card := by
    simp [Graph.Defect.Intrinsic.oddVertices]
  have h3 : Graph.Defect.Intrinsic.wickPhase (∅ : Finset (Fin x)) 1 0 0 1 = 1 :=
    Graph.Defect.Intrinsic.uniform_phase _ (d := 2) fun i => by
      simp [Graph.Defect.Intrinsic.edgeDegree]
  rw [mixedMaster, h1, h2, h3, Finset.compl_empty, Finset.card_univ, Fintype.card_fin, one_mul]
  norm_num
  ring

end Wall

end HTProof.Pairing.Defect.Intrinsic
end
