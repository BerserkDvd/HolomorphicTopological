module

public import HTProof.Universal.IntrinsicPlaneSymbol
public import HTProof.Universal.IntrinsicWeightRoot
public import HTProof.Universal.IntrinsicWeightSign

/-!
# The limit at fixed ratios of the times as a polynomial in the momenta

Layer U, for section 7 of `SPEC.md`. At fixed ratios of the times the limit of the boundary terms of
the whole graph at small scales is `jointSymbol`, a sum of Gaussian moments times integrated jets of
the test function. The derivatives in the shifts of the edges are expressed by derivatives in the
positions of the vertices, with the matrices of `Graph.IsResponse` for the graph and for the graph
of its bulk edges with the defect vertices contracted.

* `jetAction g P`: the polynomial `P` in the momenta of the letters acts on the function `g` by its
  holomorphic derivatives, restricted to the diagonal in the defect and integrated. If `g` is the
  function given by a test form, this is the functional `action` of `DefectPolynomial.lean`
  (`action_eq`).
* `modeIndex`: a momentum of the plane waves is a tangential momentum of a vertex other than the
  last one or a normal momentum of a bulk vertex.
* `jointSymbol_action`: the limit is the action of a product of polynomials in the two kinds of
  momenta.
* `jointPoly`, `eval_jointPoly`: summed over the monomials of the frames, the value of the
  polynomial at the momenta is the coefficient of the wedge of the two plane-wave integrals at these
  times, up to the sign `positionSign`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory MvPolynomial
open scoped Classical

variable {n m k l b h t r s : ℕ}

section Jets

/-- A polynomial in the momenta acts on a function by its holomorphic derivatives, restricted to the
diagonal in the defect and integrated. -/
def jetAction (h t r s : ℕ) (g : Positions n (h+r) (t+s) → ℂ) : Module.Dual ℂ (Momenta n h r) :=
  (basisMonomials _ ℂ).constr ℂ fun d => ∫ z : Space h t,
    positionWord (Finsupp.toMultiset d).toList g (fun _ => embedPoint r s z)

theorem action_eq (a : Probe n h t r s) : action a = jetAction h t r s a.scalar := rfl

variable {g : Positions n (h+r) (t+s) → ℂ} (hg : BoundedDerivs g)

include hg

theorem jetAction_word (l : List (Fin n × Fin (h+r))) : jetAction h t r s g (variablesOf l) =
    ∫ z : Space h t, positionWord l g (fun _ => embedPoint r s z) := by
  obtain ⟨d, hd, hl⟩ := variablesOf_monomial l
  rw [hd, ← positionWord_perm hg hl]
  exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

theorem jetAction_mul (i : Fin n × Fin (h+r)) (P : Momenta n h r) :
    jetAction h t r s g (MvPolynomial.X i * P) = jetAction h t r s (wirt i.1 i.2 g) P := by
  suffices he : jetAction h t r s g ∘ₗ LinearMap.mulLeft ℂ (MvPolynomial.X i) =
      jetAction h t r s (wirt i.1 i.2 g) from DFunLike.congr_fun he P
  refine (basisMonomials _ ℂ).ext fun d => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_basisMonomials]
  rw [← variablesOf_list, show MvPolynomial.X i * variablesOf _ =
    variablesOf (i :: (Finsupp.toMultiset d).toList) from rfl, jetAction_word hg]
  exact (jetAction_word (hg.positionWord [i]) _).symm

theorem jetAction_sum {p : ℕ} (c : Fin p → ℂ) (f : Fin p → Fin n × Fin (h+r)) (P : Momenta n h r) :
    jetAction h t r s g ((∑ v, C (c v) * MvPolynomial.X (f v)) * P) =
      ∑ v, c v * jetAction h t r s (wirt (f v).1 (f v).2 g) P := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_assoc, C_mul', map_smul, smul_eq_mul, jetAction_mul hg]

end Jets

variable (D : Finset (Fin (n+1)))

/-- The place of a momentum of the plane waves among the letters: a tangential momentum of a vertex
other than the last one, or a normal momentum of a bulk vertex. -/
def modeIndex (h r : ℕ) : Modes n Dᶜ.card h r → Fin (n+1) × Fin (h+r) :=
  Sum.elim (fun i => (i.1.castSucc, Fin.castAdd r i.2))
    (fun i => ((outerVertex D i.1).val, Fin.natAdd h i.2))

section Actions

variable (A : Fin m → Fin n → ℂ) (E : Fin b → Fin Dᶜ.card → ℂ)

theorem normalJet_action {g : Positions (n+1) (h+r) (t+s) → ℂ} (hg : BoundedDerivs g)
    (w : Fin l → Fin b × Fin r) : normalJet E l w (g ∘ merge D h t r s) =
      jetAction h t r s g (rename (modeIndex D h r) (rename Sum.inr (edgePoly E w))) := by
  induction l generalizing g with
  | zero =>
    have h1 : (1 : Momenta (n+1) h r) = variablesOf [] := by simp [variablesOf]
    simp only [normalJet, Function.comp_apply, merge_diagonal, edgePoly, Finset.univ_eq_empty,
      Finset.prod_empty, map_one]
    rw [h1, jetAction_word hg]
    rfl
  | succ l ih =>
    have he : rename (modeIndex D h r) (rename (Sum.inr : _ → Modes n Dᶜ.card h r) (edgePoly E w)) =
        (∑ v, C (E (w 0).1 v) * MvPolynomial.X ((outerVertex D v).val, Fin.natAdd h (w 0).2)) *
          rename (modeIndex D h r) (rename Sum.inr (edgePoly E (Fin.tail w))) := by
      simp only [edgePoly, Fin.prod_univ_succ, map_mul, map_sum, rename_C, rename_X]
      rfl
    simp only [normalJet, normal_word D hg]
    rw [he, jetAction_sum hg]
    exact Finset.sum_congr rfl fun i _ => congrArg (E (w 0).1 i * ·)
      (ih (hg.positionWord [((outerVertex D i).val, Fin.natAdd h (w 0).2)]) (Fin.tail w))

/-- The jets of the limit at fixed ratios of the times are the action of a product of polynomials in
the tangential and in the normal momenta. -/
theorem jointJet_action {g : Positions (n+1) (h+r) (t+s) → ℂ} (hg : BoundedDerivs g)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    jointJet A E w k q (g ∘ merge D h t r s) = jetAction h t r s g (rename (modeIndex D h r)
      (rename Sum.inl (edgePoly A q) * rename Sum.inr (edgePoly E w))) := by
  induction k generalizing g with
  | zero =>
    rw [jointJet, normalJet_action D E hg]
    simp [edgePoly]
  | succ k ih =>
    have he : rename (modeIndex D h r) (rename Sum.inl (edgePoly A q) *
          rename Sum.inr (edgePoly E w)) =
        (∑ v : Fin n, C (A (q 0).1 v) * MvPolynomial.X (v.castSucc, Fin.castAdd r (q 0).2)) *
          rename (modeIndex D h r) (rename Sum.inl (edgePoly A (Fin.tail q)) *
            rename Sum.inr (edgePoly E w)) := by
      simp only [edgePoly, Fin.prod_univ_succ (n := k), map_mul, map_sum, rename_C, rename_X,
        mul_assoc]
      rfl
    simp only [jointJet, tangent_word D hg]
    rw [he, jetAction_sum hg]
    exact Finset.sum_congr rfl fun i _ => congrArg (A (q 0).1 i * ·)
      (ih (hg.positionWord [(i.castSucc, Fin.castAdd r (q 0).2)]) (Fin.tail q))

end Actions

theorem testFunctional_empty (K : Finset (Fin m)) :
    testFunctional K (∅ : Finset (PosDir n h t)) = coeff K ∘ₗ fibreMap n m h t := by
  have h1 : monomial (∅ : Finset (PosDir n h t)) = 1 := by simp [monomial_sorted]
  refine LinearMap.ext fun x => ?_
  rw [testFunctional, h1, map_one, LinearMap.comp_apply, LinearMap.mulLeft_apply, one_mul]

variable (G : Graph (n+1) (m+1)) (B : Graph (Dᶜ.card+1) b) (j : Fin b ↪ Fin (m+1))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin b × Fin r) (u : Times (m+1))
  (A : Fin (m+1) → Fin n → ℂ) (E : Fin b → Fin Dᶜ.card → ℂ)

/-- With the volume at the last vertex the limit at fixed ratios of the times is the action of the
product of the polynomials of the two graphs. -/
theorem jointSymbol_action {g : Positions (n+1) (h+r) (t+s) → ℂ} (hg : BoundedDerivs g)
    (K : Finset (Fin (m+1))) (U : Finset (Fin b)) :
    jointSymbol G B j (lastSet n h t) ∅ K U q w (g ∘ merge D h t r s) u A E =
      rootFactor n h t * jetAction h t r s g (rename (modeIndex D h r)
        (rename Sum.inl (G.slotPoly t K q u A) *
          rename Sum.inr (B.slotPoly s U w (u ∘ j) E))) := by
  have he : rename (modeIndex D h r) (rename Sum.inl (G.slotPoly t K q u A) *
        rename Sum.inr (B.slotPoly s U w (u ∘ j) E)) =
      ∑ S : Finset (Slot (m+1) h t), ∑ F : Finset (Slot b r s),
        (((-1) ^ k * (G.slotConst (coeff K ∘ₗ fibreMap n (m+1) h t) S * slotWeight S u) *
          G.sMoment h (realPart S) u) *
        ((-1) ^ l * (B.slotConst (coeff U ∘ₗ fibreMap Dᶜ.card b r s) F * slotWeight F (u ∘ j)) *
          B.sMoment r (realPart F) (u ∘ j))) • rename (modeIndex D h r)
        (rename Sum.inl (edgePoly A (slotWord S q)) *
          rename Sum.inr (edgePoly E (slotWord F w))) := by
    simp only [slotPoly, map_sum, map_mul, rename_C, Finset.sum_mul_sum, smul_eq_C_mul]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun F _ => by ring
  rw [he, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [jointJet_action D A E hg, slotFactor, slotFactor, slotConst_last, testFunctional_empty,
    map_smul, smul_eq_mul]
  ring

/-- The polynomial in the momenta which gives the coefficient `K` of the wedge of the two plane-wave
integrals at fixed times. -/
def jointPoly (h t r s : ℕ) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin b × Fin r)
    (K : Finset (Fin (m+1))) : MvPolynomial (Modes n Dᶜ.card h r) ℂ :=
  ∑ M, ∑ N, C (factor (output D h t r s K) (leftDir D (m+1) h t r s) (normalDir D j h t r s) M N) *
    (rename Sum.inl (G.slotPoly t (Defect.clocks M) q u A) *
      rename Sum.inr (B.slotPoly s (Defect.clocks N) w (u ∘ j) E))

theorem jointPoly_homogeneous (hG : G.Connected) (hB : B.Connected) (hu : ∀ i, 0 < u i)
    (hA : G.IsResponse u A) (hE : B.IsResponse (u ∘ j) E) (K : Finset (Fin (m+1))) :
    (jointPoly D G B j u A E h t r s q w K).IsHomogeneous
      (degree n Dᶜ.card (m+1) b h r k l) := by
  have hv : ∀ i, 0 < (u ∘ j) i := fun i => hu (j i)
  refine IsHomogeneous.sum _ _ _ fun M _ => IsHomogeneous.sum _ _ _ fun N _ => ?_
  have h1 := IsHomogeneous.rename_isHomogeneous (f := (Sum.inl : _ → Modes n Dᶜ.card h r))
    (G.slotPoly_homogeneous hG t (Defect.clocks M) q hu hA)
  have h2 := IsHomogeneous.rename_isHomogeneous (f := (Sum.inr : _ → Modes n Dᶜ.card h r))
    (B.slotPoly_homogeneous hB s (Defect.clocks N) w hv hE)
  simpa [degree] using (isHomogeneous_C (Modes n Dᶜ.card h r) _).mul (h1.mul h2)

/-- The sign of the shuffle of the tangential and the normal positions, and of the times of the
tangential form with the normal positions. -/
def positionSign (m h t r s : ℕ) : ℂ :=
  (-1) ^ (r * t * Dᶜ.card + (r + s) * (h + t) * ∑ v ∈ Dᶜ, (Finset.Ioi v).card +
    (h + t) * (m + 1 + n) * ((r + s) * Dᶜ.card))

/-- The sum over the monomials of the two frames is the coefficient of the wedge of the two
plane-wave integrals. The degree of the first one in the times is `(h+t) (m+1-n)`. -/
theorem sum_omega (hu : ∀ i, 0 < u i) (K : Finset (Fin (m+1))) (lam : Fin n → Fin h → ℂ)
    (mu : Fin Dᶜ.card → Fin r → ℂ) :
    normalization D h r * ∑ M, ∑ N, factor (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D j h t r s) M N * (coeff (Defect.clocks M) (G.omegaD t lam 0 q u) *
          coeff (Defect.clocks N) (B.omegaD s mu 0 w (u ∘ j))) =
      positionSign D m h t r s * coeff K (omega G B j lam mu 0 0 q w t s u) := by
  have hX : HasParity ((h + t) * (m + 1 + n)) (G.omegaD t lam 0 q u) := by
    refine hasParity_of_coeff_zero fun I hI => G.omegaD_degree t lam 0 q hu I fun hd => hI ?_
    have h2 : (h + t) * (m + 1 + n) = I.card + 2 * ((h + t) * n) := by
      rw [mul_add, ← hd]; ring
    rw [h2]
    exact neg_one_pow_congr (by simp [Nat.even_add])
  rw [omega, positionSign, sum_factor D j hX]

/-- **The value of the polynomial at the momenta** is the coefficient of the wedge of the two
plane-wave integrals. -/
theorem eval_jointPoly (hG : G.Connected) (hB : B.Connected) (hu : ∀ i, 0 < u i)
    (hA : G.IsResponse u A) (hE : B.IsResponse (u ∘ j) E) (K : Finset (Fin (m+1)))
    (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ) :
    normalization D h r * eval (momenta lam mu) (jointPoly D G B j u A E h t r s q w K) =
      positionSign D m h t r s * coeff K (omega G B j lam mu 0 0 q w t s u) := by
  have hv : ∀ i, 0 < (u ∘ j) i := fun i => hu (j i)
  rw [← sum_omega D G B j q w u hu]
  congr 1
  simp only [jointPoly, map_sum, map_mul, eval_C, eval_rename]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  rw [← G.eval_slotPoly hG t (Defect.clocks M) q hu hA lam,
    ← B.eval_slotPoly hB s (Defect.clocks N) w hv hE mu]
  rfl

end HTProof.Graph.Defect.Intrinsic
end
