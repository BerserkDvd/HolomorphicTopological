module

public import HTProof.Universal.GraphSplitOperators
public import HTProof.Universal.GraphDiagonalJet

/-!
# The mixed polynomial symbol of a scalar collision

Layer U, statement U8(d). The two alphabets stand for derivatives of
the test and derivatives in the exterior shifts. A shift derivative
inserts minus y. Keep the latter sign in the functional, so that the
inner momentum substitution is exactly the signed incidence sum of U7.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology MvPolynomial

variable {n M s r a b H T k : ℕ}

theorem Graph.testMoment_perm (G : Graph (n + 1) M) (f : (Fin (n + 1) → Space H T) → ℂ)
    {l l' : List (Fin M × Fin H)} (h : l.Perm l') (R : Finset (Fin M × Fin T))
    (t : Fin M → ℝ) :
    G.testMoment f l.get R t = G.testMoment f l'.get R t := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  let Y := fun i : Fin M × Fin H => yCoord i.2 (G.lift.anchoredEdgeMap i.1 (x,t))
  have he (w : List (Fin M × Fin H)) : (w.map Y).prod = ∏ j, Y (w.get j) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have hp := (h.map Y).prod_eq
  rw [he, he] at hp
  simp only [Graph.ysProd, show (∏ i, yCoord (l.get i).2
    (G.lift.anchoredEdgeMap (l.get i).1 (x,t))) = _ from hp]
  rfl

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)
  (R : Finset (Fin M × Fin T)) {τ : Fin b → ℝ}
  {D : Fin b → Fin r → ℂ} {v : Fin (n + 1)}
  {f : (Fin (n + 1) → Space H T) → ℂ}

abbrev Letters (n b H : ℕ) := (Fin n × Fin H) ⊕ (Fin b × Fin H)

noncomputable def wordAction (τ : Fin b → ℝ) (f : (Fin (n + 1) → Space H T) → ℂ)
    (l : List (Letters n b H)) :=
  let q := l.filterMap Sum.getRight?
  (-1 : ℂ) ^ q.length * S.outer.testMoment
    (S.restrictTest (wirtWord (l.filterMap Sum.getLeft?) f)) q.get (S.outR R) τ

theorem wordAction_perm (τ : Fin b → ℝ)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    {l l' : List (Letters n b H)} (h : l.Perm l') :
    S.wordAction R τ f l = S.wordAction R τ f l' := by
  have hq := h.filterMap Sum.getRight?
  simp only [wordAction, hq.length_eq, hf.wirtWord_perm (h.filterMap Sum.getLeft?)]
  rw [S.outer.testMoment_perm _ hq]

noncomputable def mixedJet (τ : Fin b → ℝ) (f : (Fin (n + 1) → Space H T) → ℂ) :
    Module.Dual ℂ (MvPolynomial (Letters n b H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d => S.wordAction R τ f (Finsupp.toMultiset d).toList

theorem mixedJet_monomial (τ : Fin b → ℝ) (f : (Fin (n + 1) → Space H T) → ℂ)
    (d : Letters n b H →₀ ℕ) :
    S.mixedJet R τ f (monomial d 1) = S.wordAction R τ f (Finsupp.toMultiset d).toList := by
  unfold mixedJet
  exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

theorem mixedJet_X_monomial (τ : Fin b → ℝ)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (i : Letters n b H) (d : Letters n b H →₀ ℕ) :
    S.mixedJet R τ f (X i * monomial d 1) =
      S.wordAction R τ f (i :: (Finsupp.toMultiset d).toList) := by
  rw [X, monomial_mul_monomial, mul_one, mixedJet_monomial]
  apply S.wordAction_perm R τ hf
  rw [← Multiset.coe_eq_coe]
  change _ = i ::ₘ (↑(Finsupp.toMultiset d).toList : Multiset _)
  rw [Multiset.coe_toList, Multiset.coe_toList, map_add, Finsupp.toMultiset_single,
    one_smul, Multiset.singleton_add]

theorem mixedJet_position (τ : Fin b → ℝ)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (i : Fin n × Fin H) (P : MvPolynomial (Letters n b H) ℂ) :
    S.mixedJet R τ f (X (Sum.inl i) * P) =
      S.mixedJet R τ (wirt i.1.castSucc i.2 f) P := by
  suffices h : S.mixedJet R τ f ∘ₗ LinearMap.mulLeft ℂ (X (Sum.inl i)) =
      S.mixedJet R τ (wirt i.1.castSucc i.2 f) from DFunLike.congr_fun h P
  refine (basisMonomials _ ℂ).ext fun d => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_basisMonomials,
    S.mixedJet_X_monomial R τ hf, mixedJet_monomial]
  rfl

theorem wordAction_shift (hout : S.outer.Connected) (hτ : ∀ j, 0 < τ j)
    (hD : S.outer.IsResponse τ D)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (i : Fin b × Fin H) (l : List (Letters n b H)) :
    S.wordAction R τ f (Sum.inr i :: l) = - ∑ j, D i.1 j *
      S.wordAction R τ (wirt (S.vout j).castSucc i.2 f) l := by
  let p := l.filterMap Sum.getLeft?
  let q := l.filterMap Sum.getRight?
  have hw : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) (wirtWord p f) := by
    unfold p
    generalize l.filterMap Sum.getLeft? = l'
    induction l' generalizing f with
    | nil => exact hf
    | cons i l ih => exact ih (hf.wirt i.1.castSucc i.2)
  have hc (j : Fin r) :
      wirt j.castSucc i.2 (S.restrictTest (wirtWord p f)) =
        S.restrictTest (wirtWord p (wirt (S.vout j).castSucc i.2 f)) := by
    rw [← S.restrictTest_wirt hw.differentiable]
    have h := hf.wirtWord_perm (List.perm_append_singleton (S.vout j, i.2) p)
    simp only [wirtWord, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    exact congrArg S.restrictTest h
  change (-1 : ℂ) ^ (q.length + 1) * S.outer.testMoment (S.restrictTest (wirtWord p f))
    (i :: q).get (S.outR R) τ = _
  rw [S.outer.testMoment_succ hD hτ (S.outer.lift_tame hout hτ (S.enveloped_restrictTest hw)),
    pow_succ, mul_neg_one, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : (i :: q).get 0 = i := rfl
  rw [h0, hc, mul_left_comm]
  rfl

theorem mixedJet_shift (hout : S.outer.Connected) (hτ : ∀ j, 0 < τ j)
    (hD : S.outer.IsResponse τ D)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (i : Fin b × Fin H) (P : MvPolynomial (Letters n b H) ℂ) :
    S.mixedJet R τ f (X (Sum.inr i) * P) = - ∑ j, D i.1 j *
      S.mixedJet R τ (wirt (S.vout j).castSucc i.2 f) P := by
  have h : S.mixedJet R τ f ∘ₗ LinearMap.mulLeft ℂ (X (Sum.inr i)) =
      - ∑ j, D i.1 j • S.mixedJet R τ (wirt (S.vout j).castSucc i.2 f) := by
    refine (basisMonomials _ ℂ).ext fun d => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, coe_basisMonomials,
      S.mixedJet_X_monomial R τ hf, mixedJet_monomial]
    exact S.wordAction_shift R hout hτ hD hf _ _
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using DFunLike.congr_fun h P

/-- On inner edges substitute the position derivative plus the signed
exterior shift derivatives. The scalar moment contains positive y factors,
so an exterior y contributes minus the corresponding shift derivative. -/
noncomputable def letterSymbol (B : Fin a → Fin s → ℂ) (p : Fin M × Fin H) :
    MvPolynomial (Letters n b H) ℂ :=
  Sum.elim (fun i => ∑ w, C (B i w) *
      (X (Sum.inl (S.vin w, p.2)) + ∑ j : Fin b,
        C (G.incidence (S.eout j) (S.vin w) : ℂ) * X (Sum.inr (j, p.2))))
    (fun j => -X (Sum.inr (j, p.2))) (S.edge p.1)

theorem mixedJet_letterSymbol (hout : S.outer.Connected) (hτ : ∀ j, 0 < τ j)
    (B : Fin a → Fin s → ℂ) (hD : S.outer.IsResponse τ D)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (p : Fin M × Fin H) (P : MvPolynomial (Letters n b H) ℂ) :
    S.mixedJet R τ f (S.letterSymbol B p * P) =
      ∑ w, S.limitResponse B D p.1 w * S.mixedJet R τ (wirt w.castSucc p.2 f) P := by
  rw [S.sum_limitResponse]
  unfold letterSymbol limitCurrent
  cases S.edge p.1 with
  | inr j =>
    simp only [Sum.elim_inr, neg_mul, map_neg, S.mixedJet_shift R hout hτ hD hf, neg_neg]
  | inl i =>
    simp only [Sum.elim_inl, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc, C_mul', map_smul, smul_eq_mul, add_mul, map_add,
      S.mixedJet_position R τ hf, Finset.sum_mul, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, C_mul', map_smul, smul_eq_mul, S.mixedJet_shift R hout hτ hD hf, mul_neg]

theorem mixedJet_product (hout : S.outer.Connected) (hτ : ∀ j, 0 < τ j)
    (B : Fin a → Fin s → ℂ) (hD : S.outer.IsResponse τ D)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (q : Fin k → Fin M × Fin H) :
    S.mixedJet R τ f (∏ i, S.letterSymbol B (q i)) =
      S.quotientJet R τ (S.limitResponse B D) k q f := by
  induction k generalizing f with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, show (1 : MvPolynomial (Letters n b H) ℂ) = monomial 0 1 by simp [monomial_zero'], mixedJet_monomial,
      quotientJet]
    rw [Finsupp.toMultiset_zero, Multiset.toList_zero]
    change (-1 : ℂ) ^ 0 * S.outer.testMoment (S.restrictTest f)
      ([] : List (Fin b × Fin H)).get (S.outR R) τ = _
    rw [pow_zero, one_mul]
    exact congrArg (fun z : Fin 0 → Fin b × Fin H =>
      S.outer.testMoment (S.restrictTest f) z (S.outR R) τ) (Subsingleton.elim _ _)
  | succ k ih =>
    rw [Fin.prod_univ_succ, S.mixedJet_letterSymbol R hout hτ B hD hf, quotientJet]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (S.limitResponse B D (q 0).1 i * ·) (ih (hf.wirt _ _) (Fin.tail q))

/-- **Mixed scalar limit in the variables of U8(d).** Only the inner
response occurs in the polynomial. All dependence on exterior times
is in the quotient moments of differentiated, restricted tests. -/
theorem tendsto_testMoment_symbol (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hg : G.Connected) {u : Fin a → ℝ} {B : Fin a → Fin s → ℂ} (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (q : Fin k → Fin M × Fin H) :
    Tendsto (fun ε : ℝ => ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ *
      G.testMoment f q R (S.mergeT (fun i => ε ^ 2 * u i) τ)) (𝓝[>] 0)
      (𝓝 (S.inner.sMoment H (S.inR R) u * S.mixedJet R τ f
        (∏ i, S.letterSymbol B (q i)))) := by
  obtain ⟨D, hD⟩ := S.outer.exists_response hout hτ
  rw [S.mixedJet_product R hout hτ B hD hf]
  exact S.tendsto_testMoment hin hout hg hu hτ hB hD hf q R

end Graph.Split

end HTProof
