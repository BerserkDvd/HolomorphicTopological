module

public import HTProof.Universal.GraphSplitResponse

/-!
# The two actions on a scalar quotient jet

Layer U, statement U8(d). Exterior letters act by the ordinary quotient
moment. An inner letter acts by a position derivative minus the signed
sum of exterior y insertions. Each shift derivative represents minus y.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex

variable {n M s r a b H T k : ℕ} {G : Graph (n + 1) M} (S : G.Split s r a b)
  {u : Fin a → ℝ} {τ : Fin b → ℝ}
  {B : Fin a → Fin s → ℂ} {D : Fin b → Fin r → ℂ}

theorem sum_limitResponse (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (e : Fin M) (ℓ : Fin n → ℂ) :
    ∑ v, S.limitResponse B D e v * ℓ v = S.limitCurrent B D ℓ e := by
  let out : Fin b → (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    fun j => ∑ w, D j w • LinearMap.proj (S.vout w)
  let inn : Fin a → (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    fun i => ∑ v, B i v • (LinearMap.proj (S.vin v) -
      ∑ j, (G.incidence (S.eout j) (S.vin v) : ℂ) • out j)
  let L := Sum.elim inn out (S.edge e)
  have hL (x) : L x = S.limitCurrent B D x e := by
    unfold L limitCurrent
    cases S.edge e <;> simp [inn, out, LinearMap.sum_apply]
  have h := congrArg L ((Pi.basisFun ℂ (Fin n)).sum_repr ℓ)
  rw [map_sum] at h
  rw [← hL, ← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, hL]
  simp [limitResponse, Pi.basisFun_apply]

theorem quotientJet_eout (R : Finset (Fin M × Fin T)) (τ : Fin b → ℝ)
    (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (q : Fin (k + 1) → Fin M × Fin H) (j : Fin b) (hj : (q 0).1 = S.eout j)
    (f : (Fin (n + 1) → Space H T) → ℂ) :
    S.quotientJet R τ (S.limitResponse B D) (k + 1) q f =
      ∑ w : Fin r, D j w * S.quotientJet R τ (S.limitResponse B D) k (Fin.tail q)
        (wirt (S.vout w).castSucc (q 0).2 f) := by
  rw [quotientJet, hj, S.sum_limitResponse]
  simp only [limitCurrent, eout, Equiv.apply_symm_apply, Sum.elim_inr]

theorem quotientJet_ein (R : Finset (Fin M × Fin T)) (τ : Fin b → ℝ)
    (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ)
    (q : Fin (k + 1) → Fin M × Fin H) (i : Fin a) (hi : (q 0).1 = S.ein i)
    (f : (Fin (n + 1) → Space H T) → ℂ) :
    S.quotientJet R τ (S.limitResponse B D) (k + 1) q f =
      ∑ v : Fin s, B i v *
        (S.quotientJet R τ (S.limitResponse B D) k (Fin.tail q) (wirt (S.vin v).castSucc (q 0).2 f) -
          ∑ j : Fin b, (G.incidence (S.eout j) (S.vin v) : ℂ) *
            S.quotientJet R τ (S.limitResponse B D) (k + 1)
              (Fin.cons (α := fun _ => Fin M × Fin H) (S.eout j, (q 0).2) (Fin.tail q)) f) := by
  conv_lhs => rw [quotientJet, hi, S.sum_limitResponse]
  simp only [limitCurrent, ein, Equiv.apply_symm_apply, Sum.elim_inl]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.quotientJet_eout _ _ _ _ _ j (by simp)]
  simp

variable {f : (Fin (n + 1) → Space H T) → ℂ} {v : Fin (n + 1)}

theorem restrictTest_wirt (hf : Differentiable ℝ f) (j : Fin r) (c : Fin H) :
    S.restrictTest (wirt (S.vout j).castSucc c f) = wirt j.castSucc c (S.restrictTest f) := by
  let A : (Fin (r + 1) → Space H T) →L[ℝ] (Fin (n + 1) → Space H T) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (outIdx S.vert i)
  have he (z : Space H T) : A (Pi.single j.castSucc z) = Pi.single (S.vout j).castSucc z := by
    funext w
    change (Pi.single j.castSucc z : Fin (r + 1) → Space H T) (outIdx S.vert w) = _
    induction w using Fin.lastCases with
    | last => simp
    | cast w =>
      rw [outIdx_castSucc]
      have hh : w = S.vout j ↔ S.vert w = Sum.inr j := by simp [vout, Equiv.eq_symm_apply]
      simp only [Pi.single_apply, Fin.castSucc_inj, hh]
      cases S.vert w <;> simp [(Fin.castSucc_lt_last j).ne']
  funext x
  have h : fderiv ℝ (S.restrictTest f) x = (fderiv ℝ f (A x)).comp A :=
    ((hf _).hasFDerivAt.comp x A.hasFDerivAt).fderiv
  rw [wirt, h]
  simp only [ContinuousLinearMap.comp_apply, he]
  rfl

/-- After the inner letters have been removed, the remaining word gives
exactly the corresponding quotient moment of the restricted test. -/
theorem quotientJet_outer_word (hout : S.outer.Connected) (hτ : ∀ j, 0 < τ j)
    (B : Fin a → Fin s → ℂ) (hD : S.outer.IsResponse τ D)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (R : Finset (Fin M × Fin T)) (q : Fin k → Fin b × Fin H) :
    S.quotientJet R τ (S.limitResponse B D) k (Prod.map S.eout id ∘ q) f =
      S.outer.testMoment (S.restrictTest f) q (S.outR R) τ := by
  induction k generalizing f with
  | zero =>
    rw [quotientJet]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    rw [S.quotientJet_eout _ _ _ _ _ (q 0).1 rfl, S.outer.testMoment_succ hD hτ
      (S.outer.lift_tame hout hτ (S.enveloped_restrictTest hf))]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := ih (hf.wirt (S.vout w).castSucc (q 0).2) (Fin.tail q)
    rw [S.restrictTest_wirt hf.differentiable] at h
    exact congrArg (D (q 0).1 w * ·) h

end HTProof.Graph.Split
