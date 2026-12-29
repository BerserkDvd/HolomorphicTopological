module

public import HTProof.Fields.VariedKinetic

/-!
# The kinetic term as a variation of the test fields, for a theory with a defect

Layer D, for statement D8 of `SPEC.md`, section 7 (its part D1, that the vector field squares to
zero). The kinetic part `wickKinetic` of the anomaly of a bulk theory with a linear defect is the
sum over the connected graphs in which the test form `a` is replaced by its differential `da`. Let
`θ` be a new odd parameter, and let the test fields `φ` of the bulk and `ψ` of the defect be
replaced by `φ + θ dφ` and `ψ + θ dψ` (`varyBulk`, `varyLine`). Then

* the kinetic part for `φ` and `ψ` is minus the coefficient of `θ` in the effective action for the
  varied fields (`wickKinetic_eq`),
* the kinetic part for the varied fields has no term with `θ` (`wickKinetic_varied`).

The coefficient of `θ` is written on the left of the other parameters. For the graphs with one kind
of vertices both statements are in `VariedKinetic.lean`. This file adds the sum over the graphs with
bulk and defect vertices (`wickKinetic_mixed`, `wickKinetic_mixed_varied`).

The sums are compared word by word (`expansion_transfer`). Let `a` be the test form of a word of
letters for `φ` and `ψ`. The coefficient of `θ` in the test form for the varied fields is the grade
involution of `da`, since `θ` is moved past the differentials (`remainder_firstCoeff`). The fields
of the defect are extended to the bulk with a cut-off, and for them this holds only near the defect.
That is enough: their letters are at vertices on the defect (`right_marked`), and the amplitude
depends only on the test form at positions with these vertices on the defect (`testValue_congr`).

The signs are as follows. Let the graph have `N` position directions, and let `r_e` be the degree of
the propagator of the edge `e`, the dimension of the bulk or of the defect minus one. The integrand
is the coefficient of all differentials, of the positions and the times, in the product of the test
form with the forms of the edges, which have the degrees `r_e + 1`. So the amplitude depends only on
the component of the test form of degree `N - ∑ r_e`, and the grade involution of the test form
gives the sign `(-1)^(N + ∑ r_e)` (`testValue_involute`). The kinetic term of the graph is `(-1)^N`
times the amplitude of `da`. The signs agree (`mixedMaster_kineticSign`):

  `mixedMaster (-1)^N = - mixedOrder (-1)^(N + ∑ r_e)`.

The second statement holds since the second variation of a word is zero (`remainder_second`), that
is, since `d d = 0`. In it the signs of the graphs do not matter.
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann MeasureTheory TensorProduct
open scoped Classical

namespace Graph.Defect.Intrinsic

variable {n m k h t r s : ℕ}

/-- The number `N + ∑ (k_e + 1)` for `N` position directions and the degrees `k_e` of the forms of
the edges. It has the parity of `N + ∑ r_e` for the degrees `r_e = k_e - 1` of the propagators. The
amplitude depends only on the components of the test form whose degree has this parity. -/
abbrev testParity (D : Finset (Fin n)) (E : Finset (Fin m)) (h t r s : ℕ) : ℕ :=
  totalWidth D h t r s + ∑ e, reduced (edgeDegree E h t r s) e

/-- The sign of the kinetic term is minus the sign of the amplitude times that of the grade
involution. -/
theorem mixedMaster_kineticSign (D : Finset (Fin n)) (E : Finset (Fin m)) (h t r s : ℕ) :
    mixedMaster D E h t r s * (-1 : ℂ) ^ totalWidth D h t r s =
      -(mixedOrder D E h t r s * (-1) ^ testParity D E h t r s) := by
  rw [mixedMaster_eq, testParity, pow_add]
  ring

variable (D : Finset (Fin n)) (G : Graph n (m+1)) (E : Finset (Fin (m+1)))
  (q : Fin k → Fin (m+1) × Fin (h+r))

/-- The amplitude of a graph with bulk and defect vertices at the scale `L`, for the test form
`a`. -/
abbrev testValue (a : TestForm n (h+r) (t+s)) (L : ℝ) : ℂ :=
  value (density D G E h t r s q a Finset.univ) L

/-- The integrand of the amplitude at fixed positions and times, for the grade involution of the
test form. -/
theorem density_involute (a : TestForm n (h+r) (t+s)) {z : Points D h t r s (m+1)}
    (hz : z.2 ∈ posTimes (m+1)) :
    density D G E h t r s q (fun x => involute (a x)) Finset.univ z =
      (-1 : ℂ) ^ testParity D E h t r s * density D G E h t r s q a Finset.univ z := by
  have hp : HasParity (∑ e, edgeDegree E h t r s e) (product D G E h t r s 0 (ambient D z)) := by
    rw [product_parts]
    exact HasParity.prod fun e => (parts_parity D G (q := ambient D z) (hz e)).1.add
      (((hasParity_θ _).mul (parts_parity D G (q := ambient D z) (hz e)).2).congr
        (by simp [reduced, Nat.even_add]))
  have h1 : pullForm D (m+1) h t r s (involute (a (ambient D z).1)) *
        product D G E h t r s 0 (ambient D z) = (-1 : ℂ) ^ (∑ e, edgeDegree E h t r s e) •
          dilate (-1) (pullForm D (m+1) h t r s (a (ambient D z).1) *
            product D G E h t r s 0 (ambient D z)) := by
    rw [map_mul, hp, ← involute_eq_dilate, Pairing.Defect.Intrinsic.involute_pullForm,
      mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h2 : ∑ e, reduced (edgeDegree E h t r s) e = ∑ e, edgeDegree E h t r s e + (m+1) := by
    simp [reduced, Finset.sum_add_distrib]
  rw [density, density, h1, map_smul, output_top, coeff_dilate, Finset.card_univ, dir_card,
    testParity, h2, smul_eq_mul]
  change _ = (-1 : ℂ) ^ ((h+t)*n + (r+s)*Dᶜ.card + _) * _
  ring

/-- **The amplitude of the grade involution of a test form.** The amplitude depends only on the
components of the form whose degree has the parity `testParity`. -/
theorem testValue_involute (a : TestForm n (h+r) (t+s)) (L : ℝ) :
    testValue D G E q (fun x => involute (a x)) L =
      (-1 : ℂ) ^ testParity D E h t r s * testValue D G E q a L := by
  simp only [testValue, value, integratePos, ← integral_const_mul]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun τ hτ =>
    integral_congr_ae (.of_forall fun x => density_involute D G E q a (z := (x, τ))
      fun e => (hτ e trivial).1)

variable {D G E}

/-- The amplitude depends only on the values of the test form at the positions with the vertices of
`D` on the defect. -/
theorem testValue_congr {a b : TestForm n (h+r) (t+s)}
    (hab : ∀ y, a (merge D h t r s y) = b (merge D h t r s y)) (L : ℝ) :
    testValue D G E q a L = testValue D G E q b L :=
  congrArg (value · L) (funext fun z => by
    rw [density, density, show a (ambient D z).1 = b (ambient D z).1 from hab z.1])

/-- The sum of the amplitudes of finitely many test forms `A i`, with coefficients `c i` in a vector
space, depends only on `∑ i, A i ⊗ c i`. -/
theorem testValue_tensor (hg : G.Connected) (hD : D.Nonempty) (hu : Dᶜ.Nonempty)
    (he : E ⊆ G.edgeSet D) (hc : 0 < r+s) {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    {A : I → TestForm n (h+r) (t+s)} (hA : ∀ i, IsTestData (A i)) (c : I → V)
    (p : Module.Dual ℂ V) {L : ℝ} (hL : 0 < L) :
    p (∑ i, testValue D G E q (A i) L • c i) =
      testValue D G E q (fun x => Pairing.parameterCoeff p (∑ i, A i x ⊗ₜ[ℂ] c i)) L := by
  have h1 (i : I) := test_converges hg hD hu he hc q (hA i) Finset.univ
  have h2 (z : Points D h t r s (m+1)) : density D G E h t r s q (fun x =>
      Pairing.parameterCoeff p (∑ i, A i x ⊗ₜ[ℂ] c i)) Finset.univ z =
        ∑ i, p (c i) * density D G E h t r s q (A i) Finset.univ z := by
    simp only [density, map_sum, Pairing.parameterCoeff_tmul, map_smul, Finset.sum_mul,
      smul_mul_assoc, smul_eq_mul, Finset.mul_sum, mul_left_comm (p _)]
  have h3 : ∀ τ ∈ cube (m+1) L, integratePos (density D G E h t r s q (fun x =>
      Pairing.parameterCoeff p (∑ i, A i x ⊗ₜ[ℂ] c i)) Finset.univ) τ =
        ∑ i, p (c i) * integratePos (density D G E h t r s q (A i) Finset.univ) τ := by
    intro τ hτ
    simp only [integratePos, h2, ← integral_const_mul]
    exact integral_finsetSum _ fun i _ => ((h1 i).fibre fun e => (hτ e trivial).1).const_mul _
  have h4 : MeasurableSet (cube (m+1) L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [testValue, value, setIntegral_congr_fun h4 h3,
    integral_finsetSum _ fun i _ => ((h1 i).absolute hL).const_mul _]
  simp only [integral_const_mul, map_sum, map_smul, smul_eq_mul, testValue, value]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Graph.Defect.Intrinsic

namespace Pairing.Defect.Intrinsic
open Operator Koszul TestField Operator.PairingData
open Graph.Defect (JointSpace merge totalWidth)
open Graph.Defect.Intrinsic (Series mixedOrder mixedMaster mixedMaster_kineticSign testParity
  testValue testValue_congr testValue_involute testValue_tensor)

section Words
variable {ι σ J J' R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype J'] [Ring R]
  [Algebra ℂ R] {odd : ι → Bool} {h t r s n m k : ℕ} {φ : TestField odd (h+r) (t+s) σ J}
  {Φ : TestField odd (h+r) (t+s) (Unit ⊕ₗ σ) J'}

section Amplitudes
variable {u : ℕ} {D : Finset (Fin n)} {a : Fin k → ι} {w : Fin k → Fin n}
  (hv : ∀ y i, VariesAt φ Φ (a i) (merge D h t r s y (w i))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty)
  (hk : 0 < k) (l : List (Fin k × Fin (h+r))) {B : Graph n (m+1)} (hB : B.Connected)
  {E : Finset (Fin (m+1))} (he : E ⊆ B.edgeSet D) (hc : 0 < r+s)
  (q : Fin u → Fin (m+1) × Fin (h+r)) {L : ℝ} (hL : 0 < L)
include hv hD hu hk hB he hc hL

/-- The coefficient of `θ` in the amplitudes of a word of letters `a i` at the vertices `w i` is the
amplitude of the differential of the test form, with the sign of `testParity`. The letters have to
vary along their differentials only at positions with the vertices of `D` on the defect. -/
theorem testValue_firstCoeff :
    ∑ j, testValue D B E q (Φ.remainderForm a j w l) L • firstCoeff σ (Φ.coefficient a j) =
      (-1 : ℂ) ^ testParity D E h t r s • ∑ j, testValue D B E q
        (Form.d (posFrame _ _ _) (φ.remainderForm a j w l)) L • φ.coefficient a j := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_)
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul,
    testValue_tensor q hB hD hu he hc (fun j => Φ.remainder_test a j hk w l) _ p hL,
    testValue_tensor q hB hD hu he hc (fun j => (φ.remainder_test a j hk w l).d) _ p hL,
    ← testValue_involute]
  refine testValue_congr q (fun y => ?_) L
  rw [remainder_firstCoeff a w l _ (hv y)]
  simp only [map_sum, parameterCoeff_tmul, map_smul]

/-- The amplitudes of the differentials of the test forms of `Φ` have no term with `θ`. -/
theorem testValue_second :
    ∑ j, testValue D B E q (Form.d (posFrame _ _ _) (Φ.remainderForm a j w l)) L •
      firstCoeff σ (Φ.coefficient a j) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
  rw [testValue_tensor q hB hD hu he hc (fun j => (Φ.remainder_test a j hk w l).d) _ p hL,
    testValue_congr (b := fun _ => 0) q (fun y => by
      rw [remainder_second a w l _ (hv y) hk, map_zero]) L]
  simp [testValue, Graph.Defect.value, Graph.Defect.integratePos, Graph.Defect.Intrinsic.density]

end Amplitudes

section Sums
variable {D : Finset (Fin (n+1))} {a : Fin k → ι} {w : Fin k → Fin (n+1)}
  (hv : ∀ y i, VariesAt φ Φ (a i) (merge D h t r s y (w i))) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
  (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (c : R) {B : Graph (n+1) m} (hB : B.Connected) (hk : 0 < k)
  {E : Finset (Fin m)} (he : E ⊆ B.edgeSet D) (q : List (Fin m × Fin (h+r)))
  (l : List (Fin k × Fin (h+r)))

/-- The kinetic term of a graph with edges, for a word of letters: the amplitude of the differential
of the test form, with the sign `(-1)^N` for `N` position directions. -/
theorem edgeWord_kineticSum {B : Graph (n+1) (m+1)} (hB : B.Connected) {E : Finset (Fin (m+1))}
    (he : E ⊆ B.edgeSet D) (q : List (Fin (m+1) × Fin (h+r))) (L : ℝ) :
    Series.eval (fun d => d.kineticSum L) (edgeWord φ D hD hu a w c B hB hk E he q l) =
      (-1 : ℂ) ^ totalWidth D h t r s • ∑ j, testValue D B E q.get
        (Form.d (posFrame _ _ _) (φ.remainderForm a j w l)) L • (φ.coefficient a j ⊗ₜ[ℂ] c) := by
  simp only [edgeWord, map_sum, Series.eval, Finsupp.lsum_single, Finset.smul_sum, smul_smul]
  rfl

include hv hc hL

/-- The kinetic term of a graph with bulk and defect vertices, for a word of letters, with the sign
`mixedMaster`. It is minus the coefficient of `θ` in the amplitude for the varied test field `Φ`,
with the sign `mixedOrder`. -/
theorem edgeWord_kinetic : mixedMaster D E h t r s •
      Series.eval (fun d => d.kineticSum L) (edgeWord φ D hD hu a w c B hB hk E he q l) =
    -(mixedOrder D E h t r s •
      firstPart σ R ((edgeWord Φ D hD hu a w c B hB hk E he q l).effective L)) := by
  cases m with
  | zero => simp [edgeWord, Series.effective]
  | succ m =>
    have h1 := congrArg (· ⊗ₜ[ℂ] c) (testValue_firstCoeff hv hD hu hk l hB he hc q.get hL)
    simp only [sum_tmul, ← smul_tmul'] at h1
    have h2 : firstPart σ R ((edgeWord Φ D hD hu a w c B hB hk E he q l).effective L) =
        ∑ j, testValue D B E q.get (Φ.remainderForm a j w l) L •
          (firstCoeff σ (Φ.coefficient a j) ⊗ₜ[ℂ] c) := by
      simp only [edgeWord, Series.effective, map_sum, Series.eval, Finsupp.lsum_single,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.rTensor_tmul]
      rfl
    rw [edgeWord_kineticSum, h2, h1, smul_smul, smul_smul, mixedMaster_kineticSign, neg_smul]

/-- The kinetic term for `Φ` of a graph with bulk and defect vertices has no term with `θ`. -/
theorem edgeWord_second : firstPart σ R
    (Series.eval (fun d => d.kineticSum L) (edgeWord Φ D hD hu a w c B hB hk E he q l)) = 0 := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    have h1 := congrArg (· ⊗ₜ[ℂ] c) (testValue_second hv hD hu hk l hB he hc q.get hL)
    simp only [sum_tmul, ← smul_tmul', zero_tmul] at h1
    rw [edgeWord_kineticSum, map_smul]
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, h1, smul_zero]

end Sums

end Words

section Transfer
variable {ι κ σ σ' J J' R V : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [LinearOrder σ']
  [Fintype σ'] [Fintype J'] [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] {h t r s : ℕ}
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (Φ : TestField G.odd (h+r) (t+s) σ' J') (Ψ : TestField A.odd h t σ' J')
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- Let the vertices carry a tuple of terms of the two couplings. Then the letters of the fields of
the defect are at vertices on the defect. -/
theorem right_marked {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    let x := Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e
    ∀ j, (JetWord.labels x j).isRight → JetWord.owner x j ∈ marked e := by
  have h1 (i : B.Index ⊕ Y.Index) (j) : ((Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word)
      i).label j).isRight → i.isRight := by
    rcases i with i | i
    exacts [fun hi => hi, fun _ => rfl]
  exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 _ _ hj⟩

/-- Two linear functions `f` and `f'` of the sums over graphs with bulk and defect vertices, with
the signs `χ` and `χ'`, agree on the sums for the test fields `φ, ψ` and `Φ, Ψ` if they agree on
every word in which the letters of the fields of the defect are at vertices on the defect. -/
theorem expansion_transfer {f : Mixed h t r s σ R →ₗ[ℂ] V} {f' : Mixed h t r s σ' R →ₗ[ℂ] V}
    {χ χ' : Orientation}
    (hf : ∀ {n m k : ℕ} (D : Finset (Fin (n+1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty)
      (a : Fin k → ι ⊕ κ) (w : Fin k → Fin (n+1)) (_ : ∀ i, (a i).isRight → w i ∈ D) (c : R)
      (C : Graph (n+1) m) (hC : C.Connected) (hk : 0 < k) (E : Finset (Fin m))
      (he : E ⊆ C.edgeSet D) (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))),
      χ D C E • f (edgeWord (ambientTest G A φ ψ) D hD hu a w c C hC hk E he q l) =
        χ' D C E • f' (edgeWord (ambientTest G A Φ Ψ) D hD hu a w c C hC hk E he q l)) (b : ℕ) :
    f (expansion φ ψ B Y χ b) = f' (expansion Φ Ψ B Y χ' b) := by
  have h1 {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) :
      f (tuple φ ψ B Y χ e) = f' (tuple Φ Ψ B Y χ' e) := by
    unfold tuple
    split_ifs with hd
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold term
      split_ifs with hp
      · have h2 := right_marked B Y e
        simp only [polynomial, map_smul, map_sum, mul_comm (χ _ _ _), mul_comm (χ' _ _ _), mul_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [smul_comm (χ _ _ _), smul_comm (χ' _ _ _)]
        exact congrArg (_ • ·) (congrArg (_ • ·) (hf _ _ _ _ _ (fun i => h2 _) _ _ _ _ _ _ _ _))
      · rw [map_zero, map_zero]
    · rw [map_zero, map_zero]
  simp only [expansion, order, map_sum, map_smul, h1]

end Transfer

section Kinetic
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- At the positions of a graph with bulk and defect vertices every letter varies along its
differential, if the letters of the fields of the defect are at vertices on the defect. -/
theorem varies_mixed {n k : ℕ} {D : Finset (Fin n)} {a : Fin k → ι ⊕ κ} {w : Fin k → Fin n}
    (ha : ∀ i, (a i).isRight → w i ∈ D) (y : JointSpace n Dᶜ.card h t r s) (i : Fin k) :
    VariesAt (ambientTest G A φ ψ) (ambientTest G A (varyBulk φ) (varyLine r s ψ)) (a i)
      (merge D h t r s y (w i)) :=
  variesAt_ambient φ ψ fun hi => Graph.Defect.on_ambient (m := 0) D (y, 0) _ (ha i hi)

include hc in
/-- **The kinetic part, graphs with bulk and defect vertices**: minus the variation of the sum over
these graphs in the action. -/
theorem wickKinetic_mixed (b : ℕ) {L : ℝ} (hL : 0 < L) :
    Series.eval (fun d => d.kineticSum L) (expansion φ ψ B Y (masterOrientation h t r s) b) =
      -firstPart σ R ((expansion (varyBulk φ) (varyLine r s ψ) B Y (wickOrientation h t r s)
        b).effective L) := by
  refine expansion_transfer φ ψ (varyBulk φ) (varyLine r s ψ) B Y
    (f := Series.eval fun d => d.kineticSum L)
    (f' := -(firstPart σ R ∘ₗ Series.eval fun d => Graph.Defect.value d.density L))
    (χ := masterOrientation h t r s) (χ' := wickOrientation h t r s) ?_ b
  intro n m k D hD hu a w ha c C hC hk E he q l
  rw [LinearMap.neg_apply, smul_neg]
  exact edgeWord_kinetic (varies_mixed φ ψ ha) hc hL hD hu c hC hk he q l

include hc in
/-- The kinetic part for the varied test fields has no term with `θ`. This is the part for the
graphs with bulk and defect vertices, with arbitrary signs `χ`. -/
theorem wickKinetic_mixed_varied (χ : Orientation) (b : ℕ) {L : ℝ} (hL : 0 < L) :
    firstPart σ R (Series.eval (fun d => d.kineticSum L)
      (expansion (varyBulk φ) (varyLine r s ψ) B Y χ b)) = 0 := by
  refine (expansion_transfer φ ψ (varyBulk φ) (varyLine r s ψ) B Y (f := 0) (χ := χ) (χ' := χ)
    (f' := firstPart σ R ∘ₗ Series.eval fun d => d.kineticSum L) ?_ b).symm
  intro n m k D hD hu a w ha c C hC hk E he q l
  have h1 := edgeWord_second (varies_mixed φ ψ ha) hc hL hD hu c hC hk he q l
  rw [LinearMap.comp_apply, h1, LinearMap.zero_apply]

/-- **The kinetic part of the anomaly is a variation of the action**: it is minus the coefficient of
`θ` in the action for the test fields `φ + θ dφ` and `ψ + θ dψ`. The assumptions `hG` and `hA` enter
only through the definition of the action. -/
theorem wickKinetic_eq {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    wickKinetic φ ψ B Y b L =
      -firstPart σ R (wickAction (varyBulk φ) (varyLine r s ψ) B Y hG hA hd hc L) :=
  wickKinetic_of_mixed φ ψ B Y hG hA hd hc hL hb
    (by rw [wickKinetic_mixed hc φ ψ B Y b hL, independent _ _ B Y _ hb P.nil])

/-- **The second variation along the differentials is zero**: the kinetic part for the test fields
`φ + θ dφ` and `ψ + θ dψ` has no term with `θ`. -/
theorem wickKinetic_varied (hd : 0 < h+t) (hc : 0 < r+s) (b : ℕ) {L : ℝ} (hL : 0 < L) :
    firstPart σ R (wickKinetic (varyBulk φ) (varyLine r s ψ) B Y b L) = 0 :=
  (firstPart_wickKinetic φ ψ B Y hd hc b hL).trans (wickKinetic_mixed_varied hc φ ψ B Y _ b hL)

end Kinetic

end Pairing.Defect.Intrinsic
end HTProof
end
