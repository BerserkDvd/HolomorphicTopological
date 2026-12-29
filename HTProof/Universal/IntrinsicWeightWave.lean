module

public import HTProof.Universal.IntrinsicWeightSymbol
public import HTProof.Universal.IntrinsicTight

/-!
# The convergent integral of a graph with bulk and defect vertices

Layer U, statement U6 for section 7 of `SPEC.md`. The integral `planeWeight` of a graph `G` is built
from two plane-wave integrals over positions, wedged before the integration over the times modulo
scaling: that of `G` in the tangential directions, with the last vertex at the origin, and that of
the bulk edges in the normal directions, with all defect vertices at the origin.

* `omega_wave`: at fixed times the wedge is one integral of a plane wave against the propagators of
  all edges in their order, restricted to the defect. The factor is the constant `weightConst`,
  which is a sign times `π^(-h)` (`weightConst_eq`).
* `weight_integrable`: the integral over the times converges absolutely for every connected graph
  which meets the defect and the bulk. There is no hypothesis on the rank of the graph: without it
  the integrand vanishes.
* `planeWeight_zero`: the integral vanishes unless the graph is tight.
* `weightPoly`, `eval_weightPoly`: as a function of the momenta the integral is a homogeneous
  polynomial.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory MvPolynomial
open scoped Classical

section Wave

variable {n m k l h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m)

/-- The coefficient of the propagators of all edges, in their order, at the degree `K` in the times
and the top degree in the positions, with the volume at the last vertex in front. The last vertex
has tangential position zero. -/
def waveCoeff (h t r s : ℕ) (K : Finset (Fin m)) (z : JointSpace n Dᶜ.card h t r s) (τ : Times m) :
    ℂ :=
  coeff (output D h t r s K) (leftTest D m r s (lastSet n h t) *
    product D G (G.edgeSet D) h t r s 0 (ambient D ((anchorPos n h t z.1, z.2), τ)))

theorem waveCoeff_eq (K : Finset (Fin m)) (z : JointSpace n Dᶜ.card h t r s) {τ : Times m}
    (hτ : ∀ e, 0 < τ e) : waveCoeff D G h t r s K z τ =
      phase D G h t r s (List.finRange m) * rootFactor n h t *
        ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s)
          (normalDir D (clocks D G) h t r s) M N *
          ((coeff (Defect.clocks M) ∘ₗ fibreMap n m h t) (G.anchoredForm 0 0 (z.1, τ)) *
            (coeff (Defect.clocks N) ∘ₗ fibreMap Dᶜ.card (G.edgeSet D)ᶜ.card r s)
              ((G.contract D).anchoredForm 0 0 (z.2, τ ∘ clocks D G))) := by
  have he := expand (j := clocks D G) (S := output D h t r s K) (left_inj D)
    (normal_injective D (clocks D G)) (output_left D K) (fun v i => output_right D K v i)
    (fun v i k => left_pos D v i (includeTimes (clocks D G) k)) (right_pos D) (fun _ => rfl)
    (posEmbed (monomial (lastSet n h t)) * G.lift.anchoredForm 0 0 (anchorPos n h t z.1, τ))
    ((G.contract D).anchoredForm 0 0 (z.2, τ ∘ clocks D G))
  have h1 (K : Finset (Fin m)) : (coeff K ∘ₗ fibreMap (n+1) m h t)
      (posEmbed (monomial (lastSet n h t)) * G.lift.anchoredForm 0 0 (anchorPos n h t z.1, τ)) =
      rootFactor n h t * (coeff K ∘ₗ fibreMap n m h t) (G.anchoredForm 0 0 (z.1, τ)) := by
    rw [← relabel_anchored G z.1 hτ, ← functional_last]
    rfl
  rw [waveCoeff, restrict_zero D G (((anchorPos n h t z.1, z.2), τ) : Points D h t r s m) hτ,
    leftTest, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc (Grassmann.ext _ _), ← map_mul, he]
  simp only [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => by ring

/-- The plane waves in the tangential and the normal positions, with the factors of the derivatives
in the shifts, times the coefficient of the propagators. -/
def waveDensity (h t r s : ℕ) (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r) (K : Finset (Fin m))
    (z : JointSpace n Dᶜ.card h t r s) (τ : Times m) : ℂ :=
  planeWave lam ((z.1, τ) : GraphSpace n m h t) *
    planeWave mu ((z.2, τ ∘ clocks D G) : GraphSpace Dᶜ.card (G.edgeSet D)ᶜ.card r s) *
    (G.zFactor q (z.1, τ) * (G.contract D).zFactor w (z.2, τ ∘ clocks D G)) *
    waveCoeff D G h t r s K z τ

theorem anchored_wave {p b : ℕ} (B : Graph (p+1) b) (mu : Fin p → Fin r → ℂ)
    (x : GraphSpace p b r s) : B.anchoredForm mu 0 x = planeWave mu x • B.anchoredForm 0 0 x := by
  have h1 : planeWave (0 : Fin p → Fin r → ℂ) x = 1 := by simp [planeWave]
  simp only [anchoredForm, Pi.mul_apply, Form.ofFun, h1, map_one, one_mul, Algebra.smul_def]

/-- A coefficient of the plane-wave form of a graph `B`, with the factors of the derivatives in the
shifts, as a function of the positions. -/
def insertDensity {p b c : ℕ} (B : Graph (p+1) b) (mu : Fin p → Fin r → ℂ)
    (w : Fin c → Fin b × Fin r) (U : Finset (Fin b)) (τ : Times b) (y : Positions p r s) : ℂ :=
  B.zFactor w (y, τ) * (coeff U ∘ₗ fibreMap p b r s) (B.anchoredForm mu 0 (y, τ))

theorem insert_integrable {p b c : ℕ} {B : Graph (p+1) b} (hB : B.Connected)
    (mu : Fin p → Fin r → ℂ) (w : Fin c → Fin b × Fin r) (U : Finset (Fin b)) {τ : Times b}
    (hτ : ∀ e, 0 < τ e) :
    Integrable (insertDensity B mu w U τ : Positions p r s → ℂ) volume :=
  (B.gauss1_insert hB mu 0 (coeff U ∘ₗ fibreMap p b r s) w).integrable_fibre (μ := volume) hτ

variable (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
  (q : Fin k → Fin m × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)

/-- The density is a sum over the monomials of the two frames of products of a function of the
tangential positions and one of the normal positions. -/
theorem waveDensity_sum (K : Finset (Fin m)) (z : JointSpace n Dᶜ.card h t r s) {τ : Times m}
    (hτ : ∀ e, 0 < τ e) : waveDensity D G h t r s lam mu q w K z τ =
      phase D G h t r s (List.finRange m) * rootFactor n h t *
        ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s)
          (normalDir D (clocks D G) h t r s) M N * (insertDensity G lam q (Defect.clocks M) τ z.1 *
            insertDensity (G.contract D) mu w (Defect.clocks N) (τ ∘ clocks D G) z.2) := by
  simp only [waveDensity, waveCoeff_eq D G K z hτ, insertDensity, anchored_wave G lam,
    anchored_wave (G.contract D) mu, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => by ring

variable (hg : G.Connected) (hd : D.Nonempty) (K : Finset (Fin m)) {τ : Times m}
  (hτ : ∀ e, 0 < τ e)
include hg hd hτ

/-- The product of two such functions, of the tangential and the normal positions, is integrable. -/
theorem insert_product (c : ℂ) (U : Finset (Fin m)) (V : Finset (Fin (G.edgeSet D)ᶜ.card)) :
    Integrable (fun z : JointSpace n Dᶜ.card h t r s => c * (insertDensity G lam q U τ z.1 *
      insertDensity (G.contract D) mu w V (τ ∘ clocks D G) z.2)) volume :=
  ((insert_integrable hg lam q U hτ).mul_prod
    (insert_integrable (G.connected_contract D hg hd) mu w V fun _ => hτ _)).const_mul c

/-- The integral of the plane waves over all positions is a sum over the monomials of the two frames
of products of two plane-wave integrals. -/
theorem wave_integral : ∫ z, waveDensity D G h t r s lam mu q w K z τ =
      phase D G h t r s (List.finRange m) * rootFactor n h t *
        ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s)
          (normalDir D (clocks D G) h t r s) M N *
          (coeff (Defect.clocks M) (G.omegaD t lam 0 q τ) * coeff (Defect.clocks N)
            ((G.contract D).omegaD s mu 0 w (τ ∘ clocks D G))) := by
  have hi c U V := insert_product D G (t := t) (s := s) lam mu q w hg hd hτ c U V
  simp only [waveDensity_sum D G lam mu q w K _ hτ, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun M _ => integrable_finsetSum _ fun N _ => hi _ _ _]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [integral_finsetSum _ fun N _ => hi _ _ _]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [integral_const_mul, coeff_omegaD, coeff_omegaD]
  exact congrArg _ (integral_prod_mul (insertDensity G lam q (Defect.clocks M) τ)
    (insertDensity (G.contract D) mu w (Defect.clocks N) (τ ∘ clocks D G)))

end Wave

variable {n m k l h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) (m+1))

/-- The constant between the limit of the boundary terms and the integral of the plane waves: a sign
and the normalization of the volume of one position on the defect. -/
def weightConst (h t r s : ℕ) : ℂ :=
  phase D G h t r s (List.finRange (m+1)) * rootFactor n h t * positionSign D m h t r s

/-- **The constant.** With `n+1` vertices and `m+1` edges, `x` bulk edges and `b` bulk vertices, the
exponent of the sign is `(h+t) n + r t (x + b) + (h+t) (r+s) (N + (m+1+n) b)`. Here `N` is the
number of pairs of a bulk edge and a later edge or of a bulk vertex and a later vertex. -/
theorem weightConst_eq : weightConst D G h t r s = (-1) ^ ((h + t) * n +
    r * t * ((G.edgeSet D)ᶜ.card + Dᶜ.card) + (h + t) * (r + s) *
      (∑ e ∈ (G.edgeSet D)ᶜ, (Finset.Ioi e).card + ∑ v ∈ Dᶜ, (Finset.Ioi v).card +
        (m + 1 + n) * Dᶜ.card)) * vertexFactor h := by
  have h1 (a b c f : ℂ) : a * (b * f) * c = a * b * c * f := by ring
  rw [weightConst, phase_eq, rootFactor, positionSign, h1, ← pow_add, ← pow_add]
  congr 2
  ring

theorem weightConst_ne : weightConst D G h t r s ≠ 0 := by
  rw [weightConst_eq]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (vertexFactor_ne h)

theorem faceDensity_coeff {p b : ℕ} (B : Graph (p+1) b) (j : Fin b ↪ Fin (m+1))
    (lam : Fin n → Fin h → ℂ) (mu : Fin p → Fin r → ℂ) (z : Fin (m+1) → Fin h → ℂ)
    (z' : Fin b → Fin r → ℂ) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin b × Fin r)
    (e : Fin (m+1)) (x : Times m) :
    faceDensity G B j lam mu z z' q w t s e x = (-1) ^ e.val *
      coeff (Finset.univ.erase e) (omega G B j lam mu z z' q w t s (faceTimes e x)) := by
  rw [faceDensity, coeff_univ_θ_mul_eq]

variable (hg : G.Connected) (hd : D.Nonempty)

section Values

variable (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)

include hg hd

/-- **The wedge of the two plane-wave integrals is one integral** of the plane waves against the
ordered product of the propagators, restricted to the defect. -/
theorem omega_wave (K : Finset (Fin (m+1))) {τ : Times (m+1)} (hτ : ∀ e, 0 < τ e) :
    normalization D h r * ∫ z, waveDensity D G h t r s lam mu q w K z τ =
      weightConst D G h t r s *
        coeff K (omega G (G.contract D) (clocks D G) lam mu 0 0 q w t s τ) := by
  rw [wave_integral D G lam mu q w hg hd K hτ, mul_left_comm, sum_omega D G _ _ q w τ hτ,
    ← mul_assoc]
  rfl

/-- Either the propagators, restricted to the defect, have a nonzero product at some point, or the
integrand vanishes for all momenta. -/
theorem point_or_zero : (∃ z : Points D h t r s (m+1), (∀ e, 0 < z.2 e) ∧
      product D G (G.edgeSet D) h t r s 0 (ambient D z) ≠ 0) ∨
    ∀ (e : Fin (m+1)), ∀ x ∈ timeCube m, ∀ (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ),
      faceDensity G (G.contract D) (clocks D G) lam mu 0 0 q w t s e x = 0 := by
  by_cases hn : ∃ z : Points D h t r s (m+1), (∀ e, 0 < z.2 e) ∧
      product D G (G.edgeSet D) h t r s 0 (ambient D z) ≠ 0
  · exact .inl hn
  · push Not at hn
    refine .inr fun e x hx lam mu => ?_
    have hτ := faceTimes_pos e hx
    have h1 := omega_wave D G (t := t) (s := s) hg hd lam mu q w (Finset.univ.erase e) hτ
    have h2 (z : JointSpace n Dᶜ.card h t r s) :
        waveDensity D G h t r s lam mu q w (Finset.univ.erase e) z (faceTimes e x) = 0 := by
      rw [waveDensity, waveCoeff, hn _ hτ, mul_zero, map_zero, mul_zero]
    simp only [h2, integral_zero, mul_zero] at h1
    rw [faceDensity_coeff, (mul_eq_zero.mp h1.symm).resolve_left (weightConst_ne D G), mul_zero]

variable (hu : Dᶜ.Nonempty)
include hu

/-- **The integral converges absolutely** for every connected graph which meets the defect and the
bulk. -/
theorem weight_integrable (e : Fin (m+1)) : IntegrableOn
    (faceDensity G (G.contract D) (clocks D G) lam mu 0 0 q w t s e) (timeCube m) volume := by
  rcases point_or_zero D G (t := t) (s := s) hg hd q w with ⟨z, hz, hn⟩ | hz
  · exact u6 _ _ _ lam mu 0 0 q w hg (G.connected_contract D hg hd) (bulk_edges D G hg hd hu)
      (plane_rank (rank D (on_ambient D z) hz hn)) e
  · exact integrableOn_zero.congr_fun (fun x hx => (hz e x hx lam mu).symm) measurableSet_timeCube

omit lam mu in
/-- The integral is a homogeneous polynomial in the momenta. -/
theorem weight_polynomial : ∃ P : MvPolynomial (Modes n Dᶜ.card h r) ℂ,
    P.IsHomogeneous (degree n Dᶜ.card (m+1) (G.edgeSet D)ᶜ.card h r k l) ∧
    ∀ lam mu, planeWeight G (G.contract D) (clocks D G) lam mu 0 0 q w t s =
      eval (momenta lam mu) P := by
  rcases point_or_zero D G (t := t) (s := s) hg hd q w with ⟨z, hz, hn⟩ | hz
  · exact polynomial G (G.contract D) (clocks D G) t s q w hg (G.connected_contract D hg hd)
      (bulk_edges D G hg hd hu) (plane_rank (rank D (on_ambient D z) hz hn))
  · refine ⟨0, isHomogeneous_zero _ _ _, fun lam mu => ?_⟩
    rw [map_zero, planeWeight]
    exact Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      hz e x hx lam mu

end Values

/-- **The polynomial whose values at the momenta are the integrals of the plane waves.** -/
def weightPoly (t s : ℕ) (q : Fin k → Fin (m+1) × Fin h)
    (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r) : MvPolynomial (Modes n Dᶜ.card h r) ℂ :=
  Classical.epsilon fun P => ∀ lam mu,
    planeWeight G (G.contract D) (clocks D G) lam mu 0 0 q w t s = eval (momenta lam mu) P

theorem momenta_eta {p : ℕ} (v : Modes n p h r → ℂ) :
    momenta (fun i a => v (.inl (i, a))) (fun i a => v (.inr (i, a))) = v := by
  funext i
  cases i <;> rfl

variable (hu : Dᶜ.Nonempty)
include hg hd hu

theorem eval_weightPoly (lam : Fin n → Fin h → ℂ) (mu : Fin Dᶜ.card → Fin r → ℂ)
    (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r) :
    eval (momenta lam mu) (weightPoly D G t s q w) =
      planeWeight G (G.contract D) (clocks D G) lam mu 0 0 q w t s := by
  obtain ⟨P, -, hP⟩ := weight_polynomial D G (t := t) (s := s) hg hd q w hu
  exact (Classical.epsilon_spec (p := fun P => ∀ lam mu, planeWeight G (G.contract D) (clocks D G)
    lam mu 0 0 q w t s = eval (momenta lam mu) P) ⟨P, hP⟩ lam mu).symm

theorem weightPoly_homogeneous (q : Fin k → Fin (m+1) × Fin h)
    (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r) : (weightPoly D G t s q w).IsHomogeneous
      (degree n Dᶜ.card (m+1) (G.edgeSet D)ᶜ.card h r k l) := by
  obtain ⟨P, hP, he⟩ := weight_polynomial D G (t := t) (s := s) hg hd q w hu
  rwa [show weightPoly D G t s q w = P from MvPolynomial.funext fun v => ?_]
  rw [← momenta_eta v, eval_weightPoly D G hg hd hu, he]

end HTProof.Graph.Defect.Intrinsic
end
