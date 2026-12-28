module

public import HTProof.Fields.Faithfulness
public import HTProof.Fields.TreeWord
public import HTProof.Analysis.OneForms

/-!
# The determinant of the gradients of odd fields

Layer F of `SPEC.md`, statement F3. For fields `c_0, …, c_H` in `H` holomorphic directions let

  `D(c_0, …, c_H) = det(∂_i c_v) c_H = ∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} c_H`

(`Operator.gradientDet`), where `v < H` in the determinant and `π` runs over the permutations of the
directions. In momentum space it is the determinant of the momenta of all fields but the last
(`PairingData.localClass_gradientDet`). The anomalies at one loop of the holomorphic gauge theories
in `HTProof/Examples/` are linear combinations of the interactions with these densities.

Let the fields be odd. The class of `D` modulo total derivatives is symmetric in all `H+1` fields
(`PairingData.gradientDet_symmetric`), because the determinant of all but one of `H+1` conserved
momenta is alternating. For different odd fields `g_a` a sum `∑_a S(a) D(g_{a_0}, …, g_{a_H})` is a
total derivative, up to a constant, if and only if the symmetrization of the coefficients `S`
vanishes (`PairingData.sum_gradientDet_eq_zero_iff`). In the proof the classes are evaluated on test
fields with conserved momenta. For the class of any jet polynomial this gives the values of its
graded symmetrization (`Probe.sample_class`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator Graph MvPolynomial
open scoped Classical

variable {ι : Type} {k n H T : ℕ}

/-- The sign of a permutation of odd letters. -/
theorem letterSign_odd {s : Finset (Fin n)} (hs : ∀ i, i ∈ s) (π : Equiv.Perm (Fin n)) :
    letterSign s π = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, letterSign]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with h' | h' <;> simp [h, h', h'.not_gt, hs]
  · simp [h]

namespace Probe

theorem orbit_add (odd : ι → Bool) (b a : Fin n → ι) (P Q : Jets (Fin n) H) :
    orbit odd b (P + Q) a = orbit odd b P a + orbit odd b Q a := by
  simp only [orbit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> simp

theorem orbit_smul (odd : ι → Bool) (b a : Fin n → ι) (z : ℂ) (P : Jets (Fin n) H) :
    orbit odd b (z • P) a = z • orbit odd b P a := by
  simp only [orbit, Finset.smul_sum, smul_ite, map_smul, smul_zero, smul_comm z]

variable (G : PairingData ι H T)

/-- The samples of the class of a jet polynomial `P` in the letters `b` are the values of its graded
symmetrization at conserved momenta. -/
theorem sample_class (b a : Fin (k + 1) → ι) (P : Jets (Fin (k + 1)) H)
    {p : Fin (k + 1) × Fin H → ℂ} (hp : Conserved p) :
    sample G ⟨k, a⟩ p (G.realizeClass b (jetClass _ _ P)) = eval p (orbit G.odd b P a) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m z =>
    have h := (expand_word G b (separate m)).2.1 ⟨k, a⟩ p hp
    rw [atLength_apply] at h
    rw [show monomial m z = z • tensorJets (separate m) by
      rw [tensor_separate, smul_monomial, smul_eq_mul, mul_one], orbit_smul, map_smul, map_smul,
      map_smul, smul_eval]
    exact congrArg (z * ·) h
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ, orbit_add, map_add]

end Probe

/-- The determinant of the momenta of all letters but the last. -/
def momentumDet (H : ℕ) : Jets (Fin (H + 1)) H :=
  (Matrix.of fun v a : Fin H => (X (v.castSucc, a) : Jets (Fin (H + 1)) H)).det

theorem eval_momentumDet (p : Fin (H + 1) × Fin H → ℂ) :
    eval p (momentumDet H) = (Matrix.of fun v a : Fin H => p (v.castSucc, a)).det := by
  rw [momentumDet, RingHom.map_det]
  congr 1
  ext v a
  simp

namespace Operator

/-- The operator `∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} c_H`, the determinant of the
gradients of the fields `c_0, …, c_{H-1}` times the field `c_H`. -/
def gradientDet (odd : ι → Bool) (c : Fin (H + 1) → ι) : Alg odd H :=
  ∑ π : Equiv.Perm (Fin H), ((Equiv.Perm.sign π : ℤ) : ℂ) •
    (orderedProduct (fun v : Fin H => (derivatives odd H).D (π v) (jet odd (c v.castSucc) 0)) *
      jet odd (c (Fin.last H)) 0)

namespace PairingData

variable (G : PairingData ι H T) (c : Fin (H + 1) → ι)

/-- In momentum space the determinant of the gradients is the determinant of the momenta of all
fields but the last. -/
theorem localClass_gradientDet :
    G.localClass (gradientDet G.odd c) = G.realizeClass c (jetClass _ _ (momentumDet H)) := by
  let q (π : Equiv.Perm (Fin H)) : Fin (H + 1) → Fin H → ℕ :=
    Fin.snoc (fun v => 0 + Pi.single (π v) 1) 0
  have h1 : momentumDet H = ∑ π : Equiv.Perm (Fin H), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      tensorJets fun i => orders (q π i) := by
    rw [momentumDet, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [tensorJets, Fin.prod_univ_castSucc]
    have h (a : Fin H) : orders (Pi.single a 1) = X a := by
      simpa [orders_zero] using orders_step 0 a
    simp [q, h, orders_zero, smul_eq_C_mul]
  have h2 (π : Equiv.Perm (Fin H)) : product G.odd c (q π) =
      orderedProduct (fun v : Fin H => (derivatives G.odd H).D (π v) (jet _ (c v.castSucc) 0)) *
        jet _ (c (Fin.last H)) 0 := by
    refine (orderedProduct_append (k := H) (l := 1) _).trans (congrArg₂ (· * ·) ?_ ?_)
    · refine congrArg orderedProduct (funext fun v => ?_)
      rw [step]
      exact congrArg (jet G.odd (c v.castSucc)) (Fin.snoc_castSucc (α := fun _ => Fin H → ℕ) _ _ v)
    · refine (mul_one _).trans ?_
      exact congrArg (jet G.odd (c (Fin.last H))) (Fin.snoc_last (α := fun _ => Fin H → ℕ) _ _)
  rw [realizeClass_apply, h1, map_sum]
  simp only [map_smul, G.realize_product, h2]
  rfl

variable {c} (hc : ∀ v, G.odd (c v) = true)

include hc

/-- The samples of the determinant of the gradients of odd fields: the determinant of the momenta,
times the number of the permutations which bring the fields to the order of the labels `a`. -/
theorem sample_gradientDet (a : Fin (H + 1) → ι) {p : Fin (H + 1) × Fin H → ℂ} (hp : Conserved p) :
    Probe.sample G ⟨H, a⟩ p (G.localClass (gradientDet G.odd c)) =
      (∑ π : Equiv.Perm (Fin (H + 1)), if c = a ∘ π then 1 else 0) *
        (Matrix.of fun v a : Fin H => p (v.castSucc, a)).det := by
  have h0 (b : Fin H) : ∑ v, p (v, b) = 0 := by
    have h := hp b
    rw [total, map_sum] at h
    simpa only [eval_X] using h
  rw [localClass_gradientDet, Probe.sample_class G c a _ hp, Probe.orbit, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · have hs : ∀ i, i ∈ oddPlaces G.odd c := fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc i⟩
    have hd := det_conserved (fun v b => p (v, b)) h0 π
    rw [smul_eval, eval_rename, eval_momentumDet, letterSign_odd hs, one_mul]
    refine (congrArg _ hd).trans ?_
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  · rw [map_zero, zero_mul]

/-- **Symmetry.** Modulo total derivatives the determinant of the gradients of odd fields is
symmetric in all `H+1` fields. -/
theorem gradientDet_symmetric (τ : Equiv.Perm (Fin (H + 1))) :
    G.localClass (gradientDet G.odd (c ∘ τ)) = G.localClass (gradientDet G.odd c) := by
  refine sub_eq_zero.mp (G.eq_zero_of_samples _ fun i p hp => ?_)
  obtain ⟨n, a⟩ := i
  rw [map_sub, sub_eq_zero]
  by_cases hn : n = H
  · subst hn
    rw [G.sample_gradientDet (c := c ∘ τ) (fun v => hc _) a hp, G.sample_gradientDet hc a hp]
    refine congrArg (· * _) (Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun π => ?_)
    have h : a ∘ π = (a ∘ ⇑(π * τ⁻¹)) ∘ τ := by simp [Function.comp_assoc, ← Equiv.Perm.coe_mul]
    refine if_congr ?_ rfl rfl
    rw [h]
    exact τ.surjective.injective_comp_right.eq_iff
  · rw [localClass_gradientDet, localClass_gradientDet, Probe.sample_length G _ a H.succ_pos
      (mt Nat.succ.inj hn), Probe.sample_length G _ a H.succ_pos (mt Nat.succ.inj hn)]

omit hc in
/-- **Detection.** For different odd fields `g_a` a sum of the operators `D(g_{a_0}, …, g_{a_H})`
with the coefficients `S(a)` is a total derivative, up to a constant, if and only if the
symmetrization of `S` vanishes. -/
theorem sum_gradientDet_eq_zero_iff {α : Type} [Fintype α] {g : α → ι} (hg : Function.Injective g)
    (ho : ∀ a, G.odd (g a) = true) (S : (Fin (H + 1) → α) → ℂ) :
    ∑ a, S a • G.localClass (gradientDet G.odd (g ∘ a)) = 0 ↔
      ∀ a, ∑ π : Equiv.Perm (Fin (H + 1)), S (a ∘ π) = 0 := by
  have key (a : Fin (H + 1) → α) {p : Fin (H + 1) × Fin H → ℂ} (hp : Conserved p) :
      Probe.sample G ⟨H, g ∘ a⟩ p (∑ b, S b • G.localClass (gradientDet G.odd (g ∘ b))) =
        (∑ π : Equiv.Perm (Fin (H + 1)), S (a ∘ π)) *
          (Matrix.of fun v b : Fin H => p (v.castSucc, b)).det := by
    simp only [map_sum, map_smul, fun b : Fin (H + 1) → α =>
      G.sample_gradientDet (c := g ∘ b) (fun v => ho _) (g ∘ a) hp, smul_eq_mul, ← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Function.comp_assoc, hg.comp_left.eq_iff]
    simp
  refine ⟨fun h a => ?_, fun h => G.eq_zero_of_samples _ fun i p hp => ?_⟩
  · let p : Fin (H + 1) × Fin H → ℂ := fun x =>
      Fin.lastCases (motive := fun _ => ℂ) (-1) (fun v => if v = x.2 then 1 else 0) x.1
    have hp : Conserved p := fun b => by
      rw [total, map_sum]
      simp only [eval_X, p]
      rw [Fin.sum_univ_castSucc]
      simp
    have hd : (Matrix.of fun v b : Fin H => p (v.castSucc, b)) = 1 := by
      ext v b
      simp [p, Matrix.one_apply]
    have h1 := key a hp
    rwa [h, map_zero, hd, Matrix.det_one, mul_one, eq_comm] at h1
  · obtain ⟨n, b⟩ := i
    by_cases hn : n = H
    · subst hn
      by_cases hb : ∃ a, b = g ∘ a
      · obtain ⟨a, rfl⟩ := hb
        rw [key a hp, h, zero_mul]
      · rw [map_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, G.sample_gradientDet (c := g ∘ a) (fun v => ho _) b hp,
          Finset.sum_eq_zero fun π _ => ite_eq_right fun h' => hb ⟨a ∘ π.symm, ?_⟩, zero_mul,
          smul_zero]
        rw [← Function.comp_assoc, h', Function.comp_assoc, Equiv.self_comp_symm,
          Function.comp_id]
    · rw [map_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [map_smul, localClass_gradientDet, Probe.sample_length G _ b H.succ_pos
          (mt Nat.succ.inj hn), smul_zero]

end PairingData

end Operator

end HTProof.Pairing
end
