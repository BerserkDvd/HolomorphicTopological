module

public import HTProof.Examples.Coefficients

/-!
# Terms of third order in the ghosts with one derivative

Layer D, for the examples of statements D8 and D9 of `SPEC.md`. Let `c^a` be different odd letters
and `x_j` different even letters. If an operator

  `∑ c^a P_a(x) + ∑ T^z_pqr c^p c^q ∂_z c^r`

is a total derivative, up to a constant, then all polynomials `P_a` are zero, and the parts of the
`T^z` which are antisymmetric in the first two indices are totally antisymmetric (`class_cubic`).
For the proof one computes the variational derivatives of the operator (`euler_triple`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.Coefficients

open Operator MvPolynomial GaugeTheory
open scoped Classical

section Cubic

variable {ι I : Type} {odd : ι → Bool} {H : ℕ} (z : Fin H)

/-- The variational derivative of an operator with jets of `φ^a` of order zero and one. -/
theorem euler_first {a : ι} {x u v : Alg odd H} (h : ∀ k, Operator.partialJet odd a k x =
    (if k = 0 then u else 0) + if k = Pi.single z 1 then v else 0) :
    Operator.euler odd a x = u - (derivatives odd H).D z v := by
  have h1 (k : Fin H → ℕ) : (-1 : ℂ) ^ (∑ c, k c) • iterD odd k (Operator.partialJet odd a k x) =
      (if k = 0 then u else 0) + if k = Pi.single z 1 then -(derivatives odd H).D z v else 0 := by
    rw [h, map_add, smul_add]
    congr 1
    · split_ifs with h2
      · rw [h2, iterD_zero]
        simp
      · rw [map_zero, smul_zero]
    · split_ifs with h2
      · rw [h2, iterD_single]
        simp
      · rw [map_zero, smul_zero]
  rw [Operator.euler_apply]
  simp only [h1]
  rw [finsum_add_distrib, finsum_eq_single _ 0 fun k hk => ite_eq_right hk,
    finsum_eq_single _ (Pi.single z 1) fun k hk => ite_eq_right hk, ite_eq_left rfl,
    ite_eq_left rfl, sub_eq_add_neg]
  · exact (Set.finite_singleton 0).subset fun k hk => by
      by_contra h2
      exact hk (ite_eq_right h2)
  · exact (Set.finite_singleton (Pi.single z 1)).subset fun k hk => by
      by_contra h2
      exact hk (ite_eq_right h2)

variable {g : I → ι} (hg : ∀ i, odd (g i) = true) (hi : Function.Injective g)

include hg hi in
/-- The variational derivative of `c^p c^q ∂_z c^r` in `c^a`. -/
theorem euler_triple (a p q r : I) : Operator.euler odd (g a)
    (jet odd (g p) 0 * jet odd (g q) 0 * (derivatives odd H).D z (jet odd (g r) 0)) =
      ((if p = a then jet odd (g q) 0 * (derivatives odd H).D z (jet odd (g r) 0) else 0) -
        if q = a then jet odd (g p) 0 * (derivatives odd H).D z (jet odd (g r) 0) else 0) -
      (derivatives odd H).D z (if r = a then jet odd (g p) 0 * jet odd (g q) 0 else 0) := by
  refine euler_first z fun k => ?_
  have h1 (p : I) (l : Fin H → ℕ) : Operator.partialJet odd (g a) k (jet odd (g p) l) =
      if p = a then (if l = k then 1 else 0) else 0 := by
    rw [partialJet_jet]
    by_cases h2 : p = a <;> simp [h2, hi.eq_iff]
  have h2 (p : I) (l : Fin H → ℕ) : twist odd (odd (g a)).toNat (jet odd (g p) l) =
      -jet odd (g p) l := by
    rw [twist_homogeneous _ (homogeneous_jet odd _ _), hg, hg]
    simp
  have h3 : (0 : Fin H → ℕ) ≠ Pi.single z 1 := fun h => by simpa using (congrFun h z)
  rw [step, zero_add]
  simp only [partialJet_mul, h1, map_mul, h2, eq_comm (b := k)]
  by_cases h4 : k = 0
  · subst h4
    simp only [h3, ite_false, ite_true]
    split_ifs <;> simp [add_mul, sub_eq_add_neg]
  · by_cases h5 : k = Pi.single z 1
    · subst h5
      simp only [h3.symm, ite_false, ite_true]
      split_ifs <;> simp
    · simp only [h4, h5, ite_false]
      split_ifs <;> simp

end Cubic

section CubicClass

variable {ι γ I : Type} {H T : ℕ} [Fintype I] (G : PairingData ι H T) {g : I → ι}
  (hg : ∀ i, G.odd (g i) = true) (hi : Function.Injective g) {x : γ → ι}
  (hx : ∀ j, G.odd (x j) = false) (hj : Function.Injective x)

include hg hi hj in
/-- Let `c^a` be different odd letters and `x_j` different even letters. If the operator
`∑ c^a P_a(x) + ∑ T^z_pqr c^p c^q ∂_z c^r` is a total derivative, up to a constant, then all `P_a`
are zero, and the parts of the `T^z` which are antisymmetric in the first two indices are totally
antisymmetric. -/
theorem class_cubic (P : I → MvPolynomial γ ℂ) (k : Fin H → I → I → I → ℂ)
    (h0 : G.localClass (∑ a, jet G.odd (g a) 0 * centralEval (fun j => jet G.odd (x j) 0)
      (jets_commute (x := fun j => (x j, 0)) hx) (P a) + ∑ z, trilin (k z)
        (fun p => jet G.odd (g p) 0) (fun q => jet G.odd (g q) 0)
          (fun r => (derivatives G.odd H).D z (jet G.odd (g r) 0))) = 0) :
    (∀ a, P a = 0) ∧ ∀ z a q r, k z a q r - k z q a r + k z r q a - k z q r a = 0 := by
  let c (p : I) : Alg G.odd H := jet G.odd (g p) 0
  let d (z : Fin H) (r : I) : Alg G.odd H := (derivatives G.odd H).D z (c r)
  let f (w : MvPolynomial γ ℂ) := centralEval (fun j => jet G.odd (x j) 0)
    (jets_commute (H := H) (x := fun j => (x j, 0)) hx) w
  have key (a : I) : ∑ z, ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) •
      (c q * d z r) + f (P a) = 0 := by
    have h1 := G.euler_class (g a) h0
    have h2 (p : I) : Operator.euler G.odd (g a) (c p * f (P p)) =
        if p = a then f (P p) else 0 := by
      have h3 (l : Fin H → ℕ) : Operator.partialJet G.odd (g a) l (f (P p)) = 0 := by
        refine partialJet_adjoin (S := Set.range fun j => (x j, (0 : Fin H → ℕ))) ?_
          (Algebra.adjoin_mono ?_ (centralEval_mem _ _ (P p)))
        · rintro ⟨j, hj'⟩
          have h4 : x j = g a := (Prod.ext_iff.mp hj').1
          exact absurd ((congrArg G.odd h4).symm.trans (hx j)) (by rw [hg]; decide)
        · rintro _ ⟨j, rfl⟩
          exact ⟨_, ⟨j, rfl⟩, rfl⟩
      have h4 (l : Fin H → ℕ) : Operator.partialJet G.odd (g a) l (c p * f (P p)) =
          (if p = a ∧ 0 = l then 1 else 0) * f (P p) := by
        rw [partialJet_mul, h3, mul_zero, add_zero, partialJet_jet]
        simp only [hi.eq_iff]
      rw [Operator.euler_partial _ _ _ fun l hl => by
        rw [h4, ite_eq_right fun h => hl h.2.symm, zero_mul], h4]
      by_cases h5 : p = a <;> simp [h5]
    have h3 (z : Fin H) (p q : I) : (derivatives G.odd H).D z (c p * c q) =
        c p * d z q - c q * d z p := by
      have h4 : d z p * c q = (-1 : ℂ) • (c q * d z p) :=
        anticommute (((homogeneous_jet G.odd _ _).congr (by rw [hg]; rfl)).derivative z)
          ((homogeneous_jet G.odd _ _).congr (by rw [hg]; rfl))
      rw [Derivatives.leibniz]
      change d z p * c q + c p * d z q = _
      rw [h4, neg_one_smul, sub_eq_add_neg, add_comm]
    have h4 (z : Fin H) : Operator.euler G.odd (g a) (trilin (k z) c c (d z)) =
        ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) • (c q * d z r) := by
      simp only [trilin, map_sum, map_smul]
      have h5 (p q r : I) : Operator.euler G.odd (g a) (c p * c q * d z r) =
          (if p = a then c q * d z r else 0) - (if q = a then c p * d z r else 0) -
            if r = a then c p * d z q - c q * d z p else 0 := by
        refine (euler_triple z hg hi a p q r).trans (congrArg _ ?_)
        rw [apply_ite ((derivatives G.odd H).D z), h3, map_zero]
      have h6 : ∑ q, ∑ r, k z r q a • (c q * d z r) = ∑ p, ∑ q, k z p q a • (c q * d z p) :=
        Finset.sum_comm
      simp only [h5, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul, add_smul,
        Finset.sum_add_distrib, h6]
      abel
    have h5 : Operator.euler G.odd (g a) (∑ a, c a * f (P a) + ∑ z, trilin (k z) c c (d z)) =
        f (P a) + ∑ z, ∑ q, ∑ r, (k z a q r - k z q a r + k z r q a - k z q r a) •
          (c q * d z r) := by
      simp only [map_add, map_sum, h2, h4, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    exact h5.symm.trans h1
  -- the letters `c^q` and `∂_z c^r`
  let v : I ⊕ (Fin H × I) → Jet ι H :=
    Sum.elim (fun q => (g q, 0)) fun i => (g i.2, Pi.single i.1 1)
  have hv : Function.Injective v := by
    rintro (q | ⟨z, r⟩) (q' | ⟨z', r'⟩) h
    · exact congrArg _ (hi (Prod.ext_iff.mp h).1)
    · exact absurd (congrFun (Prod.ext_iff.mp h).2 z') (by simp [v])
    · exact absurd (congrFun (Prod.ext_iff.mp h).2 z) (by simp [v])
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      have h3 : z = z' := by
        by_contra h3
        have h4 := congrFun h2 z
        simp [v, h3] at h4
      rw [h3, (hi h1 : r = r')]
  have h1 (a : I) := (quadratic_zero_iff (g := v) (u := jets G.odd v) (c := fun _ => 1)
    (by rintro (q | i) <;> exact hg _) hv (fun _ => (one_smul ℂ _).symm) (fun _ => one_ne_zero)
    (x := fun j => (x j, 0)) hx (fun i j h => hj (Prod.ext_iff.mp h).1)
    (fun i j => Sum.elim (fun q => Sum.elim (fun _ => 0) (fun j => k j.1 a q j.2 - k j.1 q a j.2 +
      k j.1 j.2 q a - k j.1 q j.2 a) j) (fun _ => 0) i) 0 (P a)).mp (by
        have h2 (z : Fin H) (r : I) : jets G.odd v (.inr (z, r)) = d z r := by
          simp only [d, c, step, zero_add]
          rfl
        refine Eq.trans ?_ (key a)
        refine congrArg (· + f (P a)) ?_
        simp only [bilin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
          Finset.sum_const_zero, add_zero, zero_add, Pi.zero_apply, map_zero, mul_zero,
          Fintype.sum_prod_type, h2]
        exact Finset.sum_comm)
  refine ⟨fun a => (h1 a).2.2, fun z a q r => (h1 a).1 (.inl q) (.inr (z, r))⟩

end CubicClass

end HTProof.Pairing.Examples.Coefficients
end
