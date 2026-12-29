module

public import HTProof.Fields.Cotangent
public import HTProof.Fields.LetterSubstitution

/-!
# Operators in other directions

Layer F of `SPEC.md`, for statement D22. An embedding `u` of the holomorphic directions of a space
into the directions of another space maps the operators in the fields `φ^i` on the first space to
operators on the second (`intoConverted`): `φ^i` becomes the field `X^i` of a cotangent theory, and
the derivative `∂_a` becomes `∂_(u a)`. This is an injective algebra map
(`intoConverted_injective`). It commutes with the variational derivatives (`euler_intoConverted`)
and with odd vector fields which agree on the fields (`PairingData.derivation_intoConverted`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

section Operators

variable {ι : Type} {H T H' : ℕ} (odd : ι → Bool) (u : Fin H ↪ Fin H') (T' : ℕ)

/-- The orders `p` of the derivatives in the old directions, as orders in the new directions. The
old direction `a` becomes `u a`. -/
def newOrder (p : Fin H → ℕ) : Fin H' → ℕ := Function.extend u p 0

theorem newOrder_apply (p : Fin H → ℕ) (a : Fin H) : newOrder u p (u a) = p a :=
  u.injective.extend_apply _ _ _

theorem newOrder_other (p : Fin H → ℕ) {c : Fin H'} (hc : c ∉ Set.range u) :
    newOrder u p c = 0 := Function.extend_apply' _ _ _ hc

theorem newOrder_zero : newOrder u 0 = 0 := by
  funext c
  by_cases hc : c ∈ Set.range u
  · obtain ⟨a, rfl⟩ := hc
    exact newOrder_apply u 0 a
  · exact newOrder_other u 0 hc

theorem newOrder_step (p : Fin H → ℕ) (a : Fin H) :
    newOrder u (p + Pi.single a 1) = newOrder u p + Pi.single (u a) 1 := by
  funext c
  by_cases hc : c ∈ Set.range u
  · obtain ⟨b, rfl⟩ := hc
    simp [newOrder_apply, Pi.single_apply]
  · have h : c ≠ u a := fun h => hc ⟨a, h.symm⟩
    simp [newOrder_other u _ hc, h]

theorem newOrder_sum (p : Fin H → ℕ) : ∑ c, newOrder u p c = ∑ a, p a :=
  (Fintype.sum_of_injective u u.injective p _ (fun _ hc => newOrder_other u p hc)
    fun a => (newOrder_apply u p a).symm).symm

/-- **The operators in the fields `φ^i` as operators in the fields `X^i`** on a space with other
directions. The old holomorphic direction `a` becomes `u a`. -/
def intoConverted : Alg odd H →ₐ[ℂ] Alg (cotangentOdd H' T' odd) H' :=
  Operator.lift odd (fun i p => jet _ (.inl i) (newOrder u p)) fun i j _ _ =>
    commute (cotangentOdd H' T' odd) (.inl i) (.inl j) _ _

theorem intoConverted_jet (i : ι) (p : Fin H → ℕ) : intoConverted odd u T' (jet odd i p) =
    jet (cotangentOdd H' T' odd) (.inl i) (newOrder u p) := lift_jet _ _ _ i p

/-- The derivative in the direction `a` becomes the derivative in the direction `u a`. -/
theorem intoConverted_derivative (a : Fin H) (x : Alg odd H) :
    intoConverted odd u T' ((derivatives odd H).D a x) =
      (derivatives _ H').D (u a) (intoConverted odd u T' x) := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p => rw [step, intoConverted_jet, intoConverted_jet, step, newOrder_step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem intoConverted_iterD (p : Fin H → ℕ) (x : Alg odd H) :
    intoConverted odd u T' (iterD odd p x) = iterD _ (newOrder u p) (intoConverted odd u T' x) := by
  induction p using orders_induction with
  | zero => rw [newOrder_zero, iterD_zero, iterD_zero]
  | step p a ih => rw [iterD_step, intoConverted_derivative, ih, newOrder_step, iterD_step]

theorem reflect_intoConverted (x : Alg odd H) : reflectFields _ H' (intoConverted odd u T' x) =
    intoConverted odd u T' (reflectFields odd H x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [intoConverted_jet, reflect_jet, reflect_jet, map_smul, intoConverted_jet]
    rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {odd} in
/-- The images have the same parity. -/
theorem Homogeneous.intoConverted {k : ℕ} {x : Alg odd H} (hx : Homogeneous odd k x) :
    Homogeneous (cotangentOdd H' T' odd) k (intoConverted odd u T' x) := by
  rw [Homogeneous, reflect_intoConverted, hx, map_smul]

/-- The images contain no momenta. -/
theorem intoConverted_base (x : Alg odd H) : intoConverted odd u T' x ∈ baseJets H' T' odd := by
  induction x using Operator.induction with
  | c z =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ z
  | j i p =>
    rw [intoConverted_jet]
    exact baseJets_jet i _
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- Different operators have different images. A left inverse puts the momenta to zero and forgets
the derivatives in the additional directions. -/
theorem intoConverted_injective : Function.Injective (intoConverted (H := H) odd u T') := by
  let f (i : ι ⊕ ι) (q : Fin H' → ℕ) : Alg odd H := Sum.elim (fun i => jet odd i (q ∘ u)) 0 i
  let r : Alg (cotangentOdd H' T' odd) H' →ₐ[ℂ] Alg odd H :=
    Operator.lift _ f fun i j p q => by
      rcases i with i | i
      · rcases j with j | j
        · exact commute odd i j _ _
        · exact (mul_zero _).trans (by rw [show f (.inr j) q = 0 from rfl, zero_mul, smul_zero])
      · exact (zero_mul _).trans (by rw [show f (.inr i) p = 0 from rfl, mul_zero, smul_zero])
  refine Function.LeftInverse.injective (g := r) fun x => ?_
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [intoConverted_jet, show r (jet _ (.inl i) _) = _ from lift_jet _ _ _ _ _]
    exact congrArg (jet odd i) (funext (newOrder_apply u p))
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem intoConverted_product {n : ℕ} (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    intoConverted odd u T' (product odd a p) =
      product (cotangentOdd H' T' odd) (Sum.inl ∘ a) (newOrder u ∘ p) := by
  rw [product, map_orderedProduct]
  simp only [intoConverted_jet]
  rfl

/-- The variational derivatives of the images are the images of the variational derivatives. -/
theorem euler_intoConverted (i : ι) (x : Alg odd H) :
    euler (cotangentOdd H' T' odd) (.inl i) (intoConverted odd u T' x) =
      intoConverted odd u T' (euler odd i x) := by
  induction mem_wordSpan odd x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, a, p, -, rfl⟩ := hx
    rw [intoConverted_product]
    cases n with
    | zero =>
      have h1 {ν : Type} (o : ν → Bool) {K : ℕ} (a : Fin 0 → ν) (p : Fin 0 → Fin K → ℕ) :
        product o a p = algebraMap ℂ _ 1 := (map_one _).symm
      rw [h1, h1, euler_scalar, euler_scalar, map_zero]
    | succ n =>
      rw [euler_word, euler_word, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, Sum.inl.injEq, newOrder_sum]
      split_ifs
      · rw [map_smul, intoConverted_iterD, intoConverted_product]
        rfl
      · exact (map_zero _).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

end Operators

namespace PairingData

/-- An odd vector field on the fields `X^j` and the momenta. If its values on the fields `X^j` are
the images of `Q^j`, it maps the image of an operator to the image of its variation under
`φ^j ↦ Q^j`. -/
theorem derivation_intoConverted {ι : Type} {H T H' T' : ℕ} (G : PairingData ι H T)
    (u : Fin H ↪ Fin H') {Q : ι → Alg G.odd H}
    (hQ : ∀ j, Homogeneous G.odd ((G.odd j).toNat + 1) (Q j))
    {V : ι ⊕ ι → Alg (cotangentOdd H' T' G.odd) H'}
    (hV : ∀ i p, Homogeneous (cotangentOdd H' T' G.odd)
      ((cotangentOdd H' T' G.odd i).toNat + 1) (iterD _ p (V i)))
    (h : ∀ j, V (.inl j) = intoConverted G.odd u T' (Q j)) (x : Alg G.odd H) :
    derivation (cotangentOdd H' T' G.odd) 1 (fun i p => iterD _ p (V i)) hV
      (intoConverted G.odd u T' x) = intoConverted G.odd u T' (G.evolution Q hQ x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, derivation_scalar, evolution_scalar, map_zero]
  | j i p => rw [intoConverted_jet, derivation_jet, h, evolution_jet, intoConverted_iterD]
  | mul x y hx hy =>
    rw [map_mul, derivation_mul, hx, hy, evolution_mul, map_add, map_mul, map_mul,
      twist_odd _ odd_one, twist_odd _ odd_one, reflect_intoConverted]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end PairingData

end HTProof.Pairing.Operator
end
