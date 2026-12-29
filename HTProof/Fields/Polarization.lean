module

public import HTProof.Fields.EvenParameter
public import HTProof.Fields.QuantumOddSum

/-!
# Parameters for polarization

Layer F, for statements D8 and D12 of `SPEC.md`, section 7. An algebra of parameters is extended by
even parameters `ε_n` with the square zero, one for each input. The coefficient of their product in
a function of a sum `∑ ε_n x_n` is the polarization of this function (`Quantum.Polarization`,
`Quantum.exists_polarization`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The even parameters. -/
def Parameters.evens (P : Parameters R) : Subalgebra ℂ R :=
  AlgHom.equalizer P.parity (AlgHom.id ℂ R)

/-- Even parameters commute. -/
instance Parameters.evensRing (P : Parameters R) : CommRing P.evens :=
  { (inferInstance : Ring P.evens) with
    mul_comm := fun x y => Subtype.ext (P.commute_even x.prop y).eq }

end HTProof.Pairing

namespace HTProof.Pairing.Quantum

open Operator TensorProduct OddExtension
open HTProof.Pairing.LoopPolynomial (times)
open scoped Classical

variable {R V : Type} {r : ℕ} [Ring R] [Algebra ℂ R] {P : Parameters R} [Ring V] [Algebra ℂ V]
  {Q : Parameters V}

/-- **Parameters for polarization.** The parameters `Q` contain the parameters `P` and even elements
`ε_n` of the ideal with `ε_n² = 0`. For `n` in the finite set `T` the coefficient of the product of
all `ε_n` is well defined: it is the linear map `coeff`, which is zero on the products over smaller
sets. -/
structure Polarization (P : Parameters R) (T : Finset ℕ) (Q : Parameters V) where
  change : Quantum.Change P Q
  param : ℕ → Q.evens
  param_square : ∀ n, param n * param n = 0
  ideal : ∀ n, (param n : V) ∈ Q.ideal
  coeff : V →ₗ[ℂ] R
  coeff_apply : ∀ S ⊆ T, ∀ x,
    coeff (change.alg x * ((∏ n ∈ S, param n : Q.evens) : V)) = if S = T then x else 0

/-- The construction by induction on `T`. The products are taken in the order of the numbers. -/
private theorem exists_parameters (P : Parameters R) (T : Finset ℕ) :
    ∃ (V : Type) (_ : Ring V) (_ : Algebra ℂ V) (Q : Parameters V) (φ : Quantum.Change P Q)
      (ε : ℕ → V) (c : V →ₗ[ℂ] R),
      (∀ n, Q.parity (ε n) = ε n) ∧ (∀ n, ε n * ε n = 0) ∧ (∀ n, ε n ∈ Q.ideal) ∧
        ∀ S ⊆ T, ∀ x, c (φ.alg x * (S.sort.map ε).prod) = if S = T then x else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨R, inferInstance, inferInstance, P, ⟨AlgHom.id ℂ R, fun _ h => h, fun _ => rfl, rfl⟩,
      fun _ => 0, LinearMap.id, fun _ => map_zero _, fun _ => mul_zero _, fun _ => zero_mem _,
      fun S hS x => ?_⟩
    obtain rfl := Finset.subset_empty.mp hS
    simp
  | insert n T hn ih =>
    obtain ⟨V, _, _, Q, φ, ε, c, h1, h2, h3, h4⟩ := ih
    -- the inclusion into the parameters with two more odd elements
    let u : V →ₐ[ℂ] Ext Q.extend.parity := (base Q.extend.parity).comp (base Q.parity)
    have hu (x : V) : Q.extend.extend.parity (u x) = u (Q.parity x) :=
      (parity_base _ _).trans (congrArg _ (parity_base _ _))
    have hi (x : V) (hx : x ∈ Q.ideal) : u x ∈ Q.extend.extend.ideal :=
      (Quantum.inclusion Q.extend).ideal _ ((Quantum.inclusion Q).ideal x hx)
    have hd : Q.dual ∈ Q.extend.extend.ideal := by
      change body Q.parity (body Q.extend.parity Q.dual) ∈ Q.ideal
      rw [Parameters.dual, body_mark, map_zero]
      exact zero_mem _
    let ε' (m : ℕ) : Ext Q.extend.parity := if m = n then Q.dual else u (ε m)
    have e1 : ε' n = Q.dual := ite_eq_left rfl
    have e2 (m : ℕ) (hm : m ≠ n) : ε' m = u (ε m) := ite_eq_right hm
    have he (m : ℕ) : Q.extend.extend.parity (ε' m) = ε' m := by
      rcases eq_or_ne m n with rfl | hm
      · rw [e1, Q.dual_even]
      · rw [e2 m hm, hu, h1]
    -- the products over the subsets without and with the new element
    have h5 (S : Finset ℕ) (hS : n ∉ S) : (S.sort.map ε').prod = u (S.sort.map ε).prod := by
      rw [map_list_prod, List.map_map]
      refine congrArg _ (List.map_congr_left fun m hm => e2 m ?_)
      rintro rfl
      exact hS ((Finset.mem_sort _).mp hm)
    have h6 (S : Finset ℕ) (hS : n ∉ S) : ((insert n S).sort.map ε').prod =
        Q.dual * u (S.sort.map ε).prod := by
      have hp : ((insert n S).sort.map ε').Perm ((n :: S.sort).map ε') :=
        ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_cons.mpr
          ⟨by simpa using hS, Finset.sort_nodup _ _⟩)).mpr fun m => by simp).map _
      rw [hp.prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ =>
        Q.extend.extend.commute_even (he _) _)), List.map_cons, List.prod_cons, h5 S hS, e1]
    refine ⟨Ext Q.extend.parity, inferInstance, inferInstance, Q.extend.extend,
      ⟨u.comp φ.alg, fun r hr => hi _ (φ.ideal r hr),
        fun r => (hu _).trans (congrArg u (φ.graded r)), congrArg u φ.hbar⟩, ε',
      c.comp ((coeff Q.parity).comp (coeff Q.extend.parity)), he, fun m => ?_, fun m => ?_,
      fun S hS x => ?_⟩
    · rcases eq_or_ne m n with rfl | hm
      · rw [e1, ← pow_two, Q.dual_square]
      · rw [e2 m hm, ← map_mul, h2, map_zero]
    · rcases eq_or_ne m n with rfl | hm
      · exact e1 ▸ hd
      · exact e2 m hm ▸ hi _ (h3 m)
    change c (coeff Q.parity (coeff Q.extend.parity (u (φ.alg x) * _))) = _
    by_cases hS' : n ∈ S
    · obtain ⟨S, hn', rfl⟩ : ∃ S', n ∉ S' ∧ insert n S' = S :=
        ⟨S.erase n, Finset.notMem_erase n S, Finset.insert_erase hS'⟩
      have h7 : insert n S = insert n T ↔ S = T :=
        ⟨fun h => by rw [← Finset.erase_insert hn', h, Finset.erase_insert hn], fun h => by rw [h]⟩
      rw [h6 S hn', ← mul_assoc, ← (Q.extend.extend.commute_even Q.dual_even _).eq, mul_assoc,
        ← map_mul]
      change c (coeff Q.parity (coeff Q.extend.parity (Q.dual * base _ (base _ _)))) = _
      rw [Q.dual_base, coeff_mark, coeff_mark, h4 S ((Finset.insert_subset_insert_iff hn').mp hS)]
      simp only [h7]
    · rw [h5 S hS', ← map_mul]
      change c (coeff Q.parity (coeff Q.extend.parity (base _ (base _ _)))) = _
      rw [coeff_base, map_zero, map_zero, ite_eq_right]
      rintro rfl
      exact hS' (Finset.mem_insert_self n T)

/-- Parameters for polarization exist for each finite set `T`. -/
theorem exists_polarization (P : Parameters R) (T : Finset ℕ) :
    ∃ (V : Type) (_ : Ring V) (_ : Algebra ℂ V) (Q : Parameters V),
      Nonempty (Polarization P T Q) := by
  obtain ⟨V, _, _, Q, φ, ε, c, h1, h2, h3, h4⟩ := exists_parameters P T
  let e (n : ℕ) : Q.evens := ⟨ε n, h1 n⟩
  have h (S : Finset ℕ) : ((∏ n ∈ S, e n : Q.evens) : V) = (S.sort.map ε).prod := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq S (· ≤ ·), Multiset.map_coe,
      Multiset.prod_coe, ← Subalgebra.coe_val, map_list_prod, List.map_map]
    rfl
  exact ⟨V, _, _, Q, ⟨φ, e, fun n => Subtype.ext (h2 n), h3, c, fun S hS x => by
    rw [h, h4 S hS]⟩⟩

end HTProof.Pairing.Quantum

end
