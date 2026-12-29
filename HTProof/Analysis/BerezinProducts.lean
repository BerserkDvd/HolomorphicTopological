module

public import HTProof.Analysis.FrontGenerators
public import HTProof.Analysis.OneForms

/-!
# Berezin integrals of products of one-forms

Layer A of `SPEC.md`: no graph and no field appears here.

* `Grassmann.berezin_ext`: Berezin integration after an injective map of the generators.
* `Grassmann.berezin_map`: Berezin integration after a linear map of the one-forms.
* `Grassmann.coeff_berezin`: the coefficient at a product of generators in terms of the Berezin
  integral over some of them.
* `Grassmann.prod_ofFn_comm`: two ordered products of one-forms commute up to a sign.
* `Grassmann.berezin_prod_sub`: the integral over the generators `θ_i` of the ordered product of the
  one-forms `c_i θ_i - e_i θ_w` is the product of the `c_i`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

variable {J J₁ K : Type}

/-- Berezin integration after an injective map of the generators. -/
theorem berezin_ext {f : J₁ → J} (hf : Function.Injective f) (l : List J₁) (x : Grassmann J₁) :
    berezin (l.map f) (ext f x) = ext f (berezin l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, berezin, LinearMap.comp_apply]
    rw [contract_ext_same hf, ih]

/-- The Berezin integral after a linear map `f` of the one-forms, if the component of `f v` along
`g u` is `c` times the component of `v` along `k u`. -/
theorem berezin_map (f : (J₁ → ℂ) →ₗ[ℂ] (J → ℂ)) {c : ℂ} {g : K → J} {k : K → J₁}
    (h : ∀ u v, f v (g u) = c * v (k u)) (l : List K) (x : Grassmann J₁) :
    berezin (l.map g) (ExteriorAlgebra.map f x) =
      c ^ l.length • ExteriorAlgebra.map f (berezin (l.map k) x) := by
  induction l generalizing x with
  | nil => exact (one_smul _ _).symm
  | cons u l ih =>
    have h1 : (LinearMap.proj (g u) : (J → ℂ) →ₗ[ℂ] ℂ) ∘ₗ f = c • LinearMap.proj (k u) :=
      LinearMap.ext fun v => h u v
    have h2 : contract (g u) (ExteriorAlgebra.map f x) =
        c • ExteriorAlgebra.map f (contract (k u) x) := by
      refine (contractLeft_map f (LinearMap.proj (g u)) x).trans ?_
      rw [h1, map_smul, LinearMap.smul_apply, map_smul]
      rfl
    simp only [List.map_cons, berezin, LinearMap.comp_apply, List.length_cons]
    rw [h2, map_smul, ih, smul_smul, pow_succ']

/-- Two ordered products of one-forms commute up to the sign `(-1)` to the product of their
lengths. -/
theorem prod_ofFn_comm {m k : ℕ} {u : Fin m → Grassmann J} {v : Fin k → Grassmann J}
    (hu : ∀ i, ∃ w, u i = ExteriorAlgebra.ι ℂ w) (hv : ∀ i, ∃ w, v i = ExteriorAlgebra.ι ℂ w) :
    (List.ofFn u).prod * (List.ofFn v).prod =
      (-1 : ℂ) ^ (m * k) • ((List.ofFn v).prod * (List.ofFn u).prod) := by
  choose u' hu using hu
  choose v' hv using hv
  have h1 := prod_mul_prod_comm (List.ofFn u') (List.ofFn v')
  rwa [List.map_ofFn, List.map_ofFn, List.length_ofFn, List.length_ofFn,
    show _ ∘ u' = u from (funext hu).symm, show _ ∘ v' = v from (funext hv).symm] at h1

variable [LinearOrder J]

/-- The Berezin integral over the generators `θ_i` of the ordered product of the one-forms
`c_i θ_i - e_i θ_w` is the product of the `c_i`. -/
theorem berezin_prod_sub {l : List J} (hl : l.Nodup) {w : J} (hw : w ∉ l) (c e : J → ℂ) :
    berezin l (l.map fun i => c i • θ i - e i • θ w).prod = (l.map c).prod • 1 := by
  let v (i : J) : J → ℂ := c i • Pi.single i 1 - e i • Pi.single w 1
  have h1 (i : J) : c i • θ i - e i • θ w = ExteriorAlgebra.ι ℂ (v i) := by simp [v, θ]
  have h2 {i : J} (hi : i ∈ l) (j : J) : v j i = if i = j then c j else 0 := by
    have h3 : i ≠ w := fun h => hw (h ▸ hi)
    simp [v, Pi.single_apply, h3]
  have h3 := berezin_triangular l id v (hl.imp_of_mem fun hi _ h => by
    rw [id, h2 hi, ite_eq_right h]) 1 fun i _ => contract_one i
  rw [mul_one, List.map_id] at h3
  simp only [h1, h3, id]
  rw [List.map_congr_left fun i hi => (h2 hi i).trans (ite_eq_left rfl)]

variable [Fintype J]

/-- **The coefficient at a monomial which contains the generators in `l`.** Let the number `c` of
the other generators before `i` be the same for all `i` in `l`. The sign moves the generators in `l`
to the front. -/
theorem coeff_berezin {l : List J} (hl : l.Pairwise (· < ·)) {S T : Finset J} {c : ℕ}
    (hT : ∀ i ∈ l, i ∉ T ∧ (T.filter (· < i)).card = c) (hS : ∀ j, j ∈ S ↔ j ∈ l ∨ j ∈ T)
    (x : Grassmann J) : coeff S x = (-1 : ℂ) ^ (l.length * c) * coeff T (berezin l x) := by
  induction l generalizing S x with
  | nil =>
    rw [show S = T from Finset.ext fun j => by simp [hS]]
    simp [berezin]
  | cons i l ih =>
    have h1 := List.pairwise_cons.mp hl
    have h2 : S.filter (· < i) = T.filter (· < i) := Finset.ext fun j => by
      rw [Finset.mem_filter, Finset.mem_filter, hS, List.mem_cons]
      refine ⟨fun h => ⟨h.1.resolve_left ?_, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
      rintro (rfl | h3)
      · exact lt_irrefl _ h.2
      · exact lt_asymm h.2 (h1.1 j h3)
    rw [coeff_eq_contract ((hS i).mpr (.inl List.mem_cons_self)), h2, (hT i List.mem_cons_self).2,
      ih h1.2 (fun k hk => hT k (List.mem_cons_of_mem _ hk)) fun j => ?_, List.length_cons,
      Nat.succ_mul, add_comm, pow_add, mul_assoc]
    · rfl
    · rw [Finset.mem_erase, hS, List.mem_cons]
      refine ⟨fun h => h.2.imp_left fun h2 => h2.resolve_left h.1, fun h => ⟨?_, h.imp_left .inr⟩⟩
      rintro rfl
      exact h.elim (fun h => lt_irrefl _ (h1.1 _ h)) (hT _ List.mem_cons_self).1

end HTProof.Grassmann
end
