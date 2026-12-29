module

public import HTProof.Analysis.Scaling
public import HTProof.Analysis.PermSign

/-!
# Linear functionals which are homogeneous for the scalings of the generators

Layer A of `SPEC.md`: no graph and no field appears here.

* `Grassmann.eq_mul_coeff_of_scale`: a linear functional on the Grassmann algebra which scales
  like the monomial of `K` under the scalings of the generators is a multiple of the
  coefficient of `K`.
* `Grassmann.exists_coeff_map_perm`: the coefficient of `σ K` is a constant times the
  coefficient of `K` after the relabelling of the generators by the permutation `σ`.
* `Grassmann.coeff_univ_θ_mul`: the top coefficient of `θ_e a` is a constant times the
  coefficient of `a` at the monomial of all the generators but `θ_e`.
* `Grassmann.coeff_univ_relabel_perm`: the relabelling of the generators by a permutation
  multiplies the top coefficient by the sign of the permutation.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

section Relabel

variable {J J' J'' : Type*}

/-- A relabelling after a scaling of the generators. -/
theorem relabel_scale (r : J → J') (κ : J' → ℂ) (a : Grassmann J') :
    relabel r (scale κ a) = scale (κ ∘ r) (relabel r a) := by
  have h : (relabel r).comp (scale κ) = (scale (κ ∘ r)).comp (relabel r) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, scale_ι,
      relabel_ι]
    rfl
  exact DFunLike.congr_fun h a

/-- Two relabellings compose. -/
theorem relabel_relabel (r : J → J') (r' : J' → J'') (a : Grassmann J'') :
    relabel r (relabel r' a) = relabel (r' ∘ r) a := by
  have h : (relabel r).comp (relabel r') = relabel (r' ∘ r) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, relabel_ι]
    rfl
  exact DFunLike.congr_fun h a

/-- The relabelling by the identity. -/
theorem relabel_id (a : Grassmann J) : relabel (id : J → J) a = a := by
  have h : relabel (id : J → J) = AlgHom.id ℂ (Grassmann J) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, relabel_ι, AlgHom.id_apply]
    rfl
  exact DFunLike.congr_fun h a

end Relabel

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- **A homogeneous functional is a multiple of a coefficient.** If a linear functional `L`
satisfies `L (scale κ a) = (∏_{j ∈ K} κ_j) L a` for all scalings `κ` without zeros, then
`L a = L (monomial K) * coeff K a`. -/
theorem eq_mul_coeff_of_scale (L : Grassmann J →ₗ[ℂ] ℂ) (K : Finset J)
    (h : ∀ κ : J → ℂ, (∀ j, κ j ≠ 0) → ∀ a, L (scale κ a) = (∏ j ∈ K, κ j) * L a)
    (a : Grassmann J) : L a = L (monomial K) * coeff K a := by
  classical
  have hzero : ∀ I : Finset J, I ≠ K → L (monomial I) = 0 := by
    intro I hI
    obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ I ↔ j ∈ K) := by
      by_contra hcon
      exact hI (Finset.ext fun j => by_contra fun hj => hcon ⟨j, hj⟩)
    have hκ := h (fun i => if i = j then 2 else 1) (fun i => by split_ifs <;> norm_num)
      (monomial I)
    rw [scale_monomial, map_smul, smul_eq_mul] at hκ
    have hp : ∀ S : Finset J, ∏ i ∈ S, (if i = j then (2 : ℂ) else 1)
        = if j ∈ S then 2 else 1 := fun S => by
      rw [Finset.prod_ite_eq']
    rw [hp, hp] at hκ
    by_cases hjI : j ∈ I
    · have hjK : j ∉ K := fun hK => hj ⟨fun _ => hK, fun _ => hjI⟩
      simp only [hjI, hjK, ↓reduceIte, one_mul] at hκ
      linear_combination hκ
    · have hjK : j ∈ K := by
        by_contra hK
        exact hj ⟨fun h => absurd h hjI, fun h => absurd h hK⟩
      simp only [hjI, hjK, ↓reduceIte, one_mul] at hκ
      linear_combination -hκ
  have hL : L = L (monomial K) • coeff K := monomial.ext fun I => by
    simp only [LinearMap.smul_apply, coeff, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with hIK
    · rw [hIK, mul_one]
    · rw [hzero I hIK, mul_zero]
  conv_lhs => rw [hL]
  rfl

/-- The coefficient of `K` after the relabelling by a permutation `σ` is a constant times the
coefficient of `σ K`. -/
theorem coeff_relabel_perm (σ : Equiv.Perm J) (K : Finset J) (a : Grassmann J) :
    coeff K (relabel (⇑σ) a)
      = coeff K (relabel (⇑σ) (monomial (K.map σ.toEmbedding)))
        * coeff (K.map σ.toEmbedding) a := by
  have h := eq_mul_coeff_of_scale ((coeff K) ∘ₗ (relabel (⇑σ)).toLinearMap)
    (K.map σ.toEmbedding) (fun κ _ a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [relabel_scale, coeff_scale, Finset.prod_map]
      rfl) a
  exact h

/-- **The coefficient of `σ K` in terms of the relabelled element.** For a permutation `σ` of
the generators there is a constant `c`, which depends on `σ` and `K` only, such that the
coefficient of `σ K` is `c` times the coefficient of `K` after the relabelling by `σ`. -/
theorem exists_coeff_map_perm (σ : Equiv.Perm J) (K : Finset J) :
    ∃ c : ℂ, ∀ a : Grassmann J,
      coeff (K.map σ.toEmbedding) a = c * coeff K (relabel (⇑σ) a) := by
  refine ⟨coeff (K.map σ.toEmbedding) (relabel (⇑σ.symm)
    (monomial ((K.map σ.toEmbedding).map σ.symm.toEmbedding))), fun a => ?_⟩
  have h := coeff_relabel_perm σ.symm (K.map σ.toEmbedding) (relabel (⇑σ) a)
  have hK : (K.map σ.toEmbedding).map σ.symm.toEmbedding = K := by
    ext j
    simp
  have hid : relabel (⇑σ.symm) (relabel (⇑σ) a) = a := by
    rw [relabel_relabel]
    have hfun : (⇑σ ∘ ⇑σ.symm) = (id : J → J) := funext fun j => σ.apply_symm_apply j
    rw [hfun, relabel_id]
  rw [hid] at h
  rw [h, hK]

/-- **The top coefficient of `θ_e a`.** It is a constant times the coefficient of `a` at the
monomial of all the generators but `θ_e`. -/
theorem coeff_univ_θ_mul (e : J) (a : Grassmann J) :
    coeff Finset.univ (θ e * a)
      = coeff Finset.univ (θ e * monomial (Finset.univ.erase e))
        * coeff (Finset.univ.erase e) a := by
  classical
  have hθ : ∀ κ : J → ℂ, scale κ (θ e) = κ e • θ e := fun κ => by
    rw [θ, scale_ι, ← map_smul]
    congr 1
    funext k
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · simp
  have h := eq_mul_coeff_of_scale ((coeff Finset.univ) ∘ₗ (LinearMap.mulLeft ℂ (θ e)))
    (Finset.univ.erase e) (fun κ hκ a => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      have h1 : scale κ (θ e * a) = κ e • (θ e * scale κ a) := by
        rw [map_mul, hθ, smul_mul_assoc]
      have h2 := coeff_scale κ Finset.univ (θ e * a)
      rw [h1, map_smul, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ κ (Finset.mem_univ e),
        mul_assoc] at h2
      exact mul_left_cancel₀ (hκ e) h2) a
  exact h

omit [Fintype J] in
/-- A generator after the relabelling by a permutation. -/
theorem relabel_θ (σ : Equiv.Perm J) (j : J) : relabel (⇑σ) (θ j) = θ (σ.symm j) := by
  classical
  rw [θ, relabel_ι, θ]
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]

omit [Fintype J] in
/-- Two generators anticommute. -/
theorem θ_mul_θ_comm (i j : J) : θ i * θ j = -(θ j * θ i) := by
  have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single i (1 : ℂ) : J → ℂ)
    (Pi.single j (1 : ℂ) : J → ℂ)
  exact eq_neg_of_add_eq_zero_left h

/-- **The top coefficient after the relabelling by a permutation** is the sign of the
permutation times the top coefficient. -/
theorem coeff_univ_relabel_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (a : Grassmann (Fin N)) :
    coeff Finset.univ (relabel (⇑σ) a)
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * coeff Finset.univ a := by
  classical
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Grassmann (Fin N),
      Θ = (List.ofFn (θ : Fin N → Grassmann (Fin N))).prod := ⟨_, rfl⟩
  have hber : berezin (List.finRange N) Θ = 1 := by
    rw [hΘ, List.ofFn_eq_map]
    exact berezin_prod_θ _ (List.nodup_finRange N)
  have hθ : ∀ (κ : Fin N → ℂ) (e : Fin N), scale κ (θ e) = κ e • θ e := fun κ e => by
    rw [θ, scale_ι, ← map_smul]
    congr 1
    funext k
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · simp
  have hscale : ∀ κ : Fin N → ℂ, scale κ Θ = (∏ j, κ j) • Θ := by
    intro κ
    rw [hΘ, map_list_prod, List.map_ofFn]
    have hcomp : (⇑(scale κ) ∘ (θ : Fin N → Grassmann (Fin N))) = fun j => κ j • θ j :=
      funext fun j => hθ κ j
    rw [hcomp, List.ofFn_eq_map, prod_map_smul', ← List.ofFn_eq_map, ← List.ofFn_eq_map,
      List.prod_ofFn]
  have hzero : ∀ I : Finset (Fin N), I ≠ Finset.univ → coeff I Θ = 0 := by
    intro I hI
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra h
      exact hI (Finset.eq_univ_iff_forall.mpr fun j => by_contra fun hj => h ⟨j, hj⟩)
    have h1 := coeff_scale (fun i => if i = j then (2 : ℂ) else 1) I Θ
    rw [hscale, map_smul, smul_eq_mul] at h1
    simp only [Finset.prod_ite_eq', Finset.mem_univ, hj, ↓reduceIte, one_mul] at h1
    linear_combination h1
  have hne : coeff Finset.univ Θ ≠ 0 := by
    intro h0
    have hΘ0 : Θ = 0 := by
      refine monomial.ext_elem fun I => ?_
      change coeff I Θ = coeff I 0
      rw [map_zero]
      by_cases hI : I = Finset.univ
      · rw [hI, h0]
      · exact hzero I hI
    rw [hΘ0, map_zero] at hber
    exact zero_ne_one hber
  have hrel : relabel (⇑σ) Θ = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • Θ := by
    rw [hΘ, map_list_prod, List.map_ofFn]
    have hcomp : (⇑(relabel (⇑σ)) ∘ (θ : Fin N → Grassmann (Fin N)))
        = (θ : Fin N → Grassmann (Fin N)) ∘ ⇑σ.symm := funext fun j => relabel_θ σ j
    rw [hcomp]
    have h := prod_ofFn_comp_perm 1 σ.symm (θ : Fin N → Grassmann (Fin N)) (fun e f => by
      rw [pow_one, neg_one_smul]
      exact θ_mul_θ_comm e f)
    rw [h, Equiv.Perm.sign_symm, pow_one]
  have hc : ∀ b : Grassmann (Fin N), coeff Finset.univ (relabel (⇑σ) b)
      = coeff Finset.univ (relabel (⇑σ) (monomial Finset.univ)) * coeff Finset.univ b := by
    intro b
    have h := coeff_relabel_perm σ Finset.univ b
    rw [Finset.map_univ_equiv] at h
    exact h
  have h1 := hc Θ
  rw [hrel, map_smul, smul_eq_mul] at h1
  have hconst : coeff Finset.univ (relabel (⇑σ) (monomial Finset.univ))
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) := (mul_right_cancel₀ hne h1).symm
  rw [hc a, hconst]

/-- A monomial is the product of its generators in increasing order. -/
theorem monomial_eq_prod_θ (I : Finset J) {k : ℕ} (h : I.card = k) :
    monomial I = (List.ofFn fun i : Fin k => θ (I.orderEmbOfFin h i)).prod := by
  subst h
  have h := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ J) (rfl : I.card = I.card)
  change monomial I = ExteriorAlgebra.ιMulti ℂ I.card
    ((Pi.basisFun ℂ J) ∘ (I.orderEmbOfFin rfl)) at h
  rw [ExteriorAlgebra.ιMulti_apply] at h
  rw [h]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, Pi.basisFun_apply, θ]

/-- The monomial of all generators `θ_0, …, θ_(N-1)` is their product in this order. -/
theorem monomial_univ_fin (N : ℕ) :
    monomial (Finset.univ : Finset (Fin N)) = ((List.finRange N).map θ).prod := by
  have h : (Finset.univ : Finset (Fin N)).card = N := by simp
  have e : (id : Fin N → Fin N) = (Finset.univ : Finset (Fin N)).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun _ => Finset.mem_univ _) strictMono_id
  rw [monomial_eq_prod_θ _ h, ← e, List.ofFn_eq_map]
  rfl

/-- **Moving a generator to the front.** The generator `θ_e` times the monomial of all the
other generators is `(-1)^e` times the monomial of all the generators. -/
theorem θ_mul_monomial_erase {N : ℕ} (e : Fin (N + 1)) :
    θ e * monomial (Finset.univ.erase e)
      = ((-1 : ℂ) ^ e.val) • monomial (Finset.univ : Finset (Fin (N + 1))) := by
  have hcard : (Finset.univ.erase e).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have h1 : e.succAbove = (Finset.univ.erase e).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun x => Finset.mem_erase.mpr ⟨Fin.succAbove_ne e x, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove e)
  have hcardu : (Finset.univ : Finset (Fin (N + 1))).card = N + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have h2 : (id : Fin (N + 1) → Fin (N + 1))
      = (Finset.univ : Finset (Fin (N + 1))).orderEmbOfFin hcardu :=
    Finset.orderEmbOfFin_unique hcardu (fun x => Finset.mem_univ _) strictMono_id
  rw [monomial_eq_prod_θ _ hcard, monomial_eq_prod_θ _ hcardu, ← h1, ← h2]
  have hperm := prod_ofFn_comp_perm 1 (Fin.cycleRange e).symm
    (θ : Fin (N + 1) → Grassmann (Fin (N + 1))) (fun a b => by
      rw [pow_one, neg_one_smul]
      exact θ_mul_θ_comm a b)
  rw [List.ofFn_succ, List.prod_cons] at hperm
  simp only [Function.comp_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ] at hperm
  rw [hperm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, pow_one]
  simp

/-- **The top coefficient of `θ_e a`, with its sign**: `(-1)^e` times the coefficient of `a` at
the monomial of all the generators but `θ_e`. -/
theorem coeff_univ_θ_mul_eq {N : ℕ} (e : Fin (N + 1)) (a : Grassmann (Fin (N + 1))) :
    coeff Finset.univ (θ e * a) = (-1 : ℂ) ^ e.val * coeff (Finset.univ.erase e) a := by
  have h1 : coeff Finset.univ (monomial (Finset.univ : Finset (Fin (N + 1)))) = 1 := by
    simp [coeff]
  rw [coeff_univ_θ_mul, θ_mul_monomial_erase, map_smul, smul_eq_mul, h1, mul_one]

end Grassmann

end HTProof
