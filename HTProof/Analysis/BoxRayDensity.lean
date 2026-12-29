module

public import HTProof.Analysis.BoxSlices

/-!
# Integrals over ratios of times as densities on a face

Layer A, for statement U7 of `SPEC.md`, section 3. Let `S` be a set of coordinates of `ℝ^(m+1)`
which tend to zero together, and let `e ∈ S` be one of them, whose value is the common scale.
Instead of the other `m` coordinates one uses the outer ones, not in `S`, and the ratios of the
inner ones to the scale (`joinTimes e`). For a function `p` of these `m` variables
`integrateRatios e p` is the integral over the ratios in the unit cube. It is a function of the
outer variables, a density on the face where the coordinates in `S` are zero.

* `integrateRatios_eq` is Fubini's theorem for this density.
* `rayDensity p` is the sum of these densities over `e ∈ S`. On the unit cube its integral is the
  sum of the integrals of the `p e` over the cube (`rayDensity_cube`). On the box of the outer
  variables which belongs to a box with the zeros `S` it is the sum of the integrals over the boxes
  `ratios x y e` (`mass_rayDensity`).
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} (e : ↥S)

/-- The unit cube is the product of the unit cubes of the outer variables and of the ratios. -/
theorem joinTimes_cube :
    joinTimes e ⁻¹' cube (Fin m) 1 = cube (↥(Sᶜ)) 1 ×ˢ cube (↥(S.erase e.val)) 1 := by
  ext ⟨t,u⟩
  simp only [Set.mem_preimage, Set.mem_prod, cube, region, Set.mem_pi, Set.mem_univ,
    true_implies, Pi.zero_apply, joinTimes_apply]
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨l,hl⟩ := (splitIndex_bijective e).2 (.inl j)
      simpa [hl] using h l
    · intro j
      obtain ⟨l,hl⟩ := (splitIndex_bijective e).2 (.inr j)
      simpa [hl] using h l
  · rintro ⟨ht,hu⟩ l
    rcases splitIndex e l with j | j
    · exact ht j
    · exact hu j

/-- The integral of `p` over the ratios in the unit cube, as a function of the outer variables. -/
noncomputable def integrateRatios (p : (Fin m → ℝ) → ℂ) : Density S :=
  fun t => ∫ u in cube (↥(S.erase e.val)) 1, p (joinTimes e (t,u))

/-- **Fubini's theorem.** If the set `U` is the product of a set `V` of outer variables and the unit
cube of the ratios, the integral of `integrateRatios e p` over `V` is the integral of `p` over
`U`. -/
theorem integrateRatios_eq {p : (Fin m → ℝ) → ℂ} {U : Set (Fin m → ℝ)}
    {V : Set (↥(Sᶜ) → ℝ)} (hi : IntegrableOn p U)
    (h : joinTimes e ⁻¹' U = V ×ˢ cube (↥(S.erase e.val)) 1) :
    IntegrableOn (integrateRatios e p) V ∧
      (∫ t in V, integrateRatios e p t) = ∫ u in U, p u := by
  have hp := ((joinTimes_preserving e).integrableOn_comp_preimage
    (joinTimes e).measurableEmbedding).mpr hi
  have he := (joinTimes_preserving e).setIntegral_preimage_emb
    (joinTimes e).measurableEmbedding p U
  rw [h] at hp he
  have hp' : Integrable (p ∘ joinTimes e)
      ((volume.restrict V).prod (volume.restrict (cube (↥(S.erase e.val)) 1))) := by
    rw [Measure.prod_restrict]
    exact hp
  have hprod := integral_prod _ hp'
  rw [Measure.prod_restrict] at hprod
  exact ⟨hp'.integral_prod_left, hprod.symm.trans he⟩

/-- The sum over `e ∈ S` of the integrals of the functions `p e` over the ratios. It is a density on
the face where the coordinates in `S` are zero. -/
noncomputable def rayDensity (p : ↥S → (Fin m → ℝ) → ℂ) : Density S :=
  fun t => ∑ e : ↥S, integrateRatios e (p e) t

/-- **The integral of the density over the unit cube** of the outer variables is the sum over `e` of
the integrals of the `p e` over the unit cube of dimension `m`. -/
theorem rayDensity_cube {p : ↥S → (Fin m → ℝ) → ℂ}
    (hi : ∀ e, IntegrableOn (p e) (cube _ 1)) :
    IntegrableOn (rayDensity p) (cube _ 1) ∧
      (∫ t in cube _ 1, rayDensity p t) = ∑ e : ↥S, ∫ u in cube _ 1, p e u := by
  have h (e) := integrateRatios_eq e (hi e) (joinTimes_cube e)
  refine ⟨integrable_finsetSum _ (fun e _ => (h e).1), ?_⟩
  unfold rayDensity
  rw [integral_finsetSum _ (fun e _ => (h e).1)]
  exact Finset.sum_congr rfl fun e _ => (h e).2

/-- **The mass of the density in a box** `(x, y]` whose sides touch zero exactly for the coordinates
in `S` is the sum over `e` of the integrals of the `p e` over the boxes `ratios x y e`. -/
theorem mass_rayDensity {p : ↥S → (Fin m → ℝ) → ℂ} {x y : Fin (m + 1) → ℝ}
    (hx : zeros x = S) (hi : ∀ e, IntegrableOn (p e) (ratios x y e.val)) :
    mass S (rayDensity p) x y = ∑ e : ↥S, ∫ u in ratios x y e.val, p e u := by
  have h (e) := integrateRatios_eq e (hi e) (joinTimes_preimage e hx)
  unfold exterior at h
  rw [mass, ite_eq_left (show S ⊆ zeros x by rw [hx])]
  unfold rayDensity
  rw [integral_finsetSum _ (fun e _ => (h e).1)]
  exact Finset.sum_congr rfl fun e _ => (h e).2

end HTProof.BoxTrace
