module

public import HTProof.Universal.GraphPlaneSign
public import HTProof.Universal.GraphPlaneQuadratic

/-!
# The inner weight at fixed quotient times

Layer U, statement U7. Reorder the two sets of time coordinates.
The sign is independent of both marks. Integration over the inner
ratios followed by summation over the lower mark gives I of the
induced graph at the effective momentum.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Grassmann MeasureTheory BoxTrace Function

variable {n m s r a b H T : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)

noncomputable abbrev exteriorEquiv : Fin b ≃ ↥(Eᶜ) :=
  Equiv.ofBijective (fun j => ⟨S.eout j,Finset.mem_compl.mpr (S.outer_not_mem hE j)⟩) (by
    refine ⟨fun _ _ h => S.eout_injective (congrArg Subtype.val h), fun i => ?_⟩
    obtain ⟨j | j,hj⟩ := S.edge.symm.surjective i.val
    · exact False.elim (Finset.mem_compl.mp i.prop ((hE _).mpr ⟨j,hj⟩))
    exact ⟨j,Subtype.ext hj⟩)

theorem cornerTimes_join (i : Fin b) (e : Fin (a + 1)) (t : ↥(Eᶜ) → ℝ)
    (u : ↥(E.erase (S.ein e)) → ℝ) :
    cornerTimes (S.eout i) (S.ein e) (joinTimes (S.markEquiv hE e) (t,u)) =
      S.mergeT (faceTimes e (u ∘ S.ratioEquiv hE e)) (update (S.exteriorTimes hE t) i 1) := by
  have h := S.collisionTimes_merge hE t e 1 u
  erw [← collisionTimes_eq (S.markEquiv hE e) 1 t u, one_smul] at h
  have hf : ∀ j, factor (mask E ∘ (S.ein e).succAbove) 1 j = 1 := by
    intro j; simp [factor]
  have hr (p : Fin m → ℝ) : rescale (mask E ∘ (S.ein e).succAbove) 1 p = p := by
    funext j; simp [rescale,hf]
  change Fin.insertNth (α := fun _ => ℝ) (S.ein e) 1
    (rescale (mask E ∘ (S.ein e).succAbove) 1 (joinTimes (S.markEquiv hE e) (t,u))) = _ at h
  rw [hr] at h
  rw [cornerTimes,h]
  funext j
  obtain ⟨j|j,rfl⟩ := S.edge.symm.surjective j
  · rw [show S.edge.symm (.inl j) = S.ein j from rfl, update_of_ne (S.ein_ne_eout j i),
      mergeT_ein, mergeT_ein]
  · rw [show S.edge.symm (.inr j) = S.eout j from rfl]
    obtain rfl | hji := eq_or_ne j i
    · rw [update_self, mergeT_eout, update_self]
    rw [update_of_ne (S.eout_injective.ne hji), mergeT_eout, mergeT_eout, update_of_ne hji]

variable (T : ℕ) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
  (l : List (Fin (a + 1) × Fin H)) (w : List (Fin b × Fin H))

noncomputable def momentumAt (i : Fin b) (t : Fin b → ℝ) :=
  S.effectiveMomentum (S.outer.responseAt (update t i 1)) lam

noncomputable def outerDensity (i : Fin b) (t : Fin b → ℝ) : ℂ :=
  coeff Finset.univ (θ i * S.outer.omegaD T (lam ∘ S.vout) (z ∘ S.eout) w.get (update t i 1))

theorem planePair_join (hi : StrictMono S.ein) (ho : StrictMono S.eout) (h : S.InBlockOrder)
    (i : Fin b) (e : Fin (a + 1)) (t : ↥(Eᶜ) → ℝ) (u : ↥(E.erase (S.ein e)) → ℝ) :
    S.planePair T lam z l w (S.eout i) (S.ein e) (joinTimes (S.markEquiv hE e) (t,u)) =
      (-1 : ℂ) ^ pairExponent H T a r E *
        (S.inner.faceDensity T (S.momentumAt lam i (S.exteriorTimes hE t))
          (z ∘ S.ein) l.get e (u ∘ S.ratioEquiv hE e) *
          S.outerDensity T lam z w i (S.exteriorTimes hE t)) := by
  unfold planePair
  rw [S.cornerTimes_join hE]
  have hv (x : Fin (a + 1) → ℝ) (y : Fin b → ℝ) : S.mergeT x y ∘ S.ein = x :=
    funext (S.mergeT_ein x y)
  have ht (x : Fin (a + 1) → ℝ) (y : Fin b → ℝ) : S.mergeT x y ∘ S.eout = y :=
    funext (S.mergeT_eout x y)
  simp only [hv,ht]
  exact S.marked_coeff_product hE hi ho h H T i e _ _

theorem planePair_inner_I (hi : StrictMono S.ein) (ho : StrictMono S.eout) (h : S.InBlockOrder)
    (i : Fin b) (t : ↥(Eᶜ) → ℝ) :
    rayDensity (S := E) (fun e => S.planePair T lam z l w (S.eout i) e) t =
      (-1 : ℂ) ^ pairExponent H T a r E *
        (S.inner.I T (S.momentumAt lam i (S.exteriorTimes hE t)) (z ∘ S.ein) l.get *
          S.outerDensity T lam z w i (S.exteriorTimes hE t)) := by
  rw [rayDensity, ← (S.markEquiv hE).sum_comp, Graph.I, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_cube_equiv (S.ratioEquiv hE e), ← integral_mul_const, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => S.planePair_join hE T lam z l w hi ho h i e t u)

end HTProof.Graph.Split
