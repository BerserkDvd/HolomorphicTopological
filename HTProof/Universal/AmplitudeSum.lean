module

public import HTProof.Universal.DiagonalVertex
public import HTProof.Universal.GraphInteriorFace

/-!
# Linearity of the limiting amplitude in the test form

Layer U, for D3. First sum at fixed positive Schwinger times
by absolute convergence in the positions. Then use the integrable
bounds on the open cube, without a common lower cutoff.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory BoxTrace

variable {n m H T k : ℕ} (G : Graph n m)

theorem coeff_boxIntegral (a : TestForm n H T) (q : Fin k → Fin m × Fin H) (t : Fin m → ℝ) :
    Grassmann.coeff Finset.univ (G.wD a q t) =
      ∫ x, G.boxIntegrand a q (Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H T) (x,t) := by
  rw [wD,fibreIntegral_eq_fibre,Form.fibre,Grassmann.coeff_integral]
  rfl

theorem coeff_wD_sum {ι : Type} (s : Finset ι) (a : ι → TestForm n H T)
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ j, 0 < t j) :
    Grassmann.coeff Finset.univ (G.wD (∑ i ∈ s, a i) q t) =
      ∑ i ∈ s, Grassmann.coeff Finset.univ (G.wD (a i) q t) := by
  let l := Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H T
  simp only [coeff_boxIntegral]
  rw [← integral_finsetSum s (fun i _ => G.fibre_absolute q l hg (ha i) ht)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [boxIntegrand,testForm,Pi.mul_apply,Finset.sum_apply,map_sum,Finset.sum_mul,Finset.smul_sum]
    rfl

theorem WL_sum {ι : Type} (s : Finset ι) (a : ι → TestForm n H T) (ha : ∀ i, IsTestData (a i))
    (hg : G.Connected) (hm : 0 < m) (hd : 0 < H+T) (q : Fin k → Fin m × Fin H)
    {L : ℝ} (hL : 0 < L) :
    G.WL (∑ i ∈ s, a i) q L = ∑ i ∈ s, G.WL (a i) q L := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change (∫ t in cube (Fin (m+1)) L, Grassmann.coeff Finset.univ (G.wD (∑ i ∈ s, a i) q t)) =
    ∑ i ∈ s, ∫ t in cube (Fin (m+1)) L, Grassmann.coeff Finset.univ (G.wD (a i) q t)
  rw [← integral_finsetSum s (fun i _ => G.integrableOn_wD hg hd (ha i) q hL)]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun t ht => ?_
  exact G.coeff_wD_sum s a ha hg q (fun j => (ht j (Set.mem_univ _)).1)

/-- The amplitude is linear in the test form for constant factors. -/
theorem WL_scale (a : TestForm n H T) (q : Fin k → Fin m × Fin H) (L : ℝ) (c : ℂ) :
    G.WL (c • a) q L = c * G.WL a q L := by
  rw [WL,WL,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [coeff_boxIntegral,coeff_boxIntegral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [boxIntegrand,testForm,Pi.mul_apply,Pi.smul_apply,map_smul,smul_mul_assoc,
    smul_eq_mul]
  ring

theorem WL_perm_word (a : TestForm n H T) {u v : List (Fin m × Fin H)}
    (h : u.Perm v) (L : ℝ) : G.WL a u.get L = G.WL a v.get L := by
  unfold WL
  rw [G.wD_perm_word a h]

end HTProof.Graph
end
