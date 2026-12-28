module

public import HTProof.Fields.CompactModes

/-!
# Faithfulness for a fixed list of jet variables

Layer F, F3. Put the top form at a distinguished letter. Every
conserved momentum then gives a compact probe, with a nonzero
normalization independent of the momentum and the list length.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MeasureTheory Graph
open scoped Classical

variable {k H T : ℕ} (v : Fin k) (p : Fin k × Fin H → ℂ)

def probeVolume (H T : ℕ) : Grassmann (PosDir k H T) :=
  (List.ofFn fun j : Fin H => Grassmann.θ (toLex (v,Sum.inlₗ j))).prod *
    (List.ofFn fun j : Fin T => Grassmann.θ (toLex (v,Sum.inrₗ j))).prod

theorem probeVolume_pull :
    posEmbed (m := 0) (partialPull (fun _ => (0 : Fin 1)) (probeVolume v H T)) =
      ((GraphDir.posList : List (GraphDir 1 0 H T)).map Grassmann.θ).prod := by
  simp only [probeVolume,map_mul,map_list_prod,List.map_ofFn,Function.comp_def,
    partialPull_θ,posEmbed_θ,GraphDir.posList,List.finRange_succ,List.finRange_zero,
    List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.prod_append]
  rfl

def probeMass (H T : ℕ) : ℂ :=
  ((Real.pi ^ (-((H * 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    (↑(∫ z : Space H T, smallBump H T z) : ℂ)

theorem probeMass_ne (H T : ℕ) : probeMass H T ≠ 0 := by
  have h : Continuous (smallBump H T) := (smallBump H T).continuous
  have hp : 0 < ∫ z : Space H T, smallBump H T z :=
    integral_pos_of_integrable_nonneg_nonzero h
      (h.integrable_of_hasCompactSupport (smallBump H T).hasCompactSupport)
      (smallBump H T).nonneg' ((smallBump H T).pos_of_mem_ball
        (Metric.mem_ball_self (smallBump H T).rOut_pos)).ne'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne')
    (Complex.ofReal_ne_zero.mpr hp.ne')

def probeForm (T : ℕ) : TestForm k H T :=
  separatedForm (testMode v p T) (probeVolume v H T)

theorem probeForm_mass (hp : Conserved p) :
    vertexJet (probeForm v p T) 1 = probeMass H T := by
  have ho : Grassmann.coeff (∅ : Finset (Fin 0)) 1 = 1 := by
    have he : Grassmann.monomial (∅ : Finset (Fin 0)) = 1 := by
      rw [Grassmann.monomial_eq_prod_θ _ (Finset.card_empty),List.ofFn_zero,List.prod_nil]
    rw [← he]
    simp [Grassmann.coeff]
  have hu : variablesOf ([] : List (Fin k × Fin H)) = 1 := rfl
  rw [← hu,probeForm,vertexJet_variables (mode_regular v p _),vertexIntegral]
  have he (x : Fin 1 → Space H T) :
      vertexDensity (partialJet (fun _ : Fin k => (0 : Fin 1)) [] (probeForm v p T)) x =
        (smallBump H T (x 0) : ℂ) * ((Real.pi ^ (-((H * 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [vertexDensity,partialJet_nil,probeForm,separatedForm]
    simp only [Function.comp_apply,mode_diagonal v p hp,map_smul,probeVolume_pull,
      fibreMap_apply,Grassmann.berezin_prod_θ _ posList_nodup,map_one,smul_eq_mul,ho,mul_one]
  change (∫ x, vertexDensity (partialJet (fun _ : Fin k => (0 : Fin 1)) []
    (probeForm v p T)) x) = _
  simp only [he,integral_mul_const,probeMass]
  have hs : (∫ x : Fin 1 → Space H T, (smallBump H T (x 0) : ℂ)) =
      ∫ z : Space H T, (smallBump H T z : ℂ) :=
    (((volume_preserving_funUnique (Fin 1) (Space H T)).symm _).integral_comp'
      (fun x => (smallBump H T (x 0) : ℂ))).symm
  rw [hs,integral_complex_ofReal,mul_comm]

theorem probeForm_eval (hp : Conserved p) (P : Jets (Fin k) H) :
    vertexJet (probeForm v p T) P = MvPolynomial.eval p P * probeMass H T := by
  exact (EigenNearDiagonal.eval (mode_eigen v p (probeVolume v H T)) (mode_regular _ _ _) hp P).trans
    (congrArg (MvPolynomial.eval p P * ·) (probeForm_mass v p hp))

theorem probeForm_kernel (T : ℕ) (P : Jets (Fin k) H) :
    (∀ p, Conserved p → vertexJet (probeForm v p T) P = 0) ↔ P ∈ totals (Fin k) H := by
  rw [mem_totals_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [probeForm_eval v p hp,mul_eq_zero,or_iff_left (probeMass_ne _ _)]

end HTProof.Pairing
end
