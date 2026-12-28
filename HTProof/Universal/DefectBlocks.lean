module

public import HTProof.Universal.DefectEstimate

/-!
# Simultaneous sectors for two graphs on the same edges

Section 7, U6 and U8. Reordering the Schwinger variables reorders
both graphs. The bounds below apply to each coefficient separately.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann Function

variable {n m H T k a : ℕ} {G : Graph (n+1) (m+1)} {K : Finset (Fin (m+1))} {d : ℕ}

abbrev Times (m : ℕ) := Fin m → ℝ
abbrev TimeForm (m : ℕ) := Times m → Grassmann (Fin m)

def Controlled (G : Graph (n+1) (m+1)) (d : ℕ) (f : TimeForm (m+1)) : Prop :=
  (∀ K, ∀ t : Times (m+1), (∀ i, 0 < t i) → ContinuousAt (fun x => coeff K (f x)) t) ∧
  (∀ (σ : Equiv.Perm (Fin (m+1))) K, Estimate (G.permEdges σ) K d
    (fun t => coeff (K.map σ.toEmbedding) (f (t ∘ σ.symm))))

theorem Estimate.transfer {u v : Times (m+1) → ℂ} (hu : Estimate G K d u)
    (b : ℝ) (hb : 0 ≤ b) (he : ∀ t, (∀ i, 0 < t i) → ‖v t‖ = b * ‖u t‖) :
    Estimate G K d v := by
  obtain ⟨C,h0,h⟩ := hu
  refine ⟨b*C,mul_nonneg hb h0,fun t ht hm hl => ?_⟩
  rw [he t ht,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht hm hl) hb

private theorem sign_norm (σ : Equiv.Perm (Fin (m+1))) (d : ℕ) :
    ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ d‖ = 1 := by
  rw [norm_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem plane (hg : G.Connected) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m+1) → Fin H → ℂ) (q : Fin k → Fin (m+1) × Fin H) :
    Controlled G (H+T) (G.omegaD T lam z q) := by
  refine ⟨fun K _ ht => G.continuousAt_coeff_omegaD hg T lam z q K ht,fun σ K => ?_⟩
  obtain ⟨c,hc⟩ := exists_coeff_map_perm σ K
  refine (plane_estimate (T := T) (G.permEdges σ) K (hg.permEdges σ)
    lam (z ∘ σ) (Prod.map σ.symm id ∘ q)).transfer ‖c‖ (norm_nonneg _) ?_
  intro t ht
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  rw [G.omegaD_permEdges T hg σ lam z _ ht,hq,map_smul,norm_smul,sign_norm,one_mul,hc,norm_mul]
  rfl

theorem test (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : Form (Fin n → Space H T) (PosDir n H T)}
    (hu : ∀ I, Enveloped (fun x => Real.exp (-A.quad x τ)) (Form.coeff I u))
    (q : Fin k → Fin (m+1) × Fin H) :
    Controlled G (H+T) (G.wA u q) := by
  refine ⟨fun K _ ht => G.continuousAt_coeff_wA A hg hτ hu K q ht,fun σ K => ?_⟩
  obtain ⟨c,hc⟩ := exists_coeff_map_perm σ K
  refine (test_estimate (G.permEdges σ) K A (hg.permEdges_append σ) hτ hu
    (Prod.map σ.symm id ∘ q)).transfer ‖c‖ (norm_nonneg _) ?_
  intro t ht
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  rw [G.coeff_wA_permEdges σ u _ ht,hq,norm_mul,sign_norm,one_mul,hc,norm_mul]
  rfl

theorem scaled_test (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : Form (Fin n → Space H T) (PosDir n H T)}
    (hu : ∀ I, Enveloped (fun x => Real.exp (-A.quad x τ)) (Form.coeff I u))
    (q : Fin k → Fin (m+1) × Fin H) {L : ℝ} (hL : 0 < L) :
    Controlled G (H+T) (fun t => G.wA u q (L • t)) := by
  let r := Real.sqrt L
  have hr : 0 < r := Real.sqrt_pos.mpr hL
  have he : r^2 = L := Real.sq_sqrt hL.le
  have ha := test A hg (τ := fun b => (r^2)⁻¹ * τ b)
    (fun i => mul_pos (inv_pos.mpr (pow_pos hr _)) (hτ i)) (enveloped_rescaleForm A hu r) q
  refine ⟨fun K t ht => ?_,fun σ K => ?_⟩
  · exact (G.continuousAt_coeff_wA A hg hτ hu K q (t₀ := L • t)
      (fun i => mul_pos hL (ht i))).comp (f := fun t => L • t) (by fun_prop)
  · let B := K.map σ.toEmbedding
    let c : ℂ := (r : ℂ) ^ (H*n) * ((r : ℂ)⁻¹) ^ (k + H*(m+1) + 2*B.card)
    refine (ha.2 σ K).transfer ‖c‖ (norm_nonneg _) ?_
    intro t ht
    rw [← he,G.coeff_wA_scale u q (t := t ∘ σ.symm) (fun i => ht _) hr,norm_mul]

end HTProof.Graph.Defect
end
