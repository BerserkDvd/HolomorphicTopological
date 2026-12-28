module

public import HTProof.Analysis.UniformKernel
public import HTProof.Universal.DefectIntegral

/-!
# Uniform sector estimates as bounds on kernels

Section 7, U8. A coefficient of the position integral on a test
monomial is a scalar kernel. Normalize by the sector monomial
before applying it to a family of tests.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open Grassmann MeasureTheory

variable {n m H T k a : ℕ} {ι : Type}

abbrev Positions (n H T : ℕ) := Fin n → Space H T

variable {G : Graph (n+1) (m+1)} {K : Finset (Fin (m+1))} {d : ℕ}

theorem FamilyEstimate.transfer {f u : ι → Times (m+1) → ℂ} (hf : FamilyEstimate G K d f)
    (b : ℝ) (hb : 0 ≤ b) (he : ∀ i t, (∀ e, 0 < t e) → ‖u i t‖ = b * ‖f i t‖) :
    FamilyEstimate G K d u := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨b*C,mul_nonneg hb hc,fun i t ht hm hl => ?_⟩
  rw [he i t ht,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i t ht hm hl) hb

theorem family_permute (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : ι → Form (Positions n H T) (PosDir n H T)}
    (hu : ∀ I, UniformTests (fun x => Real.exp (-A.quad x τ)) (fun i => Form.coeff I (u i)))
    (q : Fin k → Fin (m+1) × Fin H) (σ : Equiv.Perm (Fin (m+1))) (K : Finset (Fin (m+1))) :
    FamilyEstimate (G.permEdges σ) K (H+T)
      (fun i t => coeff (K.map σ.toEmbedding) (G.wA (u i) q (t ∘ σ.symm))) := by
  obtain ⟨c,hc⟩ := exists_coeff_map_perm σ K
  refine (family_estimate (G.permEdges σ) K A (hg.permEdges_append σ) hτ hu
    (Prod.map σ.symm id ∘ q)).transfer ‖c‖ (norm_nonneg _) ?_
  intro i t ht
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  have hs : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H+T)‖ = 1 := by
    rw [norm_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [G.coeff_wA_permEdges σ (u i) _ ht,hq,norm_mul,hs,one_mul,hc,norm_mul]
  rfl

theorem family_scaled (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : ι → Form (Positions n H T) (PosDir n H T)}
    (hu : ∀ I, UniformTests (fun x => Real.exp (-A.quad x τ)) (fun i => Form.coeff I (u i)))
    (q : Fin k → Fin (m+1) × Fin H) (σ : Equiv.Perm (Fin (m+1))) (K : Finset (Fin (m+1)))
    {L : ℝ} (hL : 0 < L) :
    FamilyEstimate (G.permEdges σ) K (H+T)
      (fun i t => coeff (K.map σ.toEmbedding) (G.wA (u i) q (L • (t ∘ σ.symm)))) := by
  let r := Real.sqrt L
  have hr : 0 < r := Real.sqrt_pos.mpr hL
  have he : r^2 = L := Real.sq_sqrt hL.le
  have hv (I) : UniformTests (fun x => Real.exp (-A.quad x fun b => (r^2)⁻¹ * τ b))
      (fun i => Form.coeff I (rescaleForm r (u i))) := by
    have hh := ((hu I).rescale r).const_mul ((r : ℂ)^I.card)
    have eq : (fun x : Positions n H T => Real.exp (-A.quad (r • x) τ))
        = fun x => Real.exp (-A.quad x fun b => (r^2)⁻¹ * τ b) := by
      funext x
      rw [A.quad_smul,A.quad_const_mul,div_inv_eq_mul,mul_comm]
    rw [eq] at hh
    exact (show (fun i => fun x => (r : ℂ)^I.card * Form.coeff I (u i) (r • x)) =
      fun i => Form.coeff I (rescaleForm r (u i)) from
      funext fun i => (funext (coeff_rescaleForm r (u i) I)).symm) ▸ hh
  let B := K.map σ.toEmbedding
  let c := (r : ℂ) ^ (H*n) * ((r : ℂ)⁻¹) ^ (k + H*(m+1) + 2*B.card)
  refine (family_permute A hg (τ := fun b => (r^2)⁻¹ * τ b)
    (fun i => mul_pos (inv_pos.mpr (pow_pos hr _)) (hτ i)) hv q σ K).transfer
    ‖c‖ (norm_nonneg _) ?_
  intro i t ht
  rw [← he,G.coeff_wA_scale (u i) q (t := t ∘ σ.symm) (fun i => ht _) hr,norm_mul]

def scalar (G : Graph (n+1) m) (I : Finset (PosDir n H T)) (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin H) (t : Times m) (x : Positions n H T) :=
  G.zFactor q (x,t) * testFunctional K I (G.anchoredForm 0 0 (x,t))

def simple (I : Finset (PosDir n H T)) (f : Positions n H T → ℂ) :
    Form (Positions n H T) (PosDir n H T) := fun x => f x • monomial I

theorem scalar_integral (G : Graph (n+1) m) (I : Finset (PosDir n H T)) (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin H) (t : Times m) (f : Positions n H T → ℂ) :
    (∫ x, f x * scalar G I K q t x) = coeff K (G.wA (simple I f) q t) := by
  rw [G.coeff_wA_eq_integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [simple,scalar,testFunctional_apply,map_smul,smul_mul_assoc,smul_eq_mul]
  ring

theorem simple_uniform (I : Finset (PosDir n H T)) {f : ι → Positions n H T → ℂ}
    {g : Positions n H T → ℝ} (hf : UniformTests g f) (J : Finset (PosDir n H T)) :
    UniformTests g (fun i => Form.coeff J (simple I (f i))) := by
  have he : (fun i => Form.coeff J (simple I (f i))) =
      fun i x => coeff J (monomial I) * f i x := by
    funext i x
    rw [Form.coeff,simple,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact hf.const_mul _

theorem scalar_estimate (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {f : ι → Positions n H T → ℂ}
    (hf : UniformTests (fun x => Real.exp (-A.quad x τ)) f)
    (I : Finset (PosDir n H T)) (q : Fin k → Fin (m+1) × Fin H)
    (σ : Equiv.Perm (Fin (m+1))) (K : Finset (Fin (m+1))) {L : ℝ} (hL : 0 < L) :
    FamilyEstimate (G.permEdges σ) K (H+T)
      (fun i t => ∫ x, f i x * scalar G I (K.map σ.toEmbedding) q (L • (t ∘ σ.symm)) x) := by
  simp_rw [scalar_integral]
  exact family_scaled A hg hτ (simple_uniform I hf) q σ K hL

theorem scalar_gauss {G : Graph (n+1) m} (hg : G.Connected) (I : Finset (PosDir n H T))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) :
    Gauss1 (posTimes m) (fun p : GraphSpace n m H T => scalar G I K q p.2 p.1) := by
  have h := (G.gauss1_anchoredWeight (T := T) hg (0 : Fin n → Fin H → ℂ) 0).mul_poly1
    ((G.poly1_zFactor q).mul
      ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply (testFunctional K I)))
  convert h using 1
  funext p
  rw [scalar,Graph.anchoredForm_eq_smul,map_smul,smul_eq_mul]
  ring

abbrev Sector (m : ℕ) :=
  {t : Times (m+1) // (∀ e, 0 < t e) ∧ Monotone t ∧ t (Fin.last m) ≤ 1}

def multiplier (G : Graph (n+1) (m+1)) (K : Finset (Fin (m+1))) (d : ℕ)
    (t : Times (m+1)) := (∏ e, t e) / mon t (power G d K)

theorem multiplier_pos {t : Times (m+1)} (ht : ∀ e, 0 < t e) : 0 < multiplier G K d t :=
  div_pos (Finset.prod_pos fun _ _ => ht _) (mon_pos ht _)

def normalized (G : Graph (n+1) (m+1)) (I : Finset (PosDir n H T))
    (q : Fin k → Fin (m+1) × Fin H) (σ : Equiv.Perm (Fin (m+1))) (K : Finset (Fin (m+1)))
    (L : ℝ) (t : Sector m) (x : Positions n H T) : ℂ :=
  (multiplier (G.permEdges σ) K (H+T) t.val : ℂ) *
    scalar G I (K.map σ.toEmbedding) q (L • (t.val ∘ σ.symm)) x

theorem normal_uniform (hg : G.Connected) (I : Finset (PosDir n H T))
    (q : Fin k → Fin (m+1) × Fin H) (σ : Equiv.Perm (Fin (m+1))) (K : Finset (Fin (m+1)))
    {L : ℝ} (hL : 0 < L) : UniformKernel volume (normalized G I q σ K L) := by
  refine ⟨fun t => ?_,?_⟩
  · exact ((scalar_gauss hg I (K.map σ.toEmbedding) q).integrable_fibre
      (μ := volume) (t₀ := L • (t.val ∘ σ.symm))
      (fun i => mul_pos hL (t.prop.1 _))).const_mul _
  intro α f hf
  let A : Graph (n+1) 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  have hga : (G.append A).Connected := by
    intro v w
    refine Relation.ReflTransGen.mono ?_ v w (hg v w)
    rintro v w ⟨e,he⟩
    exact ⟨Fin.castAdd 0 e,by rw [append_src_left,append_tgt_left]; exact he⟩
  have he : (fun x : Positions n H T => Real.exp (-A.quad x (fun _ => 1))) = 1 := by
    funext x
    simp [quad]
  obtain ⟨C,hc,h⟩ := scalar_estimate A hga (τ := fun _ => 1) (fun _ => one_pos)
    (f := f) (he.symm ▸ hf) I q σ K hL
  refine ⟨C,hc,fun i t => ?_⟩
  simp only [normalized,mul_left_comm (f i _),integral_const_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (multiplier_pos t.prop.1)]
  rw [multiplier,div_mul_eq_mul_div,div_le_iff₀ (mon_pos t.prop.1 _),mul_comm (∏ e, t.val e)]
  exact h i t.val t.prop.1 t.prop.2.1 t.prop.2.2

end HTProof.Graph.Defect
end
