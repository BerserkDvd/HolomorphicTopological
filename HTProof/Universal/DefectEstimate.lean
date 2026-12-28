module

public import HTProof.Universal.GraphCornerBound

/-!
# Bounds before multiplying the two forms on Schwinger space

Section 7, U6 and U8. Keep the rank of each greedy forest in the
estimate. A single block can have a singularity along a face. Only
the sum of the two rank contributions enters the integrability test.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann

variable {n m H T k a : ℕ}

def headSet (m N : ℕ) := Finset.univ.filter (fun e : Fin m => e.val < N)

def rk (G : Graph (n+1) m) (N : ℕ) := (G.tree.filter fun e => e.val < N).card

def power (G : Graph (n+1) m) (d : ℕ) (K : Finset (Fin m)) (e : Fin m) : ℤ :=
  2 - (if e ∈ K then 1 else 0) + ((if e ∈ G.tree then (d : ℤ) else 0) - d)

theorem sum_power (G : Graph (n+1) m) (d : ℕ) (K : Finset (Fin m)) (N : ℕ) (hn : N ≤ m) :
    ∑ e ∈ headSet m N, power G d K e =
      2 * (N : ℤ) - (headSet m N ∩ K).card + d * ((rk G N : ℤ) - N) := by
  have he : (headSet m N).card = N := by simp [headSet,Fin.card_filter_val_lt,min_eq_right hn]
  have hr : headSet m N ∩ G.tree = G.tree.filter fun e => e.val < N := by
    ext e
    simp [headSet,and_comm]
  simp only [power,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,he,hr,rk]
  ring

def mon (t : Fin m → ℝ) (b : Fin m → ℤ) := ∏ i, Real.sqrt (t i) ^ b i

theorem mon_pos {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b : Fin m → ℤ) : 0 < mon t b :=
  Finset.prod_pos fun i _ => zpow_pos (Real.sqrt_pos.mpr (ht i)) _

theorem mon_sub {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b c : Fin m → ℤ) :
    mon t (b-c) = mon t b / mon t c := by
  simp only [mon,Pi.sub_apply,zpow_sub₀ (Real.sqrt_pos.mpr (ht _)).ne',Finset.prod_div_distrib]

theorem mon_add {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b c : Fin m → ℤ) :
    mon t (b+c) = mon t b * mon t c := by
  simp only [mon,Pi.add_apply,zpow_add₀ (Real.sqrt_pos.mpr (ht _)).ne',Finset.prod_mul_distrib]

theorem mon_two (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    mon t (fun _ => 2) = ∏ i, t i := by
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_ofNat,Real.sq_sqrt (ht i).le]

/-- Abel summation with nonnegative prefix sums. -/
theorem compare {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) (hm : Monotone t)
    (hl : t (Fin.last m) ≤ 1) (b c : Fin (m+1) → ℤ)
    (hc : ∀ N, 1 ≤ N → N ≤ m+1 → ∑ i ∈ headSet (m+1) N, c i ≤
      ∑ i ∈ headSet (m+1) N, b i) : mon t b ≤ mon t c := by
  let a : Fin (m+1) → ℤ := fun i => if i = 0 then 1 else 0
  have h : mon t (b-c+a) ≤ Real.sqrt (t 0) := by
    refine prod_zpow_le_of_partial_sums_le _ (fun i => Real.sqrt_pos.mpr (ht i))
      (fun _ _ h => Real.sqrt_le_sqrt (hm h)) (by simpa using Real.sqrt_le_sqrt hl) _ ?_
    intro N hN hn
    have he := hc N hN hn
    dsimp only [headSet] at he
    simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,a,
      Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_zero]
    omega
  have ha : mon t a = Real.sqrt (t 0) := by
    unfold mon a
    simp [Finset.prod_ite_eq']
  rw [mon_add ht,ha,mon_sub ht] at h
  exact (div_le_one (mon_pos ht c)).mp
    (le_of_mul_le_mul_right (by simpa only [one_mul] using h) (Real.sqrt_pos.mpr (ht 0)))

variable (G : Graph (n+1) (m+1)) (K : Finset (Fin (m+1)))

def Estimate (d : ℕ) (f : (Fin (m+1) → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m+1) → ℝ, (∀ i, 0 < t i) → Monotone t →
    t (Fin.last m) ≤ 1 → ‖f t‖ * ∏ i, t i ≤ C * mon t (power G d K)

theorem slot_bound (D : Finset (Slot (m+1) H T))
    (l : Grassmann (GraphDir n (m+1) H T) →ₗ[ℂ] ℂ) (hD : G.slotConst l D ≠ 0)
    (hc : ∀ e, (D.filter fun i => i.1 = e).card = if e ∈ K then 1 else 0)
    {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) (hm : Monotone t) (hl : t (Fin.last m) ≤ 1) :
    ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖) *
      ∏ j ∈ G.tree, Real.sqrt (t j) ^ (2*H+T)) * ∏ e, t e ≤ mon t (power G (H+T) K) := by
  refine (G.monomial_le Finset.univ D ht).trans (compare ht hm hl _ _ ?_)
  intro N _ hn
  have h := G.sum_edgeExp_lower l K D hD N hn (fun e _ => hc e)
  have he : (headSet (m+1) N).card = N := by simp [headSet,Fin.card_filter_val_lt,min_eq_right hn]
  have hsum : ∑ i ∈ headSet (m+1) N, G.edgeExp Finset.univ D i =
      (∑ i ∈ headSet (m+1) N, G.edgeExp K D i) + 2 * (N : ℤ) -
        2 * (headSet (m+1) N ∩ K).card := by
    simp only [edgeExp,Finset.mem_univ,↓reduceIte,Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,he]
    ring
  rw [sum_power G _ _ _ hn,hsum]
  unfold headSet rk
  push_cast
  linarith

theorem plane_estimate (hg : G.Connected) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m+1) → Fin H → ℂ) (q : Fin k → Fin (m+1) × Fin H) :
    Estimate G K (H+T) (fun t => coeff K (G.omegaD T lam z q t)) := by
  obtain ⟨A,h0,hz,h⟩ := G.exists_norm_coeff_omegaD_le (T := T) hg K lam z q
  refine ⟨∑ D, A D,Finset.sum_nonneg fun D _ => h0 D,fun t ht hm hl => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h t ht) (Finset.prod_nonneg fun i _ => (ht i).le)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hd : G.slotConst (coeff K ∘ₗ fibreMap n (m+1) H T) D = 0
  · simp [hz D hd]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (slot_bound G K D _ hd
    (fun e => by_contra fun he => hd (G.slotConst_eq_zero_of_card K D e he)) ht hm hl) (h0 D)

def FamilyEstimate {ι : Type} (d : ℕ) (f : ι → (Fin (m+1) → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, (∀ e, 0 < t e) → Monotone t →
    t (Fin.last m) ≤ 1 → ‖f i t‖ * ∏ e, t e ≤ C * mon t (power G d K)

theorem family_estimate {ι : Type} (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : ι → Form (Fin n → Space H T) (PosDir n H T)}
    (hu : ∀ I, UniformTests (fun x => Real.exp (-A.quad x τ)) (fun j => Form.coeff I (u j)))
    (q : Fin k → Fin (m+1) × Fin H) :
    FamilyEstimate G K (H+T) (fun j t => coeff K (G.wA (u j) q t)) := by
  obtain ⟨Q,h0,hz,h⟩ := G.uniform_coeff_wA A hg hτ hu K q
  let b := ∏ j ∈ Finset.univ.filter (fun j : Fin a => Fin.natAdd (m+1) j ∈ (G.append A).tree),
    Real.sqrt (τ j) ^ (2*H+T)
  have hb : 0 ≤ b := Finset.prod_nonneg fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨∑ I, ∑ D, Q I D * b,Finset.sum_nonneg fun I _ => Finset.sum_nonneg
    fun D _ => mul_nonneg (h0 I D) hb,fun j t ht hm hl => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h t ht j) (Finset.prod_nonneg fun i _ => (ht i).le)).trans ?_
  simp only [Finset.sum_mul,G.prod_tree_append A,Fin.append_left,Fin.append_right]
  refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun D _ => ?_
  by_cases hd : G.slotConst (testFunctional K I) D = 0
  · simp [hz I D hd]
  have hs := slot_bound G K D _ hd (fun e => by_contra fun he =>
    hd (G.slotConst_testFunctional_eq_zero_of_card K I D e he)) ht hm hl
  exact le_trans (le_of_eq (by unfold b; ring))
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (h0 I D) hb))

theorem test_estimate (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Fin a → ℝ} (hτ : ∀ i, 0 < τ i) {u : Form (Fin n → Space H T) (PosDir n H T)}
    (hu : ∀ I, Enveloped (fun x => Real.exp (-A.quad x τ)) (Form.coeff I u))
    (q : Fin k → Fin (m+1) × Fin H) :
    Estimate G K (H+T) (fun t => coeff K (G.wA u q t)) := by
  obtain ⟨C,hc,h⟩ := family_estimate G K A hg hτ (u := fun _ : Unit => u)
    (fun I => UniformTests.of_one (fun _ => (Real.exp_pos _).le) (hu I)) q
  exact ⟨C,hc,h ()⟩

end HTProof.Graph.Defect
end
