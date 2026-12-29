module

public import HTProof.Universal.GraphTestCount

/-!
# Bounds on the form of a graph for ordered times

Layer U, for statements U6 and U8 of `SPEC.md` with a defect (section 7). Let the times of the edges
of a connected graph be ordered as the edges, `0 < t_0 ≤ … ≤ t_m ≤ 1`. The coefficient `f` of a
monomial `dt_K` in the form of the graph satisfies

  `|f(t)| ∏_e t_e ≤ C ∏_e (√t_e)^(p_e)`.

Here the exponent `p_e` (`power`) depends only on the dimension, on whether `e ∈ K`, and on whether
`e` belongs to the spanning forest `Graph.tree`, which is chosen greedily in the order of the edges.
This inequality is the definition `Estimate`. It is proved for the form `ω_Γ(λ, z)` of plane waves
(`plane_estimate`) and for the form `w_Γ[a]` of a test form `a` (`test_estimate`), also with one
constant for a family of test forms (`family_estimate`). For test forms one assumes that their
derivatives are bounded by a Gaussian in the differences of the positions along the edges of a
second graph. Then it suffices that the two graphs together are connected.

The form of a graph with vertices on a defect is the product of two such forms with the same times
(`DefectFactors.lean`). One factor alone need not be integrable at the times zero. So the exponents
are kept, and only their sum is used for the convergence (`DefectProduct.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann

variable {n m H T k a : ℕ}

/-- The first `N` of the `m` edges. -/
def headSet (m N : ℕ) := Finset.univ.filter (fun e : Fin m => e.val < N)

/-- The number of the edges of the greedy spanning forest among the first `N` edges. This is the
rank of the incidence vectors of the first `N` edges. -/
def rk (G : Graph (n+1) m) (N : ℕ) := (G.tree.filter fun e => e.val < N).card

/-- The exponent of `√t_e` in the bound for the coefficient of `dt_K` for a graph in `d` dimensions:
it is two, minus one if `e ∈ K`, minus `d` if `e` is not in the spanning forest. -/
def power (G : Graph (n+1) m) (d : ℕ) (K : Finset (Fin m)) (e : Fin m) : ℤ :=
  2 - (if e ∈ K then 1 else 0) + ((if e ∈ G.tree then (d : ℤ) else 0) - d)

/-- The sum of the exponents of the first `N` edges is `2 N + d (rk G N - N)`, minus the number of
these edges which are in `K`. -/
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

/-- The product `∏_i (√t_i)^(b_i)` with integers `b_i`. -/
def mon (t : Fin m → ℝ) (b : Fin m → ℤ) := ∏ i, Real.sqrt (t i) ^ b i

/-- The product `mon` is positive at positive times. -/
theorem mon_pos {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b : Fin m → ℤ) : 0 < mon t b :=
  Finset.prod_pos fun i _ => zpow_pos (Real.sqrt_pos.mpr (ht i)) _

/-- The product for a difference of exponents is the quotient. -/
theorem mon_sub {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b c : Fin m → ℤ) :
    mon t (b-c) = mon t b / mon t c := by
  simp only [mon,Pi.sub_apply,zpow_sub₀ (Real.sqrt_pos.mpr (ht _)).ne',Finset.prod_div_distrib]

/-- The product for a sum of exponents is the product. -/
theorem mon_add {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (b c : Fin m → ℤ) :
    mon t (b+c) = mon t b * mon t c := by
  simp only [mon,Pi.add_apply,zpow_add₀ (Real.sqrt_pos.mpr (ht _)).ne',Finset.prod_mul_distrib]

/-- If all exponents are two, `mon` is the product of the times. -/
theorem mon_two (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    mon t (fun _ => 2) = ∏ i, t i := by
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_ofNat,Real.sq_sqrt (ht i).le]

/-- **Comparison of two products of powers.** Let `0 < t_0 ≤ … ≤ t_m ≤ 1`. If for every `N` the sum
of the first `N` exponents in `c` is at most that in `b`, then `mon t b ≤ mon t c`. -/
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

/-- The bound `|f(t)| ∏_e t_e ≤ C ∏_e (√t_e)^(power G d K e)` for all ordered times
`0 < t_0 ≤ … ≤ t_m ≤ 1`. -/
def Estimate (d : ℕ) (f : (Fin (m+1) → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m+1) → ℝ, (∀ i, 0 < t i) → Monotone t →
    t (Fin.last m) ≤ 1 → ‖f t‖ * ∏ i, t i ≤ C * mon t (power G d K)

/-- The bound for one term in the expansion of the product of the propagators. A *slot* is a
one-form `dy^a` or `ds^b` of an edge, and `D` is the set of the slots for which the term with `dt_e`
is taken. -/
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

/-- **The form `ω_Γ(λ, z)`** of a connected graph, with derivatives in the shifts along the word
`q`, satisfies the estimate. -/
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

/-- The bound of `Estimate` for all functions of a family, with one constant. -/
def FamilyEstimate {ι : Type} (d : ℕ) (f : ι → (Fin (m+1) → ℝ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, (∀ e, 0 < t e) → Monotone t →
    t (Fin.last m) ≤ 1 → ‖f i t‖ * ∏ e, t e ≤ C * mon t (power G d K)

/-- **For a family of test forms** `u_j` the forms of the graph satisfy the estimate with one
constant, if the derivatives of the `u_j` have common Gaussian bounds. The Gaussian is that of the
edges of a second graph `A` at fixed times `τ`, and `G` and `A` together are connected. -/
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

/-- **The form of a graph with the test form `u`** satisfies the estimate, if the derivatives of `u`
have Gaussian bounds as in `family_estimate`. -/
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
