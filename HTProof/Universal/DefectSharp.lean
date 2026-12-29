module

public import HTProof.Universal.DefectConvergence
public import HTProof.Universal.DefectJointLimit
public import HTProof.Universal.GraphFaceScale

/-!
# Bounds for small times with a power of the largest time

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bounds of
`DefectProduct.lean` are refined by a power of the largest Schwinger time. The property `Gain b f`
says that on the unit cube

  `|f(u)| ∏ u_j ≤ C √(u_i) (√(u_e))^b`

for every `i`, if `u_e` is the largest time. The property `Sharp b F` says that the integral of `F`
over the positions converges absolutely and has this bound.

* `joint_sharp`: the product of a function of the positions and the kernels of two graphs has this
  property, if no time differential occurs in both kernels and the ranks of the two graphs satisfy
  `Rank` and the inequality `Extra` for the rank of all edges.
* `extra_of_card`: let a connected graph with a vertex on the defect satisfy `Rank`, and let `V` be
  a set of time differentials. Then the inequality `Extra` holds with the exponent `rate`, the
  number `τ` of the whole graph plus the number of the edges which are not in `V`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory

variable {n p m d c b : ℕ} {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}
  {K U : Finset (Fin (m+1))} {f g : Times (m+1) → ℂ}

/-- The inequality `(d+c) (m+1) + 1 + b + |K| + |U| ≤ d rk(G, m+1) + c rk(B, m+1) + 2 (m+1)` for the
ranks of all `m+1` edges in the two graphs. It gives the power `b` of the square root of the largest
time. The sets `K` and `U` contain the time differentials of the two forms. -/
def Extra (G : Graph (n+1) (m+1)) (B : Graph (p+1) (m+1)) (d c b : ℕ)
    (K U : Finset (Fin (m+1))) : Prop :=
  (d+c)*(m+1) + 1 + b + K.card + U.card ≤
    d * rk G (m+1) + c * rk B (m+1) + 2 * (m+1)

/-- The bound for the product of two coefficients at times in increasing order, with the power `b`
of the square root of the largest time. -/
theorem sharp_sector (hf : Estimate G K d f) (hg : Estimate B U c g) (hj : Disjoint K U)
    (hr : ∀ N, 1 ≤ N → N ≤ m+1 → (d+c)*N + 1 ≤ d * rk G N + c * rk B N + N)
    (he : Extra G B d c b K U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Times (m+1), (∀ i, 0 < t i) → Monotone t →
      t (Fin.last m) ≤ 1 → ‖f t * g t‖ * ∏ i, t i ≤
        C * (Real.sqrt (t 0) * Real.sqrt (t (Fin.last m)) ^ b) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨L,hl,hg⟩ := hg
  refine ⟨A*L,mul_nonneg ha hl,fun t ht hm ht1 => ?_⟩
  have hpos : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  let w := fun i : Fin (m+1) => if i = 0 then (1 : ℤ) else 0
  let z := fun i : Fin (m+1) => if i = Fin.last m then (b : ℤ) else 0
  have hpow : mon t (power G d K + power B c U - fun _ => 2) ≤ mon t (w+z) := by
    refine compare ht hm ht1 _ _ ?_
    intro N hN hn
    have hs : (headSet (m+1) N).card = N := by
      simp [headSet,Fin.card_filter_val_lt,min_eq_right hn]
    have h0 : (0 : Fin (m+1)) ∈ headSet (m+1) N := by simp [headSet]; omega
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      sum_power _ _ _ N hn,Finset.sum_const,nsmul_eq_mul,w,z,Finset.sum_ite_eq',h0,↓reduceIte,hs]
    by_cases hn' : N = m+1
    · subst N
      have hx : headSet (m+1) (m+1) = Finset.univ := by ext i; simp [headSet]; omega
      simp only [hx,Finset.univ_inter,Finset.mem_univ,↓reduceIte]
      unfold Extra at he
      zify at he
      push_cast
      linarith
    · have hx : Fin.last m ∉ headSet (m+1) N := by simp [headSet]; omega
      simp only [hx,↓reduceIte]
      have hcard : (headSet (m+1) N ∩ K).card + (headSet (m+1) N ∩ U).card ≤ N := by
        rw [← Finset.card_union_of_disjoint
          (hj.mono Finset.inter_subset_right Finset.inter_subset_right)]
        exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
          Finset.inter_subset_left)).trans hs.le
      have hr' := hr N hN hn
      zify at hr' hcard
      linarith
  have hw : mon t w = Real.sqrt (t 0) := by simp [mon,w,Finset.prod_ite_eq']
  have hz : mon t z = Real.sqrt (t (Fin.last m)) ^ b := by simp [mon,z,Finset.prod_ite_eq']
  rw [mon_sub ht,mon_add ht,mon_two _ ht,mon_add ht,hw,hz,div_le_iff₀ hpos] at hpow
  have h := mul_le_mul (hf t ht hm ht1) (hg t ht hm ht1)
    (mul_nonneg (norm_nonneg _) hpos.le) (mul_nonneg ha (mon_pos ht _).le)
  rw [norm_mul]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_mul_mul_comm _ (∏ i, t i) _ (∏ i, t i),mul_mul_mul_comm A _ L] at h
  rw [mul_assoc _ _ (∏ i, t i),mul_assoc _ _ (∏ i, t i)]
  exact h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg ha hl))

variable {E : Type} [MeasureSpace E] {F V : E × Times (m+1) → ℂ}

/-- On the unit cube `|f(u)| ∏ u_j ≤ C √(u_i) (√(u_e))^b` for every `i` and every `e` for which
`u_e` is the largest time. -/
def Gain (b : ℕ) (f : Times (m+1) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ timeCube (m+1), ∀ e, (∀ j, u j ≤ u e) → ∀ i,
    ‖f u‖ * ∏ j, u j ≤ C * (Real.sqrt (u i) * Real.sqrt (u e)^b)

/-- The integral of `F` over the positions converges as in `Converges`, and as a function of the
times it has the bound `Gain b`. -/
structure Sharp (b : ℕ) (F : E × Times (m+1) → ℂ) : Prop extends Converges F where
  /-- The bound with the power of the largest time. -/
  gain : Gain b (integratePos F)

/-- The function zero has the property `Sharp`. -/
theorem Sharp.zero : Sharp b (fun _ : E × Times (m+1) => (0 : ℂ)) :=
  ⟨Converges.zero,0,le_rfl,fun _ _ _ _ _ => by simp [integratePos]⟩

/-- The property `Sharp` depends only on the values at positive times. -/
theorem Sharp.congr (hf : Sharp b F)
    (he : ∀ z u, u ∈ posTimes (m+1) → F (z,u) = V (z,u)) : Sharp b V := by
  obtain ⟨C,hc,h⟩ := hf.gain
  refine ⟨hf.toConverges.congr he,C,hc,fun u hu => ?_⟩
  rw [show integratePos V u = integratePos F u from integral_congr_ae
    (.of_forall fun z => (he z u (fun i => (hu i (Set.mem_univ _)).1)).symm)]
  exact h u hu

/-- A constant multiple of a function with the property `Sharp` has this property. -/
theorem Sharp.mul (hf : Sharp b F) (c : ℂ) : Sharp b (fun z => c * F z) := by
  obtain ⟨C,hc,h⟩ := hf.gain
  refine ⟨hf.toConverges.mul c,‖c‖*C,mul_nonneg (norm_nonneg _) hc,fun u hu e hm i => ?_⟩
  rw [integratePos,integral_const_mul,norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u hu e hm i) (norm_nonneg _)

/-- A finite sum of functions with the property `Sharp` has this property. -/
theorem Sharp.sum {ι : Type} [Fintype ι] {w : ι → E × Times (m+1) → ℂ}
    (hw : ∀ j, Sharp b (w j)) : Sharp b (fun z => ∑ j, w j z) := by
  choose C h0 h using fun j => (hw j).gain
  refine ⟨Converges.sum fun j => (hw j).toConverges,∑ j, C j,
    Finset.sum_nonneg fun j _ => h0 j,fun u hu e hm i => ?_⟩
  rw [integratePos,integral_finsetSum _ (fun j _ => (hw j).fibre
    (fun a => (hu a (Set.mem_univ _)).1))]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (Finset.prod_nonneg fun a _ => (hu a (Set.mem_univ _)).1.le)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => h j u hu e hm i

section Joint
variable {h t r s k l a : ℕ}
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {φ : JointSpace n p h t r s → ℂ}
  (hφ : Enveloped (fun z => envelope A τ z.1) φ)
  (hr : Rank G B (h+t) (r+s)) (hd : Disjoint K U)
  (he : ∀ σ, Extra (G.permEdges σ) (B.permEdges σ) (h+t) (r+s) b K U)

include hg hb hτ hφ hr hd he in
/-- **The bound for two graphs.** The integrand `jointIntegrand` of a function of all positions and
the kernels of two graphs has the property `Sharp`, if the sets `K` and `U` of the time
differentials of the two kernels are disjoint, and if the ranks of the two graphs satisfy `Rank`
and, in every order of the edges, `Extra`. -/
theorem joint_sharp : Sharp b (jointIntegrand G B I J K U q w φ) := by
  refine ⟨⟨fun hs hp => joint_absolute _ _ _ _ _ _ _ hg hb hτ hφ hs hp,
    fun hu => joint_fibre _ _ _ _ _ _ _ hg hb hτ hφ hu,
    fun hL => joint_majorized I J _ _ q w A hg hb hτ hφ hL hr hd⟩,?_⟩
  let R (σ : Equiv.Perm (Fin (m+1))) (V : Finset (Fin (m+1))) := V.map σ.symm.toEmbedding
  have hd' (σ) : Disjoint (R σ K) (R σ U) := by simpa [R] using hd
  have he' (σ) : Extra (G.permEdges σ) (B.permEdges σ) (h+t) (r+s) b (R σ K) (R σ U) := by
    simpa [Extra,R] using he σ
  choose C h0 h using fun σ => sharp_sector
    (joint_estimate I J (R σ K) (R σ U) q w A hg hb hτ hφ one_pos σ)
    (inverse_estimate _ _ _) (hd' σ) (hr σ) (he' σ)
  refine ⟨∑ σ, C σ,Finset.sum_nonneg fun σ _ => h0 σ,fun u hu e hm' i => ?_⟩
  let σ := Tuple.sort u
  have hm : Monotone (u ∘ σ) := Tuple.monotone_sort u
  have hp : ∀ e, 0 < (u ∘ σ) e := fun e => (hu _ (Set.mem_univ _)).1
  have hs := h σ (u ∘ σ) hp hm (hu _ (Set.mem_univ _)).2
  have hmap (V) : (R σ V).map σ.toEmbedding = V := by ext; simp [R]
  have hx : u ∘ σ ∘ σ.symm = u := by funext e; simp
  have hn : (multiplier (B.permEdges σ) (R σ U) (r+s) (u ∘ σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos hp).ne'
  rw [hmap,hmap,Function.comp_assoc,hx,one_smul,
    show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u,
    mul_comm (multiplier _ _ _ _ : ℂ),mul_inv_cancel_right₀ hn] at hs
  have hi : (u ∘ σ) 0 ≤ u i := by
    simpa using hm (show (0 : Fin (m+1)) ≤ σ.symm i from Fin.zero_le _)
  have hlast : (u ∘ σ) (Fin.last m) = u e := by
    refine le_antisymm (hm' _) ?_
    simpa using hm (Fin.le_last (σ.symm e))
  rw [hlast] at hs
  exact hs.trans (mul_le_mul (Finset.single_le_sum (f := C) (fun j _ => h0 j) (Finset.mem_univ σ))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (by positivity)) (by positivity)
      (Finset.sum_nonneg fun j _ => h0 j))

end Joint

/-- The rank of all edges is the number of the edges in the spanning forest. -/
theorem rk_full (G : Graph (n+1) (m+1)) : rk G (m+1) = G.tree.card := by
  rw [rk,Finset.filter_true_of_mem (fun i _ => i.isLt)]

variable {h t r s : ℕ} {D : Finset (Fin n)} {A : Graph n (m+1)}

/-- The exponent for the component with the differentials of the times in `V`: the number `τ` of the
whole graph plus the number of the edges which are not in `V`. It is zero if this sum is
negative. -/
def rate (D : Finset (Fin n)) (A : Graph n (m+1)) (h t r s : ℕ)
    (V : Finset (Fin (m+1))) :=
  (tau D A Finset.univ h t r s + (m+1 : ℤ) - V.card).toNat

/-- If a vertex lies on the defect, the number `τ` of the whole graph is
`(h+t) (n-1) + (r+s) b - (d-1) (m+1) - 1`. Here `n` is the number of the vertices, `b` that of the
vertices in the bulk, `m+1` that of the edges, and `d = h+r+t+s`. -/
theorem tau_full (hd : D.Nonempty) (A : Graph n (m+1)) (h t r s : ℕ) :
    tau D A Finset.univ h t r s =
      ((h : ℤ) + t) * (n - 1 : ℤ) + ((r : ℤ) + s) * Dᶜ.card -
        (((h : ℤ) + t + r + s) - 1) * (m+1) - 1 := by
  have hn : (A.edgeList Finset.univ).length = m+1 := by simp [edgeList]
  have he := Finset.card_add_card_compl D
  rw [Fintype.card_fin] at he
  rw [tau,Graph.tau,loss,Finset.univ_inter,hn,Finset.card_univ,Fintype.card_fin]
  push_cast [Nat.cast_sub (Finset.card_pos.mpr hd)]
  zify at he
  rw [← he]
  ring

/-- For a connected graph with a vertex on the defect which satisfies `Rank` the inequality `Extra`
holds with the exponent `rate`, if the two forms have together at most as many time differentials as
`V` has elements. -/
theorem extra_of_card (ho : Off D A) (hg : A.Connected) (hd : D.Nonempty)
    (hr : Rank A.lift (pinned D A ho) (h+t) (r+s)) (v : Fin n)
    {V : Finset (Fin (m+1))} (hcard : K.card + U.card ≤ V.card) (σ : Equiv.Perm (Fin (m+1))) :
    Extra (A.lift.permEdges σ) ((pinned D A ho).permEdges σ) (h+t) (r+s)
      (rate D A h t r s V) K U := by
  have hV : V.card ≤ m+1 := by simpa using Finset.card_le_univ V
  have hx := hr σ (m+1) (by omega) le_rfl
  unfold Extra rate
  have ht := (A.lift.permEdges σ).le_card_tree_add_one (pin v)
    ((hg.lift_append_pin v).permEdges_append σ)
  have ht' : (n : ℤ) ≤ ((A.lift.permEdges σ).tree.card : ℤ) + 1 := by exact_mod_cast ht
  have hy := card_tree _ ((connected D A ho hg hd).permEdges σ)
  by_cases he : 0 ≤ tau D A Finset.univ h t r s + (m+1 : ℤ) - V.card
  · rw [rk_full,rk_full,hy]
    zify
    rw [Int.toNat_of_nonneg he,tau_full hd]
    zify at hcard
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (h : ℤ) + t by omega)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge he)]
    omega

end HTProof.Graph.Defect
end
