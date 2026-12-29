module

public import HTProof.Universal.DefectConvergence
public import HTProof.Universal.DefectGap
public import HTProof.Universal.DefectJointLimit

/-!
# Bounds for small times with one time differential omitted

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The flux of a graph in the
direction of the Schwinger time of an edge `e` contains the differentials of all other times. This
file bounds such integrands. Let the times be at most `L`, and let the permutation `σ` put them in
increasing order. The property `Weighted tail e σ j F` says that the integral `f(u)` of `F` over the
positions converges absolutely, with

* `|f(u)| ∏_(l ≠ e) u_l √(u_(σ j)) ≤ C √(u_i)` for every `i`, if `tail` is false,
* `|f(u)| ∏_(l ≠ e) u_l ≤ C √(u_(σ j))`, if `tail` is true.

By `joint_weighted` the product of a function of the positions and of the kernels of two graphs has
this property, if the time differential of `e` does not occur in the kernels and no other one occurs
in both, and if the ranks of the two graphs satisfy `Rank` and, for the order `σ` of the edges, the
strict inequalities `Gap`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
variable {n p m : ℕ} {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}
  {K U : Finset (Fin (m+1))} {e j : Fin (m+1)} {σ : Equiv.Perm (Fin (m+1))}
  {tail : Bool} {E : Type} [MeasureSpace E] {F V : E × Times (m+1) → ℂ}

/-- The integral `f(u)` of `F` over the positions converges as in `Converges`, and at the times
`u ≤ L` in the order `σ` it satisfies the bound `|f(u)| ∏_(l ≠ e) u_l √(u_(σ j)) ≤ C √(u_i)` for
every `i`, or the bound `|f(u)| ∏_(l ≠ e) u_l ≤ C √(u_(σ j))` if `tail` is true. -/
structure Weighted (tail : Bool) (e : Fin (m+1)) (σ : Equiv.Perm (Fin (m+1))) (j : Fin (m+1))
    (F : E × Times (m+1) → ℂ) : Prop extends Converges F where
  /-- The bound, with a constant which depends on `L`. -/
  weight : ∀ {L : ℝ}, 0 < L → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (m+1),
    (∀ i, 0 < u i) → (∀ i, u i ≤ L) → Monotone (u ∘ σ) → ∀ i,
      ‖integratePos F u‖ * (∏ l ∈ Finset.univ.erase e, u l) * weightFactor tail (u (σ j)) ≤
        C * Real.sqrt (u (if tail then σ j else i))

/-- The function zero has the property `Weighted`. -/
theorem Weighted.zero : Weighted tail e σ j (fun _ : E × Times (m+1) => (0 : ℂ)) :=
  ⟨Converges.zero,fun _ => ⟨0,le_rfl,fun _ _ _ _ _ => by simp [integratePos]⟩⟩

/-- The property `Weighted` depends only on the values at positive times. -/
theorem Weighted.congr (hf : Weighted tail e σ j F)
    (he : ∀ z u, u ∈ posTimes (m+1) → F (z,u) = V (z,u)) : Weighted tail e σ j V := by
  refine ⟨hf.toConverges.congr he,fun hL => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.weight hL
  refine ⟨C,hc,fun u hu => ?_⟩
  rw [show integratePos V u = integratePos F u from integral_congr_ae
    (.of_forall fun z => (he z u hu).symm)]
  exact h u hu

/-- A constant multiple of a function with the property `Weighted` has this property. -/
theorem Weighted.mul (hf : Weighted tail e σ j F) (c : ℂ) :
    Weighted tail e σ j (fun z => c * F z) := by
  refine ⟨hf.toConverges.mul c,fun hL => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.weight hL
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hc,fun u hu ht hm i => ?_⟩
  rw [integratePos,integral_const_mul,norm_mul,mul_assoc ‖c‖,mul_assoc ‖c‖,mul_assoc ‖c‖]
  exact mul_le_mul_of_nonneg_left (h u hu ht hm i) (norm_nonneg _)

/-- A finite sum of functions with the property `Weighted` has this property. -/
theorem Weighted.sum {ι : Type} [Fintype ι] {w : ι → E × Times (m+1) → ℂ}
    (hw : ∀ a, Weighted tail e σ j (w a)) : Weighted tail e σ j (fun z => ∑ a, w a z) := by
  refine ⟨Converges.sum fun a => (hw a).toConverges,fun hL => ?_⟩
  choose C h0 h using fun a => (hw a).weight hL
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => h0 a,fun u hu ht hm i => ?_⟩
  rw [integratePos,integral_finsetSum _ (fun a _ => (hw a).fibre hu)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (Finset.prod_nonneg fun a _ => (hu a).le)) (by unfold weightFactor; split <;> positivity)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => h a u hu ht hm i

variable {h t r s k l a : ℕ}
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {φ : JointSpace n p h t r s → ℂ}
  (hφ : Enveloped (fun z => envelope A τ z.1) φ)
  (hr : Rank G B (h+t) (r+s)) (hd : Disjoint K U)
  (he : e ∉ K ∪ U)
  (hx : Gap tail (G.permEdges σ) (B.permEdges σ) (h+t) (r+s) (σ.symm e) j)

include hg hb hτ hφ hr hd he hx in
/-- **The bound for two graphs.** The integrand `jointIntegrand` of a function of all positions and
the kernels of two graphs has the property `Weighted`, if the differential of the time of `e` does
not occur in the kernels, no other one occurs in both, and the ranks satisfy `Rank` and, for the
order `σ` of the edges, `Gap`. -/
theorem joint_weighted : Weighted tail e σ j (jointIntegrand G B I J K U q w φ) := by
  refine ⟨⟨fun hs hp => joint_absolute _ _ _ _ _ _ _ hg hb hτ hφ hs hp,
    fun hu => joint_fibre _ _ _ _ _ _ _ hg hb hτ hφ hu,
    fun hL => joint_majorized I J _ _ q w A hg hb hτ hφ hL hr hd⟩,?_⟩
  intro L hL
  let R (V : Finset (Fin (m+1))) := V.map σ.symm.toEmbedding
  have hd' : Disjoint (R K) (R U) := by simpa [R] using hd
  have he' : σ.symm e ∉ R K ∪ R U := by simpa [R] using he
  obtain ⟨C,h0,h⟩ := gap_sector
    (joint_estimate I J (R K) (R U) q w A hg hb hτ hφ hL σ)
    (inverse_estimate _ _ _) hd' (hr σ) he' hx
  refine ⟨C * L^m / (if tail then Real.sqrt L else 1),by split <;> positivity,fun u hu ht hm i => ?_⟩
  let v := fun i => u i / L
  have hp : ∀ a, 0 < (v ∘ σ) a := fun a => div_pos (hu _) hL
  have hs := h (v ∘ σ) hp (fun a b hab => div_le_div_of_nonneg_right (hm hab) hL.le)
    ((div_le_one hL).mpr (ht _))
  have hmap (V) : (R V).map σ.toEmbedding = V := by ext; simp [R]
  have hscale : L • (v ∘ σ ∘ σ.symm) = u := by
    funext a
    simp [v,mul_div_cancel₀ _ hL.ne']
  have hn : (multiplier (B.permEdges σ) (R U) (r+s) (v ∘ σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos hp).ne'
  rw [hmap,hmap,Function.comp_assoc,hscale,
    show (∏ i, (v ∘ σ) i) = ∏ i, v i from Equiv.prod_comp σ v,
    mul_comm (multiplier _ _ _ _ : ℂ),mul_inv_cancel_right₀ hn,
    ← Finset.mul_prod_erase _ v (Finset.mem_univ e),Function.comp_apply,
    Function.comp_apply,Function.comp_apply,σ.apply_symm_apply] at hs
  have hv : 0 < v e := div_pos (hu e) hL
  rw [mul_left_comm _ (v e),mul_assoc (v e),← mul_assoc C,mul_comm _ (v e),
    mul_le_mul_iff_right₀ hv] at hs
  have hmin : u (σ 0) ≤ u i := by simpa using hm (Fin.zero_le (σ.symm i))
  simp only [v,Finset.prod_div_distrib,Finset.prod_const,Finset.card_erase_of_mem
    (Finset.mem_univ e),Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,
    Real.sqrt_div (hu _).le] at hs
  cases tail
  · simp only [weightFactor,Bool.false_eq_true,↓reduceIte,div_one,Real.sqrt_div (hu _).le] at hs ⊢
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hL), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < L^m), mul_right_comm C] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin) (by positivity))
  · simp only [weightFactor,↓reduceIte,mul_one] at hs ⊢
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L^m)] at hs
    exact hs.trans_eq (by ring)

end HTProof.Graph.Defect
end
