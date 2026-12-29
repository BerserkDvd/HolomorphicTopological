module

public import HTProof.Universal.IntrinsicGap
public import HTProof.Universal.DefectMarked

/-!
# The bound for a face in each order of the times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The property `Weighted` of a function of the positions and the Schwinger times is a bound for its
integral over the positions on the face of an edge `e`. The times are at most `L` and increase in
the order `σ` of the edges, and the integral is multiplied by the product of all times but `t_e`.
There are two versions for a given edge `j`. The bound is a constant times `√t_i / √t_j` for every
edge `i`, or a constant times `√t_j`.

The theorem `joint_weighted` proves this property for the integrand `jointIntegrand` of a tangential
and a normal graph, if the integrand does not contain `dt_e`, the inequality `Rank` holds for all
orders of the edges, and the strict inequality `Gap` holds in the order `σ`. It follows from
`gap_sector`, after the edges are put in the order `σ` and the times are divided by `L`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n p m b h t r s k l a : ℕ}
  {G : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  (ι : Fin (b+1) ↪ Fin (m+1))
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (K : Finset (Fin (m+1))) (U : Finset (Fin (b+1)))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (b+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f)
  (hr : Rank G B ι (h+t) (r+s)) (hd : Disjoint K (U.map ι))
  {tail : Bool} {e j : Fin (m+1)} {σ : Equiv.Perm (Fin (m+1))}
  (he : e ∉ K ∪ U.map ι)
  (hx : Gap tail (G.permEdges σ) (B.permEdges (order ι σ)) (sub ι σ) (h+t) (r+s) (σ.symm e) j)

include hg hb hτ hf hr hd he hx in
/-- **The bound for a face at every scale.** Let `B`, and `G` with the auxiliary edges `A`, be
connected. Let the inequality `Rank` hold for all orders of the edges, let `dt_e` not occur, and let
the strict inequality `Gap` hold in the order `σ`. Then the integral of `jointIntegrand` over the
positions has the bound `Weighted` for the face of `e` in this order. -/
theorem joint_weighted : Weighted tail e σ j (jointIntegrand G B ι I J K U q w f) := by
  refine ⟨converges ι I J K U q w A hg hb hτ hf hr hd,?_⟩
  intro L hL
  let R {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : Finset (Fin m)) := V.map σ.symm.toEmbedding
  have he' : σ.symm e ∉ R σ K ∪ (R (order ι σ) U).map (sub ι σ) := by
    unfold R
    rw [Finset.map_map,show (order ι σ).symm.toEmbedding.trans (sub ι σ) =
      ι.trans σ.symm.toEmbedding by ext i; simp [sub],← Finset.map_map]
    simpa using he
  obtain ⟨C,h0,h⟩ := gap_sector (sub ι σ) (sub_mono ι σ)
    (joint_estimate ι I J (R σ K) (R (order ι σ) U) q w A hg hb hτ hf hL σ)
    (inverse_estimate _ _ _) (disjoint ι σ hd) (hr σ (order ι σ)) he' hx
  refine ⟨C * L^m / (if tail then Real.sqrt L else 1),by split <;> positivity,fun u hu ht hm i => ?_⟩
  let v := fun i => u i / L
  have hp : ∀ a, 0 < (v ∘ σ) a := fun a => div_pos (hu _) hL
  have hs := h (v ∘ σ) hp (fun a b hab => div_le_div_of_nonneg_right (hm hab) hL.le)
    ((div_le_one hL).mpr (ht _))
  have hmap {a : ℕ} (ρ : Equiv.Perm (Fin a)) (V) : (R ρ V).map ρ.toEmbedding = V := by
    ext; simp [R]
  have hscale : L • ((v ∘ σ) ∘ σ.symm) = u := by
    funext a
    simp [v,mul_div_cancel₀ _ hL.ne']
  have hn : (multiplier (B.permEdges (order ι σ)) (R (order ι σ) U) (r+s)
      ((v ∘ σ) ∘ sub ι σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos (t := (v ∘ σ) ∘ sub ι σ) (fun i => hp _)).ne'
  rw [hmap,hmap,hscale,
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

end HTProof.Graph.Defect.Intrinsic
end
