module

public import HTProof.Universal.DefectSharp
public import HTProof.Universal.IntrinsicConvergence
public import HTProof.Universal.IntrinsicSharpSector

/-!
# A power of the largest time in the bound for the integral over the positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral of a graph with
defect edges is described by a graph `G` along the defect, with all edges, and a graph `B` in the
normal directions, with the bulk edges only, as in `IntrinsicConvergence.lean`. Let their ranks
satisfy the inequality `Rank` of the power counting. If for the set of all edges it also holds with
a number `d` added to the smaller side (`Extra`), the bound for the integral over the positions
contains the factor `(√t)^d`, where `t` is the largest of the times (`joint_sharp`).

The times are first sorted by a permutation `σ`, which induces an order of the times of the bulk
edges. For a fixed order the bound is proved in `IntrinsicSharpSector.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n p m b h t r s k l a d : ℕ}
  {G : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  (j : Fin (b+1) ↪ Fin (m+1))
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (K : Finset (Fin (m+1))) (U : Finset (Fin (b+1)))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (b+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f)
  (hr : Rank G B j (h+t) (r+s)) (hd : Disjoint K (U.map j))
  (he : ∀ σ, Extra (G.permEdges σ) (B.permEdges (order j σ)) (h+t) (r+s) d K U)

include hg hb hτ hf hr hd he in
/-- **The bound with a power of the largest time** for the integral over the tangential and the
normal positions, if the inequality `Extra` holds with the number `d` for every order of the
edges. -/
theorem joint_sharp : Sharp d (jointIntegrand G B j I J K U q w f) := by
  refine ⟨converges j I J K U q w A hg hb hτ hf hr hd,?_⟩
  let R {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : Finset (Fin m)) := V.map σ.symm.toEmbedding
  have he' (σ) : Extra (G.permEdges σ) (B.permEdges (order j σ)) (h+t) (r+s) d
      (R σ K) (R (order j σ) U) := by simpa [Extra,R] using he σ
  choose C h0 h using fun σ => sharp_sector (sub j σ) (sub_mono j σ)
    (joint_estimate j I J (R σ K) (R (order j σ) U) q w A hg hb hτ hf one_pos σ)
    (inverse_estimate _ _ _) (disjoint j σ hd)
    (fun N M hn hm hM hs => hr σ (order j σ) N M hn hm hM hs) (he' σ)
  refine ⟨∑ σ, C σ,Finset.sum_nonneg fun σ _ => h0 σ,fun u hu e hm' i => ?_⟩
  let σ := Tuple.sort u
  have hm : Monotone (u ∘ σ) := Tuple.monotone_sort u
  have hp : ∀ e, 0 < (u ∘ σ) e := fun e => (hu _ (Set.mem_univ _)).1
  have hs := h σ (u ∘ σ) hp hm (hu _ (Set.mem_univ _)).2
  have hmap {a : ℕ} (ρ : Equiv.Perm (Fin a)) (V) : (R ρ V).map ρ.toEmbedding = V := by
    ext; simp [R]
  have hx : (u ∘ σ) ∘ σ.symm = u := by funext e; simp
  have hn : (multiplier (B.permEdges (order j σ)) (R (order j σ) U) (r+s)
      ((u ∘ σ) ∘ sub j σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos (t := (u ∘ σ) ∘ sub j σ) (fun i => hp _)).ne'
  rw [hmap,hmap,hx,one_smul,show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u,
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

end HTProof.Graph.Defect.Intrinsic
end
