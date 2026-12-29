module

public import HTProof.Universal.DefectJoint
public import HTProof.Universal.DefectSupport

/-!
# Bounds for small times of the integral over the positions

Layer U, for statement U8(a,b) of `SPEC.md` with a defect (section 7). The function `joint` of the
Schwinger times (`DefectJoint.lean`) is the integral over the positions of a function `f` times the
kernels of two graphs, `G` along the defect and `B` in the normal directions. If the two graphs
satisfy the condition `Rank`, and no time differential occurs in both kernels, it has the bound
`Majorized` at every scale (`joint_majorized`). So it is integrable over the times, and the lower
cutoff `ε` can be removed. The function `f` need not be a product of functions of the two kinds of
positions.

For the proof the times are ordered. The kernel of `B`, divided by its bound for these times and
integrated against `f` over the normal positions, gives a bounded set of functions of the positions
along the defect (`normal_uniform`). The bound for `G` is uniform on this set (`joint_estimate`),
and the product of the two bounds is integrable by `Rank`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology

variable {n p m h t r s k l a : ℕ}
  {G : Graph (n+1) (m+1)} {B : Graph (p+1) (m+1)}

/-- The inverse of the function `multiplier` satisfies the bound `Estimate` with the constant
one. -/
theorem inverse_estimate (B : Graph (p+1) (m+1)) (J : Finset (Fin (m+1))) (d : ℕ) :
    Estimate B J d (fun u => (multiplier B J d u : ℂ)⁻¹) := by
  refine ⟨1,one_pos.le,fun u hu _ _ => ?_⟩
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (multiplier_pos hu),one_mul,
    multiplier,inv_div,div_mul_cancel₀ _ (Finset.prod_pos fun i _ => hu i).ne']

variable (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (K U : Finset (Fin (m+1))) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f) {L : ℝ} (hL : 0 < L)

include hg hb hτ hf hL in
/-- In every order `σ` of the times, the integral over the positions times the function `multiplier`
of `B` satisfies the bound for the graph `G` along the defect. -/
theorem joint_estimate (σ : Equiv.Perm (Fin (m+1))) :
    Estimate (G.permEdges σ) K (h+t)
      (fun u => (multiplier (B.permEdges σ) U (r+s) u : ℂ) *
        joint G B I J (K.map σ.toEmbedding) (U.map σ.toEmbedding) q w f (L • (u ∘ σ.symm))) := by
  have ha : UniformTests (fun z : JointSpace n p h t r s => envelope A τ z.1) (fun _ : Unit => f) :=
    UniformTests.of_one (fun z : JointSpace n p h t r s => (envelope_mem A hτ z.1).1.le) hf
  have hu := (normal_uniform hb J w σ U hL).integrate (g := envelope A τ) (envelope_mem A hτ) ha
  obtain ⟨C,hc,hc'⟩ := scalar_estimate A hg hτ hu I q σ K hL
  refine ⟨C,hc,fun u hp hm hl => ?_⟩
  let v : Sector m := ⟨u,hp,hm,hl⟩
  have hv : L • (u ∘ σ.symm) ∈ posTimes (m+1) := fun i => mul_pos hL (hp _)
  have he := hc' ((),v) u hp hm hl
  dsimp only
  rw [joint_iterated _ _ _ _ _ _ A hg hb hτ hf hv]
  simp only [UniformKernel.applyTo,normalized,v,mul_left_comm (f _),integral_const_mul,
    mul_assoc] at he
  simpa only [mul_assoc] using he

variable (hr : Rank G B (h+t) (r+s)) (hd : Disjoint K U)

include hg hb hτ hf hL hr hd in
/-- **The bound for small times.** If the two graphs satisfy the condition `Rank`, and the sets `K`
and `U` of time differentials are disjoint, then the integral over the positions at the times `L u`
has the bound `Majorized`. -/
theorem joint_majorized :
    Majorized (fun u => joint G B I J K U q w f (L • u)) := by
  refine ⟨fun u hu => (joint_continuous I J K U q w A hg hb hτ hf (u := L • u)
    (fun e => mul_pos hL (hu e))).comp (x := u) (f := fun x => L • x) (by fun_prop),?_⟩
  let R (σ : Equiv.Perm (Fin (m+1))) (V : Finset (Fin (m+1))) := V.map σ.symm.toEmbedding
  have hd' (σ) : Disjoint (R σ K) (R σ U) := by simpa [R] using hd
  choose C h0 h using fun σ => sector_mul
    (joint_estimate I J (R σ K) (R σ U) q w A hg hb hτ hf hL σ)
    (inverse_estimate _ _ _) (hd' σ) (hr σ)
  refine ⟨∑ σ, C σ,Finset.sum_nonneg fun σ _ => h0 σ,fun u hu i => ?_⟩
  let σ := Tuple.sort u
  have hm : Monotone (u ∘ σ) := Tuple.monotone_sort u
  have hp : ∀ e, 0 < (u ∘ σ) e := fun e => (hu _ (Set.mem_univ _)).1
  have hs := h σ (u ∘ σ) hp hm (hu _ (Set.mem_univ _)).2
  have he (V) : (R σ V).map σ.toEmbedding = V := by ext; simp [R]
  have hx : u ∘ σ ∘ σ.symm = u := by funext e; simp
  have hn : (multiplier (B.permEdges σ) (R σ U) (r+s) (u ∘ σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos hp).ne'
  rw [he,he,Function.comp_assoc,hx,show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u,
    mul_comm (multiplier _ _ _ _ : ℂ),mul_inv_cancel_right₀ hn] at hs
  have hi : (u ∘ σ) 0 ≤ u i := by
    simpa using hm (show (0 : Fin (m+1)) ≤ σ.symm i from Fin.zero_le _)
  exact hs.trans (mul_le_mul (Finset.single_le_sum (f := C) (fun j _ => h0 j) (Finset.mem_univ σ))
    (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => h0 j))

end HTProof.Graph.Defect
end
