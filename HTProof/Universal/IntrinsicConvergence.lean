module

public import HTProof.Universal.IntrinsicJoint
public import HTProof.Universal.IntrinsicOrder
public import HTProof.Universal.DefectConvergence

/-!
# Convergence of the integral over the tangential and the normal positions

Layer U, for statements U8(a) and U8(b) of `SPEC.md` with a defect (section 7). The integral of a
graph with defect edges is described by two graphs: `G` has all `m+1` edges and gives the
propagators along the defect, and `B` has only the `b+1` bulk edges and gives the propagators in the
normal directions. Their edges are related by the inclusion `j`, and corresponding edges have the
same time. The test function `f` depends on the tangential and the normal positions together. In the
tangential positions it decays like a Gaussian along the edges of an auxiliary graph `A`. The graph
`B` is connected, and so is `G` with the edges of `A` added.

* `joint_estimate`: let the times be in the order `σ`. The integral over the normal positions,
  divided by the power counting bound of `B`, is a family of test functions of the tangential
  positions with uniform bounds. So the integral over the tangential positions satisfies the bound
  of `G` (`Estimate`).
* `converges`: suppose that the ranks of the two graphs satisfy the inequality `Rank` and that no
  time differential is taken from both factors. Then the integral over the positions converges
  absolutely and is bounded by an integrable function of the times (`Converges`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
variable {n p m b h t r s k l a : ℕ}
  {G : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  (j : Fin (b+1) ↪ Fin (m+1))
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s))
  (K : Finset (Fin (m+1))) (U : Finset (Fin (b+1)))
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (b+1) × Fin r)
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f) {L : ℝ} (hL : 0 < L)

include hg hb hτ hf hL in
/-- **The bound for one order `σ` of the times**: the integral over all positions, divided by the
bound of the normal graph `B`, satisfies the power counting bound of the graph `G` along the
defect. -/
theorem joint_estimate (σ : Equiv.Perm (Fin (m+1))) :
    Estimate (G.permEdges σ) K (h+t)
      (fun u => (multiplier (B.permEdges (order j σ)) U (r+s) (u ∘ sub j σ) : ℂ) *
        joint G B j I J (K.map σ.toEmbedding) (U.map (order j σ).toEmbedding)
          q w f (L • (u ∘ σ.symm))) := by
  have ha : UniformTests (fun z : JointSpace n p h t r s => envelope A τ z.1) (fun _ : Unit => f) :=
    UniformTests.of_one (fun z : JointSpace n p h t r s => (envelope_mem A hτ z.1).1.le) hf
  have hu := (normal_uniform hb J w (order j σ) U hL).integrate (g := envelope A τ)
    (envelope_mem A hτ) ha
  obtain ⟨C,hc,hc'⟩ := scalar_estimate A hg hτ hu I q σ K hL
  refine ⟨C,hc,fun u hp hm hl => ?_⟩
  let v : Sector b := ⟨u ∘ sub j σ,fun i => hp _,hm.comp (sub_mono j σ),
    (hm (Fin.le_last _)).trans hl⟩
  have hv : L • (u ∘ σ.symm) ∈ posTimes (m+1) := fun i => mul_pos hL (hp _)
  have he := hc' ((),v) u hp hm hl
  dsimp only
  rw [joint_iterated j _ _ _ _ _ _ A hg hb hτ hf hv]
  have ht : (u ∘ sub j σ) ∘ (order j σ).symm = (u ∘ σ.symm) ∘ j := restrict_time j σ u
  have hs : (L • (u ∘ σ.symm)) ∘ j = L • ((u ∘ σ.symm) ∘ j) := rfl
  simp only [UniformKernel.applyTo,normalized,v,ht,mul_left_comm (f _),integral_const_mul,
    mul_assoc] at he
  simpa only [hs,mul_assoc] using he

variable (hr : Rank G B j (h+t) (r+s)) (hd : Disjoint K (U.map j))
include hg hb hτ hf hr hd

/-- **The integral over the positions and the times converges**, if the ranks of the two graphs
satisfy `Rank` and the sets `K` and `U` of time differentials are disjoint. -/
theorem converges : Converges (jointIntegrand G B j I J K U q w f) := by
  refine ⟨fun hs hp => joint_absolute j _ _ _ _ _ _ A hg hb hτ hf hs hp,
    fun hu => joint_fibre j _ _ _ _ _ _ A hg hb hτ hf hu,?_⟩
  intro L hL
  refine majorized hr hd (fun u => joint G B j I J K U q w f (L • u)) ?_ ?_
  · intro u hu
    exact (joint_continuous j I J K U q w A hg hb hτ hf (u := L • u)
      (fun e => mul_pos hL (hu e))).comp (x := u) (f := fun x => L • x) (by fun_prop)
  intro σ
  refine ⟨_,_,joint_estimate j I J _ (U.map (order j σ).symm.toEmbedding) q w A hg hb hτ hf hL σ,inverse_estimate _ _ _,?_⟩
  intro u hu
  have hn : (multiplier (B.permEdges (order j σ)) (U.map (order j σ).symm.toEmbedding) (r+s)
      (u ∘ sub j σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplier_pos (t := u ∘ sub j σ) (fun i => hu _)).ne'
  have hm {l : ℕ} (ρ : Equiv.Perm (Fin l)) (V : Finset (Fin l)) :
      (V.map ρ.symm.toEmbedding).map ρ.toEmbedding = V := by ext; simp
  rw [hm,hm,mul_comm (multiplier _ _ _ _ : ℂ),mul_inv_cancel_right₀ hn]

end HTProof.Graph.Defect.Intrinsic
end
