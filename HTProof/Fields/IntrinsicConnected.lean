module

public import HTProof.Fields.IntrinsicReduction
public import HTProof.Universal.IntrinsicConnected

/-!
# The anomaly as a sum over connected sets of vertices

Layer F, for statement D8 of `SPEC.md`, section 7: steps for statements D3 and D4. The mixed graphs
are those with vertices in the bulk and on the defect. Their anomaly is the integral of the mixed
part of the vector field plus a rest `outer` (`IntrinsicReduction.lean`). `connectedInsertions` is a
sum over the mixed graphs `Γ` and the proper subsets `C` of their vertices for which `Γ[C]` is
connected. The term is the weight of `Γ[C]`, inserted into the integral over the times of the other
edges. `outer_local`: the rest is this sum.

With `insertions`, the sum over the graphs on the defect in which one vertex carries the mixed part
of the vector field and there are other vertices, this gives the following.

* `anomaly_comparison`: for all couplings, the anomaly plus `insertions` is the variation of the
  action of the bulk along eta, plus the variation of the action of the theory on the defect along
  `defectMC`, plus `connectedInsertions`.
* `anomaly_mc`: if the two equations hold, the anomaly is `connectedInsertions` minus `insertions`.
* `consistency_iff`: the anomaly is zero for all test fields and scales if and only if the two
  equations hold and the two sums are equal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)
variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (Z : Presentation (theory G.odd A r) P (h+t+1) (mixedVector B Y χ hd hc))
  {L : ℝ} (hL : 0 < L)

/-- The sum over the mixed graphs `Γ` and the proper subsets `C` of their vertices with a connected
graph `Γ[C]`. The term is the weight of `Γ[C]`, inserted into the integral over the times of the
other edges up to `L`. It is zero unless `τ(Γ[C]) = 0`. -/
def connectedInsertions (L : ℝ) : Response σ R :=
  (expansion φ ψ B Y χ P.bound).localCuts L

include hd hL in
/-- The anomaly of the mixed graphs minus the integral of the mixed part of the vector field is the
sum over the connected proper subsets of the vertices. -/
theorem outer_local :
    outer φ ψ B Y χ hc L = connectedInsertions φ ψ B Y χ L := by
  let X := expansion φ ψ B Y χ P.bound
  have he := X.reduction hc hL
  rw [X.anomaly_localCuts hd hc hL,add_assoc] at he
  exact (add_left_cancel he).symm

include hL in
/-- **The anomaly for all couplings.** The anomaly plus the insertions of the mixed part of the
vector field into the theory on the defect is the sum of the variations of the two actions, along
eta in the bulk and along `defectMC` on the defect, and of the sum over the connected proper subsets
of the vertices. -/
theorem anomaly_comparison :
    anomaly φ ψ B Y χ hG hA hd hc L + insertions φ ψ B Y χ hd hc Z L =
      G.actionVariation φ P g hG (Nat.lt_of_lt_of_le hc (by omega))
          (G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g) L +
        (theory G.odd A r).actionVariation (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
          hd (defectMC B Y χ hd hc hA) L + connectedInsertions φ ψ B Y χ L := by
  rw [reduction φ ψ B Y χ hG hA hd hc Z hL,outer_local φ ψ B Y χ hd hc hL]

include hL in
/-- If the two equations hold, the variations are zero, and the anomaly is the difference of the two
other sums. -/
theorem anomaly_mc (he : Equations B Y χ hG hA hd hc) :
    anomaly φ ψ B Y χ hG hA hd hc L =
      connectedInsertions φ ψ B Y χ L - insertions φ ψ B Y χ hd hc Z L := by
  obtain ⟨hb,hy⟩ := (mc_iff B Y χ hd hc hA hG).mp he
  have hr := anomaly_comparison φ ψ B Y χ hG hA hd hc Z hL
  rw [hb,hy,G.actionVariation_zero φ P g hG _ L hL,
    (theory G.odd A r).actionVariation_zero _ P δ _ _ L hL,zero_add,zero_add] at hr
  exact eq_sub_of_add_eq hr

/-- The anomaly is zero for all test fields and all scales if and only if the two equations hold and
the two sums in `anomaly_mc` are equal. -/
theorem consistency_iff :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
      (L : ℝ), 0 < L → anomaly φ ψ B Y χ hG hA hd hc L = 0) ↔
    Equations B Y χ hG hA hd hc ∧
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
        (L : ℝ), 0 < L →
          connectedInsertions φ ψ B Y χ L = insertions φ ψ B Y χ hd hc Z L := by
  constructor
  · intro hv
    have he := equations_of_consistency B Y χ hG hA hd hc
      (fun φ ψ => by
        apply Filter.Eventually.frequently
        exact eventually_nhdsWithin_of_forall fun L hL => hv φ ψ L hL)
    refine ⟨he,fun φ ψ L hL => ?_⟩
    exact sub_eq_zero.mp ((anomaly_mc φ ψ B Y χ hG hA hd hc Z hL he).symm.trans (hv φ ψ L hL))
  · rintro ⟨he,hi⟩
    intro σ J _ _ _ φ ψ L hL
    rw [anomaly_mc φ ψ B Y χ hG hA hd hc Z hL he,hi φ ψ L hL,sub_self]

end HTProof.Pairing.Defect.Intrinsic
end
