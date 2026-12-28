module

public import HTProof.Universal.DefectSmear
public import HTProof.Universal.IntrinsicLine

/-!
# Integrating the spectators before a mixed collision

Section 7, U8(d). For a tight cluster the original position integral
equals a scalar test of its inner marked graph. Integrate the spectator
positions with all exterior times fixed. A single resulting function
works for every inner face and for all positive inner times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

local instance smearBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

def smear (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) (x : Inside D C h t r s) : ℂ :=
  ∫ w : Spectators D C h t r s,
    let z := ambient D (combine D C h t r s (x,w),frozen (G.edgeSet C) τ)
    externalTest D G E C u (a z.1) z y

def scalarFlow (b : Grassmann (PosDir n (h+r) (t+s))) (f : JointSpace n Dᶜ.card h t r s → ℂ)
    (e : Fin m) (ν : Times m) :=
  ∫ x : JointSpace n Dᶜ.card h t r s,
    let p := ambient D (x,ν)
    G.lift.zFactor u p * traceForm D G E e p b * f x

theorem smear_flow (had : E ⊆ G.edgeSet D) (hg : G.Connected) (ha : IsTestData a) (ht : tau D G E C h t r s = 0) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)),
    ∀ (τ : ↥(G.edgeSet C)ᶜ → ℝ) (ν : Times m), (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      flow D G E u a (G.innerEdge C i) ν = normalization D h r *
        scalarFlow (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get b
          (smear D G E C u a y τ) i (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) (innerSpecies G E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ _ ht'
  refine ⟨b,y,fun τ ν hp he i => ?_⟩
  have hi := (dominated D E u hg ha hp (GraphDir.time (G.innerEdge C i))).integrable
  rw [flow,position_fubini D C hi,scalarFlow,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only [smear]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  let z := combine D C h t r s (x,w)
  have H : externalTest D G E C u (a (merge D h t r s z)) (ambient D (z,ν)) =
      externalTest D G E C u (a (merge D h t r s z)) (ambient D (z,frozen (G.edgeSet C) τ)) := by
    refine externalTest_eq D G E C u (p := ambient D (z,ν))
      (q := ambient D (z,frozen (G.edgeSet C) τ)) rfl (fun j hj => ?_) _
    change ν j = frozen (G.edgeSet C) τ j
    rw [frozen,dite_eq_left (Finset.mem_compl.mpr hj)]
    exact he ⟨j,Finset.mem_compl.mpr hj⟩
  dsimp only
  rw [field_inside D G E C u had a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),map_smul,smul_eq_mul]
  exact congrArg (fun F : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
    normalization D h r * (_ * F y)) H

end HTProof.Graph.Defect.Intrinsic
end
