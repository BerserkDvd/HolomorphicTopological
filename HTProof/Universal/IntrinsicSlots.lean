module

public import HTProof.Universal.IntrinsicLocalization
public import HTProof.Universal.IntrinsicLaman
public import HTProof.Universal.DefectLocalKernel

/-!
# Saturation of tangent and normal slots

Section 7, U8(d). At equality each tangent position direction
occurs once per relative vertex. Each normal direction occurs
once per bulk vertex, and all remaining slots supply time forms.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n p m b h t r s : ℕ}

def Balanced (n p m b h t r s : ℕ) :=
  (m+1)*(h+t) + b*(r+s) = (h+t)*n + (r+s)*p + m

theorem balanced {D : Finset (Fin (n+1))} {G : Graph (n+1) (m+1)}
    (hd : D.Nonempty) (hl : Laman D G (G.edgeSet D) h t r s) :
    Balanced n Dᶜ.card m (G.edgeSet D)ᶜ.card h t r s := by
  have he := hl.1
  rw [tau_full D G hd] at he
  unfold Balanced
  zify
  push_cast at he
  linarith

theorem saturated {G : Graph (n+1) (m+1)} {B : Graph (p+1) b}
    {I : Finset (PosDir (n+1) h t)} {J : Finset (PosDir p r s)}
    {K : Finset (Fin (m+1))} {U : Finset (Fin b)} {D : Finset (Slot (m+1) h t)} {F : Finset (Slot b r s)}
    (hl : Balanced n p m b h t r s) (hk : K.card + U.card ≤ m)
    (hd : G.lift.slotConst (testFunctional K I) D ≠ 0)
    (hf : B.slotConst (testFunctional U J) F ≠ 0) :
    D.card + F.card = m ∧ (∀ c, (Dᶜ.filter fun i => i.2 = c).card = n) ∧
      (∀ c, (Fᶜ.filter fun i => i.2 = c).card = p) := by
  have hu (c) : (Dᶜ.filter fun i => i.2 = c).card ≤ n := by
    have he : (Dᶜ.filter fun i => i.2 = c) =
        (Finset.univ.filter fun i : Slot (m+1) h t => i.2 = c) \ D := by ext; simp [and_comm]
    rw [he]
    exact G.lift_slot_bound _ D hd c
  obtain ⟨ha,ha'⟩ := slot_total D hu
  obtain ⟨hb,hb'⟩ := slot_total F (normal_slots B J U F hf)
  rw [← clock_card _ _ _ _ hd,← clock_card _ _ _ _ hf] at hk
  unfold Balanced at hl
  exact ⟨by omega,ha' (by omega),hb' (by omega)⟩

end HTProof.Graph.Defect.Intrinsic
end
