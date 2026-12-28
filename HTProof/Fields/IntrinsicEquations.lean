module

public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.IntrinsicSeparation
public import HTProof.Fields.EtaDiagonal

/-!
# Coupled equations with intrinsic defect fields

Section 7, D3 and D4 on finite homogeneous presentations. The defect
equation adds the pure intrinsic and mixed operations before testing
for vanishing. The two equations are equivalent to vanishing of the
scalar small-scale limits, and necessary for positive-scale consistency.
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

def eta : Local G.odd A r ⊗[ℂ] R :=
  ((theory G.odd A r).eta hd (compatible G.odd A hA r) P δ).val + mixedEta B Y χ hc

def Equations : Prop :=
  G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g = 0 ∧ eta B Y χ hA hd hc = 0

def localAnomaly : Response σ R :=
  (G.integratedClass φ).rTensor R (G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g).val +
    (integral G.odd A φ ψ).rTensor R (eta B Y χ hA hd hc)

theorem equations_iff : Equations B Y χ hG hA hd hc ↔
    ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      localAnomaly φ ψ B Y χ hG hA hd hc = 0 := by
  unfold localAnomaly
  rw [sum_eq_zero_iff G A hc]
  exact and_congr_left' ⟨fun h => by rw [h]; rfl,fun h => Subtype.ext h⟩

section Limits
variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

private theorem pure_limit {α : Type} {H T : ℕ} {F : PairingData α H T}
    {x : F.SpaceAt P (H+T)} (a : TestField F.odd H T σ J)
    (X : Presentation F P (H+T) x) (hf : F.fields.Compatible) (hp : 0 < H+T) :
    Tendsto (fun L => p (F.quantumDefect a P x hf hp L)) (𝓝[>] 0)
      (𝓝 (p ((F.integratedClass a).rTensor R (F.eta hp hf P x).val))) := by
  have he := (F.present_eta hp P.hbar X.word X.parity X.coeff P.bound).trans
    (F.eta_eq hp hf P x X.word X.parity X.coeff P.nil
      X.degree_eq X.mem X.homogeneous X.presents).symm
  rw [← he,F.interaction_present]
  refine (F.tendsto_defect_eta a P.hbar X.word X.parity X.coeff P.bound hp p).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  dsimp only
  rw [F.quantumDefect_eq a P x hf hp L hL X.word X.parity X.coeff
    X.degree_eq X.mem X.homogeneous X.presents P.nil]

theorem collapse :
    Tendsto (fun L => p (anomaly φ ψ B Y χ hG hA hd hc L)) (𝓝[>] 0)
      (𝓝 (p (localAnomaly φ ψ B Y χ hG hA hd hc))) := by
  simp only [anomaly,localAnomaly,eta,map_add,← obstruction_eta,← add_assoc]
  exact ((pure_limit p φ B hG (by omega)).add
    (pure_limit p (test G.odd A φ ψ) Y (compatible G.odd A hA r) hd)).add
      ((expansion φ ψ B Y χ P.bound).collapse p hc)

theorem lower_collapse [T2Space N] {b : ℕ} (hb : P.ideal^b = ⊥) :
    Tendsto (fun L => limUnder (𝓝[>] (0 : ℝ)) (fun ε => p (lower φ ψ B Y χ b ε L)))
      (𝓝[>] 0) (𝓝 (p (localAnomaly φ ψ B Y χ hG hA hd hc))) :=
  (collapse φ ψ B Y χ hG hA hd hc p).congr'
    (eventually_nhdsWithin_of_forall fun _ hL =>
      (lower_limit φ ψ B Y χ hG hA hd hc p hb hL).limUnder_eq.symm)

end Limits

theorem small_scale_iff : Equations B Y χ hG hA hd hc ↔
    ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
      (p : Module.Dual ℂ (Response σ R)),
      Tendsto (fun L => p (anomaly φ ψ B Y χ hG hA hd hc L)) (𝓝[>] 0) (𝓝 0) := by
  rw [equations_iff]
  constructor
  · intro hz σ J _ _ _ φ ψ p
    have ht := collapse φ ψ B Y χ hG hA hd hc p
    rwa [hz φ ψ,map_zero] at ht
  intro hz σ J _ _ _ φ ψ
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  exact hp (tendsto_nhds_unique (collapse φ ψ B Y χ hG hA hd hc p) (hz φ ψ p))

theorem equations_of_consistency
    (hz : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
        ∃ᶠ L in 𝓝[>] (0 : ℝ), anomaly φ ψ B Y χ hG hA hd hc L = 0) :
    Equations B Y χ hG hA hd hc := by
  apply (equations_iff B Y χ hG hA hd hc).mpr
  intro σ J _ _ _ φ ψ
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  apply hz φ ψ
  filter_upwards [(collapse φ ψ B Y χ hG hA hd hc p).eventually
    (isOpen_ne.mem_nhds hp)] with L hL
  exact fun he => hL (by rw [he,map_zero])

end HTProof.Pairing.Defect.Intrinsic
end
