module

public import HTProof.Universal.GraphTightTime
public import HTProof.Universal.GraphInsert

/-!
# Moving the lower mark on the plane-wave form

Layer U, statement U7. The Euler relation for a tight vertex set
survives pinning the last vertex. It holds in every time degree,
so we can wedge it with the upper mark before taking the top coefficient.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Grassmann

variable {n m H T k : ℕ} {C : Finset (Fin (n + 1))} {e f : Fin m}

private theorem timeVec_cast (e : Fin m) :
    LinearMap.funLeft ℂ ℂ castDir (timeVec e : GraphDir (n + 1) m H T → ℂ) =
      (timeVec e : GraphDir n m H T → ℂ) := by
  funext j
  revert j
  refine Lex.rec ?_
  intro j
  cases j <;> simp [timeVec, castDir, GraphDir.time, GraphDir.pos, Pi.single_apply]

theorem Graph.tight_anchoredForm (G : Graph (n + 1) m) (hC : 2 ≤ C.card)
    (hτ : G.tau H T C = 0) (he : e ∈ G.edgeList C) (hf : f ∈ G.edgeList C)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    {p : GraphSpace n m H T} (hp : ∀ i, 0 < p.2 i) :
    (p.2 f : ℂ) • (θ (GraphDir.time e) * G.anchoredForm lam z p) =
      (p.2 e : ℂ) • (θ (GraphDir.time f) * G.anchoredForm lam z p) := by
  obtain ⟨W, hW, hrel, hdim⟩ := G.euler_subspace C hC
    (List.length_pos_of_mem he) (anchor n m H T p) fun i _ => hp i
  let v : GraphDir n m H T → ℂ := (p.2 f : ℂ) • timeVec e - (p.2 e : ℂ) • timeVec f
  let W' := W.map (LinearMap.funLeft ℂ ℂ (castDir (n := n) (m := m) (H := H) (T := T)))
  have hV : v ∈ W' := by
    refine ⟨_, hrel e he f hf, ?_⟩
    rw [map_sub, map_smul, map_smul, timeVec_cast, timeVec_cast]
    rfl
  have hcount : (C.card - 1) * (H + T) + (G.edgeList C).length =
      (H + T) * (G.edgeList C).length + 1 := by
    unfold Graph.tau at hτ
    zify [show 1 ≤ C.card by omega]
    push_cast at hτ
    linarith
  rw [hcount] at hdim
  let V := fun i => vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap i) p
  have hsub : (G.edgeList C).Sublist (List.finRange m) := List.filter_sublist
  have hs : (v :: (G.edgeList C).flatMap V).Sublist (v :: (List.finRange m).flatMap V) := by
    rw [List.flatMap_def, List.flatMap_def]
    exact ((hsub.map _).flatten).cons_cons _
  have hprod := prod_map_ι_eq_zero_of_sublist hs W' (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hV
    obtain ⟨i, hi, hwi⟩ := List.mem_flatMap.mp hw
    rw [show V i = _ from G.vecsAlong_anchored i p] at hwi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hwi
    exact Submodule.mem_map_of_mem (hW i hi b hb)) (by
      simpa [List.length_flatMap, V, vecsAlong_length, mul_comm] using
        (lt_of_le_of_lt (Submodule.finrank_map_le _ _) hdim :
          Module.finrank ℂ W' < (H + T) * (G.edgeList C).length + 1))
  rw [List.map_cons, List.prod_cons] at hprod
  have hzero : ExteriorAlgebra.ι ℂ v * G.anchoredForm lam z p = 0 := by
    rw [G.anchoredForm_apply lam z hp, mul_smul_comm]
    exact (congrArg (_ • ·) hprod).trans (smul_zero _)
  rw [show ExteriorAlgebra.ι ℂ v = (p.2 f : ℂ) • θ (GraphDir.time e) -
    (p.2 e : ℂ) • θ (GraphDir.time f) by
      simp only [v, map_sub, map_smul, θ, timeVec], sub_mul, smul_mul_assoc,
      smul_mul_assoc, sub_eq_zero] at hzero
  exact hzero


theorem Graph.tight_omegaD (G : Graph (n + 1) m) (hg : G.Connected) (hC : 2 ≤ C.card)
    (hτ : G.tau H T C = 0) (he : e ∈ G.edgeList C) (hf : f ∈ G.edgeList C)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    (t f : ℂ) • (θ e * G.omegaD T lam z q t) =
      (t e : ℂ) • (θ f * G.omegaD T lam z q t) := by
  let b := fun x : Fin n → Space H T => G.zFactor q (x,t) •
    fibreMap n m H T (G.anchoredForm lam z (x,t))
  have hi : ∀ K, Integrable (fun x => coeff K (b x)) volume := by
    intro K
    have h := (G.gauss1_insert hg lam z (coeff K ∘ₗ fibreMap n m H T) q).integrable_fibre
      (μ := volume) ht
    exact h.congr (.of_forall fun x => by simp only [b, map_smul, smul_eq_mul, LinearMap.comp_apply])
  have hlin (i) := Grassmann.integral_linear volume (LinearMap.mulLeft ℂ (θ i)) b hi
  simp only [LinearMap.mulLeft_apply] at hlin
  rw [G.omegaD_apply, ← hlin, ← hlin, ← Grassmann.integral_const_smul,
    ← Grassmann.integral_const_smul]
  refine congrArg (Grassmann.integral volume) (funext fun x => ?_)
  have h := congrArg (fibreMap n m H T) (G.tight_anchoredForm hC hτ he hf lam z (p := (x,t)) ht)
  simp only [map_smul] at h
  simp only [b, mul_smul_comm, time_fibre]
  rw [smul_comm (t f : ℂ), smul_comm (t e : ℂ), smul_comm (t f : ℂ),
    smul_comm (t e : ℂ), h]

end HTProof
