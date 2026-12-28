module

public import HTProof.Universal.GraphConverge
public import HTProof.Analysis.BoxCorners

/-!
# Statement U6: the integral `I_Γ` under a permutation of the edges

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.I_permEdges`: for a connected graph, a permutation `σ` of the order of the edges
multiplies `∂_z^q I_Γ(λ; z)` by `sign(σ)^(H+T+1)`, the word `q` being transported by `σ`: the
factor `sign(σ)^(H+T)` of `ω_Γ` (`Graph.omegaD_permEdges`) and one more sign for the
orientation of the boundary of the cube of Schwinger times. The face of the edge `e₀` of the
reordered graph is the face of the edge `σ e₀` of the graph, with its coordinates permuted
(`exists_face_perm`, `Graph.faceDensity_permEdges`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The density on the face of the edge `e₀` of the reordered graph is `sign(σ)^(H+T+1)` times
the density on the face of the edge `σ e₀` of the graph, at the permuted times. -/
theorem Graph.faceDensity_permEdges (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (T : ℕ)
    (σ : Equiv.Perm (Fin (m + 1))) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (hτ : ∀ j, σ (e₀.succAbove j) = (σ e₀).succAbove (τ j)) {t' s : Fin m → ℝ}
    (ht' : t' ∈ timeCube m) (hs : ∀ j, s (τ j) = t' j) :
    (G.permEdges σ).faceDensity T lam (z ∘ σ) q e₀ t'
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T + 1)
        * G.faceDensity T lam z (Prod.map σ id ∘ q) (σ e₀) s := by
  have htimes : (fun e => faceTimes e₀ t' (σ.symm e)) = faceTimes (σ e₀) s := by
    funext e
    have key : ∀ e', faceTimes e₀ t' e' = faceTimes (σ e₀) s (σ e') := by
      rw [Fin.forall_iff_succAbove e₀]
      refine ⟨by rw [faceTimes_same, faceTimes_same], fun j => ?_⟩
      rw [faceTimes_succAbove, hτ, faceTimes_succAbove, hs]
    have h := key (σ.symm e)
    rwa [σ.apply_symm_apply] at h
  have hθ : Grassmann.θ e₀ = Grassmann.relabel (⇑σ) (Grassmann.θ (σ e₀)) := by
    rw [Grassmann.relabel_θ, σ.symm_apply_apply]
  rw [Graph.faceDensity, G.omegaD_permEdges T hG σ lam z q (faceTimes_pos e₀ ht'), htimes,
    mul_smul_comm, map_smul, hθ, ← map_mul, Grassmann.coeff_univ_relabel_perm,
    Graph.faceDensity, smul_eq_mul, pow_succ]
  ring

/-- **Statement U6 of `SPEC.md`: permutation of the edges.** For a connected graph, a
permutation `σ` of the order of the edges multiplies `∂_z^q I_Γ(λ; z)` by `sign(σ)^(H+T+1)`,
the word `q` being transported by `σ`. -/
theorem Graph.I_permEdges (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (T : ℕ)
    (σ : Equiv.Perm (Fin (m + 1))) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    (G.permEdges σ).I T lam (z ∘ σ) q
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T + 1)
        * G.I T lam z (Prod.map σ id ∘ q) := by
  have hsum := (Equiv.sum_comp σ (fun e => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T + 1)
    * ∫ t' in timeCube m, G.faceDensity T lam z (Prod.map σ id ∘ q) e t')).symm
  rw [Graph.I, Graph.I, Finset.mul_sum, hsum]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  obtain ⟨τ, hτ⟩ := exists_face_perm σ e₀
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ),
      φ = MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) τ := ⟨_, rfl⟩
  have hφapp : ∀ (t' : Fin m → ℝ) (j : Fin m), φ t' (τ j) = t' j := by
    intro t' j
    rw [hφ, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin m => ℝ) τ t' j
  have hpre : φ ⁻¹' timeCube m = timeCube m := by
    ext t'
    simp only [Set.mem_preimage, timeCube, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      have h' := h (τ j)
      rwa [hφapp] at h'
    · intro h k
      have h' := h (τ.symm k)
      rw [← hφapp t' (τ.symm k), τ.apply_symm_apply] at h'
      exact h'
  have hmp : MeasurePreserving φ volume volume := by
    rw [hφ]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) τ
  have hint := hmp.setIntegral_preimage_emb φ.measurableEmbedding
    (fun s => G.faceDensity T lam z (Prod.map σ id ∘ q) (σ e₀) s) (timeCube m)
  rw [hpre] at hint
  rw [← hint, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_timeCube fun t' ht' =>
    G.faceDensity_permEdges hG T σ lam z q e₀ τ hτ ht' (fun j => hφapp t' j)

end HTProof
