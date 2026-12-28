module

public import HTProof.Universal.DefectSurfaceShift

/-!
# Changing variables in the radial integral

Section 7, U8(d). An edge permutation also moves the index
of the outward normal. A vertex permutation preserves this index.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

theorem rim_perm (σ : Equiv.Perm (Fin m)) (F : Fin m → Times m → ℂ) (L : ℝ) :
    rimFlux (fun e τ => F (σ e) (τ ∘ σ.symm)) L = rimFlux F L := by
  cases m with
  | zero => rfl
  | succ m =>
    let S := (Finset.univ : Finset (Fin (m+1)))
    let p : Fin (m+1) ≃ ↥S := ⟨fun i => ⟨i,Finset.mem_univ i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [← radial_rename (σ.trans p) _ 0,← radial_rename p _ 0]
    simp only [Equiv.symm_trans_apply,Equiv.apply_symm_apply,Function.comp_def,
      Equiv.trans_apply]

theorem theta_vertices (π : Equiv.Perm (Fin n)) (e : Fin m) :
    relabel (permDirV π) (θ (time e) : Grassmann (J n m h t r s)) = θ (time e) := by
  rw [θ,relabel_ι]
  congr 1
  funext i
  rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨f,rfl⟩ <;> simp [Pi.single_apply,permDirV,pos,time]

theorem theta_edges (σ : Equiv.Perm (Fin m)) (e : Fin m) :
    relabel (permDir σ) (θ (time (σ e)) : Grassmann (J n m h t r s)) = θ (time e) := by
  rw [θ,relabel_ι,θ]
  congr 1
  funext i
  rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨f,rfl⟩ <;> simp [Pi.single_apply,permDir,pos,time]

variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (A : Graph n m) (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))

include he in
theorem surface_vertices (L : ℝ) :
    surface E (A.permVertices π) q (permForm π a) L =
      (-1 : ℂ)^vertexInv D π h t r s * surface D A q a L := by
  unfold surface
  split
  · rename_i hL
    rw [← rimFlux_mul,show Eᶜ.card = Dᶜ.card from (Fin.equiv_iff_eq.mp
      ⟨(changeFree D E π he).symm⟩)]
    refine rim_congr hL fun e τ ht => ?_
    rw [mul_left_comm ((-1 : ℂ)^vertexInv D π h t r s)]
    refine congrArg (_ * ·) ?_
    rw [flow,flow,← integral_const_mul,← (config_volume D E π he).integral_comp']
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [field,ambient,current,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [source_vertices π _ _ _ ht,
      show merge E h t r s (changeConfig D E π h t r s he x) ∘ π =
        merge D h t r s x from funext (config_merge D E π he x),
      ← top_vertices D E π he,map_mul (relabel (permDirV π)),theta_vertices]
  · rw [mul_zero]

end HTProof.Graph.Defect
end
