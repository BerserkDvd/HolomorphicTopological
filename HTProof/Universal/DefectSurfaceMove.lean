module

public import HTProof.Universal.DefectSurfaceShift
public import HTProof.Universal.DefectVertexMove

/-!
# The integral over the upper faces after a permutation of the vertices

Layer U, for statements U4(a) and U8(d) of `SPEC.md` with a defect (section 7). Let `surface` be the
integral of a graph with vertices on a defect over the upper faces of the cube of its times.

* `rim_perm`: the integral of a vector field over the upper faces of a cube does not change if the
  coordinates and the components are permuted together.
* `theta_vertices`, `theta_edges`: the differentials `dt_e` under permutations of the vertices and
  of the edges.
* `surface_vertices`: let `π` be a permutation of the vertices which maps the set `D` of the
  vertices on the defect to `E`. If the vertices of the graph and those of the test form are
  permuted by `π`, `surface` is multiplied by `(-1)^N`. Here `N` is `vertexInv D π`, the sum of the
  products of the numbers of directions of two vertices over the pairs whose order is reversed by
  `π`.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

/-- The integral over the upper faces of a cube does not change if the coordinates and the
components of the vector field are permuted by `σ`. -/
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

/-- A permutation of the vertices does not change the differentials of the times. -/
theorem theta_vertices (π : Equiv.Perm (Fin n)) (e : Fin m) :
    relabel (permDirV π) (θ (time e) : Grassmann (J n m h t r s)) = θ (time e) := by
  rw [θ,relabel_ι]
  congr 1
  funext i
  rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨f,rfl⟩ <;> simp [Pi.single_apply,permDirV,pos,time]

/-- A permutation `σ` of the edges maps `dt_{σ e}` to `dt_e`. -/
theorem theta_edges (σ : Equiv.Perm (Fin m)) (e : Fin m) :
    relabel (permDir σ) (θ (time (σ e)) : Grassmann (J n m h t r s)) = θ (time e) := by
  rw [θ,relabel_ι,θ]
  congr 1
  funext i
  rcases GraphDir.cases i with ⟨v,a,rfl⟩|⟨f,rfl⟩ <;> simp [Pi.single_apply,permDir,pos,time]

variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (A : Graph n m) (a : TestForm n (h+r) (t+s)) (q : Fin k → Fin m × Fin (h+r))

include he in
/-- **A permutation `π` of the vertices** of the graph and of the test form, which maps the vertices
`D` on the defect to `E`, multiplies the integral over the upper faces by `(-1)^N`, with
`N = vertexInv D π`. -/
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
