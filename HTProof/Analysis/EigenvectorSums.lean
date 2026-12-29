module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Sums of eigenvectors

Layer A, for statement D21 of `SPEC.md`. If a sum of eigenvectors of a linear map with different
eigenvalues is an eigenvector, it is the summand with its eigenvalue. The theorem
`mem_of_mem_iSup_eigenspace` is this statement for sums of submodules of the eigenspaces.
-/

@[expose] public section

namespace HTProof

/-- **Components of an eigenvector.** Let the submodules `W μ` consist of eigenvectors of `f` with
the eigenvalues `μ`. If a sum of elements of these submodules is an eigenvector with the eigenvalue
`μ`, it is an element of `W μ`. -/
theorem mem_of_mem_iSup_eigenspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {W : K → Submodule K V} (hW : ∀ μ, W μ ≤ f.eigenspace μ) {x : V}
    (hx : x ∈ ⨆ μ, W μ) {μ : K} (hμ : f x = μ • x) : x ∈ W μ := by
  rw [iSup_split_single _ μ] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : z ∈ f.eigenspace μ := by
    have h := Submodule.sub_mem _ (Module.End.mem_eigenspace_iff.mpr hμ) (hW μ hy)
    rwa [add_sub_cancel_left] at h
  have h2 : z ∈ ⨆ (ν) (_ : ν ≠ μ), f.eigenspace ν :=
    iSup₂_mono (fun ν _ => hW ν) hz
  rw [Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep μ) z h1 h2, add_zero]
  exact hy

end HTProof
end
