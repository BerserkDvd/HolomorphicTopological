module

public import HTProof.Universal.DefectCornerVector
public import HTProof.Universal.DefectEliminate
public import HTProof.Universal.DefectSecondTrace

/-!
# The flux on an upper face in a subgraph with `τ = 0`

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices with
`τ(Γ[C]) = 0`. The fluxes of a `Corner` in the directions of two edges `i`, `j` of `Γ[C]` are
proportional: `t_j` times the first is `t_i` times the second (`tight_vector`). This is also true if
`ω` is an edge of `Γ[C]`. It is the statement of `DefectMove.lean` with the additional differential
`dt_ω`.

Therefore, if a nonempty set `S` of edges is not a maximal tight set (`Diagram.Maximal`), an edge in
`S` can be replaced by an edge for which the bound on the flux is better (`choose_mark`). The bounds
for times in a fixed order are `sector_bound` and `interior_bound`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Corner h t r s) {C : Finset (Fin d.n)} {i j : Fin (d.m+1)}
  (ht : tau d.D d.G C h t r s = 0) (hi : i ∈ d.G.edgeList C) (hj : j ∈ d.G.edgeList C)
  {u : Times (d.m+1)} (hu : ∀ l, 0 < u l)
include ht hi hj hu

/-- **The fluxes in the directions of two edges `i`, `j`** of a subgraph with `τ = 0` are
proportional: `t_j` times the first is `t_i` times the second. -/
theorem tight_vector :
    (u j : ℂ) * d.vector i u = (u i : ℂ) * d.vector j u := by
  unfold vector Second.flow
  rw [mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ),← integral_const_mul (u j : ℂ),← integral_const_mul (u i : ℂ)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [Second.field_trace d.ω _ _ _ hu,Second.field_trace d.ω _ _ _ hu,
    mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ),
    mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ)]
  exact congrArg (fun x => normalization d.D h r * (d.G.lift.zFactor d.q
    (ambient d.D (z,u)) * x)) (Second.tight_trace d.ω (on_ambient d.D (z,u)) hu ht hi hj _)

/-- The absolute value of the flux in the direction of `t_i`, times the product of the other times,
is the same for all edges `i` of a subgraph with `τ = 0`. -/
theorem tight_norm :
    ‖d.vector i u‖ * (∏ l ∈ Finset.univ.erase i, u l) =
      ‖d.vector j u‖ * (∏ l ∈ Finset.univ.erase j, u l) := by
  have hh := congrArg norm (d.tight_vector ht hi hj hu)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hu i).le,
    Real.norm_of_nonneg (hu j).le] at hh
  apply mul_left_cancel₀ (mul_pos (hu i) (hu j)).ne'
  rw [show ∀ (A B : ℝ), u i * u j * (A * B) = (u j * A) * (u i * B) by intros; ring,
    Finset.mul_prod_erase _ u (Finset.mem_univ i),hh,
    show ∀ (A B : ℝ), u i * u j * (A * B) = (u i * A) * (u j * B) by intros; ring,
    Finset.mul_prod_erase _ u (Finset.mem_univ j)]

omit ht hi hj hu

variable {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

/-- Let `S` be a set of edges which is not maximal, and `e` an edge in `S`. Let the restricted
product of the propagators not vanish identically. Then there is an edge `f` with the same absolute
value of the flux times the product of the other times, such that `f` is not in `S`, or `f = e` and
the edges in `S` do not all belong to one `Γ[C]` with `τ(Γ[C]) = 0`. -/
theorem choose_mark (hv : Survives d.D d.G h t r s)
    (he : e ∈ S) (hx : ¬d.Maximal S) :
    ∃ f, ((f = e ∧ ¬Covered d.D d.G h t r s S) ∨ f ∉ S) ∧
      ∀ u : Times (d.m+1), (∀ i, 0 < u i) →
        ‖d.vector f u‖ * (∏ i ∈ Finset.univ.erase f, u i) =
          ‖d.vector e u‖ * (∏ i ∈ Finset.univ.erase e, u i) := by
  by_cases hcov : Covered d.D d.G h t r s S
  · have hbad : ¬∀ C, tau d.D d.G C h t r s = 0 → S ⊆ (d.G.edgeList C).toFinset →
        (d.G.edgeList C).toFinset ⊆ S := fun hm => hx ⟨hv,⟨e,he⟩,hcov,hm⟩
    push Not at hbad
    obtain ⟨C,ht,hs,hf⟩ := hbad
    obtain ⟨f,hf,hout⟩ := Finset.not_subset.mp hf
    exact ⟨f,.inr hout,fun _ hp => d.tight_norm ht (List.mem_toFinset.mp hf)
      (List.mem_toFinset.mp (hs he)) hp⟩
  · exact ⟨e,.inl ⟨rfl,hcov⟩,fun _ _ => rfl⟩

/-- The fluxes are zero if the restricted product of the propagators is identically zero. -/
theorem vector_zero (hv : ¬Survives d.D d.G h t r s) (e : Fin (d.m+1))
    {u : Times (d.m+1)} (hu : ∀ i, 0 < u i) : d.vector e u = 0 := by
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G h t r s 0 (ambient d.D (z,u)) = 0 :=
    by_contra fun hn => hv ⟨_,on_ambient d.D (z,u),hu,0,hn⟩
  by_cases he : e = d.ω
  · exact he ▸ d.vector_self _
  rw [d.vector_eq e he hu]
  simp only [integratePos,componentDensity,hz,mul_zero,map_zero,integral_zero]

variable (hc : 0 < r+s) {L : ℝ}
include hc

/-- The bound for the flux where the times are in the order `σ`, if the inequality for the ranks of
the edges is strict as in `FaceGap`. The constant is the same for all orders. -/
theorem sector_bound (tail : Bool) (hL : 0 < L) (e : Fin (d.m+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (d.m+1), (∀ i, 0 < u i) → (∀ i, u i ≤ L) →
      ∀ σ : Equiv.Perm (Fin (d.m+1)), Monotone (u ∘ σ) → ∀ j,
      FaceGap tail d.D d.G h t r s e σ j → ∀ i,
        ‖d.vector e u‖ * (∏ l ∈ Finset.univ.erase e, u l) * weightFactor tail (u (σ j)) ≤
          C * Real.sqrt (u (if tail then σ j else i)) := by
  by_cases he : e = d.ω
  · subst e
    exact ⟨0,le_rfl,by simp [d.vector_self]⟩
  let A := {p : Equiv.Perm (Fin (d.m+1)) × Fin (d.m+1) //
    FaceGap tail d.D d.G h t r s e p.1 p.2}
  choose C h0 hb using fun p : A =>
    (component_weighted d.q d.connected d.marked hc (Finset.notMem_erase e (Finset.univ.erase d.ω))
      p.prop d.test).weight hL
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun p _ => h0 p)
  refine ⟨‖d.sign e‖ * ∑ p, C p, mul_nonneg (norm_nonneg _) hn, fun u hu ht σ hm j hj i => ?_⟩
  let p : A := ⟨(σ,j),hj⟩
  have hsum := Finset.single_le_sum (f := C) (fun p _ => h0 p) (Finset.mem_univ p)
  rw [d.vector_eq e he hu,norm_mul,mul_assoc ‖d.sign e‖,mul_assoc ‖d.sign e‖,
    mul_assoc ‖d.sign e‖]
  exact mul_le_mul_of_nonneg_left ((hb p u hu ht hm i).trans
    (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- The bound of `sector_bound` for `tail = false`. The flux times the product of the other times is
small if the time of an edge `i` is small compared with that of the edge at the place `j`. -/
theorem interior_bound (hL : 0 < L) (e : Fin (d.m+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (d.m+1), (∀ i, 0 < u i) → (∀ i, u i ≤ L) →
      ∀ σ : Equiv.Perm (Fin (d.m+1)), Monotone (u ∘ σ) → ∀ j,
      FaceGap false d.D d.G h t r s e σ j → ∀ i,
        ‖d.vector e u‖ * (∏ l ∈ Finset.univ.erase e, u l) * Real.sqrt (u (σ j)) ≤
          C * Real.sqrt (u i) :=
  d.sector_bound hc false hL e


end HTProof.Graph.Defect.Corner
end
