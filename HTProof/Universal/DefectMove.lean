module

public import HTProof.Universal.DefectFacePull
public import HTProof.Universal.DefectRay

/-!
# The flux for the edges in a set of vertices with `τ = 0`

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a set of vertices of
a graph `Γ` with `τ(Γ[S]) = 0`, and let `e` and `f` be edges in `S`, that is, with both ends in `S`.
The integrand with the differential `dt_e` inserted, divided by the Schwinger time `t_e`, is the
same as that with `dt_f`, divided by `t_f`:

* `tight_trace`: this holds at every configuration with the vertices in `D` on the defect and every
  constant test form;
* `Diagram.tight_vector`: it holds for the flux, that is, for the integral over the positions;
* `Diagram.tight_norm`: so the absolute value of the flux in the direction of the time of `e`, times
  the product of the times of the other edges, does not depend on the choice of `e` in `S`.

For the proof, the one-form `t_f dt_e - t_e dt_f` and the one-forms in the propagators of the edges
in `S` are annihilated by the Euler vector field. Since `τ(Γ[S]) = 0`, their number is greater than
the dimension of the space in which they lie, so their product is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {S : Finset (Fin n)} {e f : Fin m}

/-- For two edges `e` and `f` in a set `S` of vertices with `τ(Γ[S]) = 0`, `t_f` times the value of
the integrand with `dt_e` is `t_e` times that with `dt_f`. This holds at positive times and all
positions with the vertices in `D` on the defect. -/
theorem tight_trace {q : X n m h t r s} (hq : On D q) (hp : ∀ i, 0 < q.2 i)
    (ht : tau D G S h t r s = 0) (he : e ∈ G.edgeList S) (hf : f ∈ G.edgeList S)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    (q.2 f : ℂ) * traceForm D G e q a = (q.2 e : ℂ) * traceForm D G f q a := by
  obtain ⟨v,hv,hd⟩ : ∃ v ∈ S, (S ∩ D).Nonempty → v ∈ S ∩ D := by
    by_cases hx : (S ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := hx
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => hv⟩
    · exact ⟨G.src e,((G.mem_edgeList S e).mp he).1,fun h => (hx h).elim⟩
  let P := (proj D m h t r s).comp (relative G S v q).subtype
  let W := LinearMap.range P
  obtain ⟨hw,hr,hrk⟩ := G.euler_subspace_at S hv (List.length_pos_of_mem he) q (fun i _ => hp i)
  have hb : loss D S r s ≤ Module.finrank ℂ (LinearMap.ker P) := by
    by_cases hx : (S ∩ D).Nonempty
    · exact kernel_bound D G S (hd hx) hq
    · simp [loss,Finset.not_nonempty_iff_eq_empty.mp hx]
  have hr' := lt_of_le_of_lt (Nat.add_le_add_left hb _)
    ((P.finrank_range_add_finrank_ker).trans_lt hrk)
  have hs : 1 ≤ S.card := Finset.card_pos.mpr ⟨v,hv⟩
  have hdim : Module.finrank ℂ W < ((h+r)+(t+s))*(G.edgeList S).length + 1 := by
    unfold W
    rw [tau,Graph.tau] at ht
    zify [hs] at hr' ⊢
    push_cast at ht
    nlinarith
  let u : J n m h t r s → ℂ := (q.2 f : ℂ) • timeVec e - (q.2 e : ℂ) • timeVec f
  let b := proj D m h t r s u
  have hu : b ∈ W := ⟨⟨u,hr e he f hf⟩,rfl⟩
  let V := fun i => vecsAlong (frame D m h t r s) (G.edgeMap i) q
  have hsub : ((G.edgeList S).flatMap V).Sublist ((List.finRange m).flatMap V) := by
    rw [List.flatMap_def,List.flatMap_def]
    exact (List.Sublist.map V (show (G.edgeList S).Sublist _ from List.filter_sublist)).flatten
  have hz := prod_map_ι_eq_zero_of_sublist (List.Sublist.cons_cons b hsub) W
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hu
      obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
      unfold V at hc
      rw [vecs] at hc
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hc
      exact ⟨⟨w,hw i hi w hw'⟩,rfl⟩)
    (by simp [V,List.length_flatMap,vecsAlong_length,mul_comm]; omega)
  have hz' : ExteriorAlgebra.ι ℂ b * (pullForm D m h t r s a * product D G h t r s 0 q) = 0 := by
    rw [← mul_assoc,ι_mul,mul_assoc,product,List.ofFn_eq_map,
      prod_propagatorAlong_apply _ (fun i => G.edgeMap i) (0 : Fin m → Fin (h+r) → ℂ) _ (fun i _ => hp i),mul_smul_comm]
    rw [List.map_cons,List.prod_cons] at hz
    rw [hz,smul_zero,mul_zero]
  have h := congrArg (coeff Finset.univ) hz'
  simp only [b,u,map_sub,map_smul,sub_mul,smul_mul_assoc,smul_eq_mul,map_zero,sub_eq_zero] at h
  exact h

namespace Diagram
variable (d : Diagram h t r s) {C : Finset (Fin d.n)} {i j : Fin (d.m+1)}
  (ht : tau d.D d.G C h t r s = 0) (hi : i ∈ d.G.edgeList C) (hj : j ∈ d.G.edgeList C)
  {u : Times (d.m+1)} (hu : ∀ l, 0 < u l)
include ht hi hj hu

/-- For two edges `i` and `j` in a set `C` of vertices with `τ(Γ[C]) = 0`, the flux in the direction
of the time of `i`, multiplied by the time of `j`, is the flux in the direction of the time of `j`,
multiplied by the time of `i`. -/
theorem tight_vector :
    (u j : ℂ) * d.vector i u = (u i : ℂ) * d.vector j u := by
  unfold vector flow
  rw [mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ),← integral_const_mul (u j : ℂ),← integral_const_mul (u i : ℂ)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace _ _ _ hu,field_trace _ _ _ hu,
    mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ),
    mul_left_comm (u j : ℂ),mul_left_comm (u i : ℂ)]
  exact congrArg (fun x => normalization d.D h r * (d.G.lift.zFactor d.q
    (ambient d.D (z,u)) * x)) (tight_trace (on_ambient d.D (z,u)) hu ht hi hj _)

/-- The absolute value of the flux in the direction of the time of an edge, times the product of the
other times, is the same for all edges in a set `C` of vertices with `τ(Γ[C]) = 0`. -/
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

end Diagram
end HTProof.Graph.Defect
end
