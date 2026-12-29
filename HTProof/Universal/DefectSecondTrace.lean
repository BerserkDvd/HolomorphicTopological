module

public import HTProof.Analysis.GrassmannIdentify
public import HTProof.Universal.DefectRelative
public import HTProof.Universal.DefectSecondCurrent
public import HTProof.Universal.GraphPartialJet

/-!
# The integrand of a graph with the differentials of two Schwinger times

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The differentials of the Schwinger
times of two edges are inserted into the integrand of a graph `Γ`, that of a marked edge `ω` and
that of an edge `e`. The statements are those of `DefectFacePull.lean` and `DefectMove.lean` with
the additional differential of the time of `ω`. Let `S` be a set of vertices with `τ(Γ[S]) = 0`, and
let `e` be an edge in `S`, that is, with both ends in `S`.

* `trace_partial`: the value of the integrand with a constant test form does not change if the
  differentials of the positions of vertices in `S` are identified.
* `tight_trace`: if `f` is an edge in `S` as well, `t_f` times the value for the edges `ω` and `e`
  is `t_e` times the value for `ω` and `f`.
* `field_trace`: the component of the current with two time differentials is this value for the test
  form at the given positions, times the factors of the derivatives and a power of `π`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Second
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {S : Finset (Fin n)} {e : Fin m}

variable (ω : Fin m)

/-- The value of the integrand with the differentials of the times of `ω` and `e`, as a linear
function of the constant test form: the top coefficient of the product with the restricted
propagators. -/
def traceForm (D : Finset (Fin n)) (G : Graph n m) (e : Fin m) (p : X n m h t r s) :
    Grassmann (PosDir n (h+r) (t+s)) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))) ∘ₗ
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))) ∘ₗ
    LinearMap.mulRight ℂ (product D G h t r s 0 p) ∘ₗ (pullForm D m h t r s).toLinearMap

/-- For an edge `e` in a set `S` of vertices with `τ(Γ[S]) = 0` the value `traceForm` does not
change if the differentials of the positions of vertices in `S` are identified by the map `ρ`. -/
theorem trace_partial {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (ht : tau D G S h t r s = 0) (he : e ∈ G.edgeList S)
    (ρ : Fin n → Fin n) (hρ : ∀ i, ρ i = i ∨ i ∈ S ∧ ρ i ∈ S)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    traceForm ω D G e p a = traceForm ω D G e p (partialPull ρ a) := by
  let R := fun j : PosDir n (h+r) (t+s) => toLex (ρ (ofLex j).1,(ofLex j).2)
  change _ = traceForm ω D G e p (identify R a)
  refine apply_identify R _ (fun x j => ?_) a
  rcases hρ (ofLex j).1 with hh|⟨hj,hr⟩
  · have hz : R j = j := by simp [R,hh]
    rw [hz]
  have hz := relative_pos hp ht he 0 hj hr (ofLex j).2
  let T := ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))
  let P := product D G h t r s 0 p
  let A := pullForm D m h t r s
  have swap (i : PosDir n (h+r) (t+s)) :
      T * (A (x * θ i) * P) = involute (A x) * (-(A (θ i) * (T * P))) := by
    have hn : involute (A (θ i)) = - A (θ i) := by
      simp only [A,pullForm,AlgHom.comp_apply,posEmbed_θ]
      rw [θ,ExteriorAlgebra.map_apply_ι]
      exact CliffordAlgebra.involute_ι _
    rw [map_mul,mul_assoc,← mul_assoc,show T * A x = _ from ι_mul _ _,mul_assoc,
      ← mul_assoc T,show T * A (θ i) = _ from ι_mul _ _,hn,neg_mul,neg_mul,mul_assoc]
  let U := ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))
  change coeff Finset.univ (U * (T * (A (x * θ j) * P))) =
    coeff Finset.univ (U * (T * (A (x * θ (R j)) * P)))
  rw [swap,swap]
  change A (θ j) * (T * P) = A (θ (R j)) * (T * P) at hz
  rw [hz]

/-- The component `Second.field` of the current with the differentials of the times of `ω` and `e`
is the value `traceForm` for the test form at the positions `z`, times the factors of the
derivatives and the power of `π` in the volume of the positions. -/
theorem field_trace (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (z : Points D h t r s m) (hp : ∀ i, 0 < z.2 i) :
    field ω D G u a (time e) z =
      normalization D h r * (G.lift.zFactor u (ambient D z) *
        traceForm ω D G e (ambient D z) (a (ambient D z).1)) := by
  have he : ∀ i, 0 < (ambient D z).2 i := hp
  simp only [field,current,Graph.Defect.current,top,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.smul_apply,
    AlgHom.toLinearMap_apply,map_mul,projected _ _ _ _ _ he,mul_smul_comm,map_smul,smul_eq_mul,
    traceForm,LinearMap.mulRight_apply,θ,ExteriorAlgebra.map_apply_ι,timeVec]

/-- For two edges `e` and `f` in a set `S` of vertices with `τ(Γ[S]) = 0`, `t_f` times the value for
`ω` and `e` is `t_e` times the value for `ω` and `f`. This holds at positive times and all positions
with the vertices in `D` on the defect. -/
theorem tight_trace {f : Fin m} {q : X n m h t r s} (hq : On D q) (hp : ∀ i, 0 < q.2 i)
    (ht : tau D G S h t r s = 0) (he : e ∈ G.edgeList S) (hf : f ∈ G.edgeList S)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    (q.2 f : ℂ) * traceForm ω D G e q a = (q.2 e : ℂ) * traceForm ω D G f q a := by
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
  have h := congrArg (fun x => coeff Finset.univ
    (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω)) * x)) hz'
  simp only [b,u,map_sub,map_smul,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_eq_mul,mul_zero,map_zero,sub_eq_zero] at h
  exact h


end HTProof.Graph.Defect.Second
end
