module

public import HTProof.Analysis.TopWedge
public import HTProof.Universal.IntrinsicSeparate
public import HTProof.Universal.DefectLine

/-!
# The form of a graph with `τ(Γ) = 0` on the faces is unique up to a factor

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

On the face of the edge `e` the integrand is given by the form `pulse`: `dt_e` times the product of
the propagators and of the factors of the derivatives in the shifts. It is a product of one-forms in
the space spanned by the differentials of the relative positions and of the Schwinger times. For
`τ(Γ) = 0` their number is at least the dimension of this space. So up to a factor the form does not
depend on the edge, the positions, the times and the derivatives (`pulse_line`).

`Normalized D G E b y` says that the form is `y` times a factor, and that the factor is its value on
the constant test form `b`. This value is the coefficient of all differentials in `dt_e` times `b`
times the propagators (`traceForm`), with the factors of the derivatives in the shifts. For
`τ(Γ) = 0` such `b` and `y` exist (`normalize_pulse`). With them the integral over the positions of
the vertices of a subgraph can be separated from the other positions, in `IntrinsicSmear.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

/-- **The form on the faces is unique up to a factor, if `τ(Γ) = 0`.** There is an element `y` of
the exterior algebra such that `dt_e` times the product of the propagators is a multiple of `y`, for
every edge `e`, all positions, all positive times and all derivatives in the shifts. -/
theorem pulse_line (ht : tau D G E Finset.univ h t r s = 0) :
    ∃ y : Grassmann (Dir D m h t r s), ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
      (e : Fin m) (q : X n m h t r s), (∀ j, 0 < q.2 j) → ∃ c : ℂ, pulse D G E u e q = c • y := by
  rcases isEmpty_or_nonempty (Fin m) with h₀|h₀
  · exact ⟨0,fun _ e => (h₀.false e).elim⟩
  obtain ⟨j⟩ := h₀
  let S := (Finset.univ : Finset (Fin n))
  have hs : G.edgeList S = List.finRange m := by simp [S,edgeList]
  obtain ⟨v,hv,hd⟩ : ∃ v ∈ S, (S ∩ D).Nonempty → v ∈ S ∩ D := by
    by_cases hx : (S ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := hx
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => hv⟩
    · exact ⟨G.src j,Finset.mem_univ _,fun h => (hx h).elim⟩
  let W := LinearMap.range ((proj D m h t r s).comp (G.subspace S v).subtype)
  have hr := projected_rank (h := h) (t := t) (r := r) (s := s) D G S hv hd
  have hn : 1 ≤ S.card := Finset.card_pos.mpr ⟨v,hv⟩
  have hdim : Module.finrank ℂ W ≤ (h+t)*(G.edgeList S).length +
      (r+s)*((G.edgeList S).filter fun i => i ∉ E).length + 1 := by
    unfold W
    have hb := bulk_count E (G.edgeList S) ((List.nodup_finRange m).filter _)
    change tau D G E S h t r s = 0 at ht
    rw [tau,Defect.tau,Graph.tau,Graph.edgeSet] at ht
    zify [hn] at hr hb ⊢
    push_cast at ht
    nlinarith
  obtain ⟨y,hy⟩ := wedge_line W hdim
  refine ⟨y,?_⟩
  intro k u e q hp
  have he : e ∈ G.edgeList S := (G.mem_edgeList _ e).mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  let V := vectors D G E q
  have hw := (G.euler_subspace_at S hv (List.length_pos_of_mem he) q (fun i _ => hp i)).1
  obtain ⟨c,hc⟩ := hy (proj D m h t r s (timeVec e) :: (G.edgeList S).flatMap V)
    (by simp only [V,List.length_cons,length]) (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨⟨_,G.timeVec_mem S v he⟩,rfl⟩
      obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
      have hb := vectors_sub D G E q i hb
      rw [vecs] at hb
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hb
      exact ⟨⟨w,(hw i hi w hw').1⟩,rfl⟩)
  rw [hs,List.map_cons,List.prod_cons] at hc
  unfold V at hc
  obtain ⟨d,hd⟩ := scalar_multiple D G E hp 0 (List.finRange m)
  rw [pulse,product,List.ofFn_eq_map,hd,mul_smul_comm,hc,smul_smul,smul_smul]
  exact ⟨_,rfl⟩

/-- The value of the form `pulse` on the test form `a` is the product of the factors of the
derivatives times `traceForm`, the coefficient of all differentials in `dt_e` times `a` times the
product of the propagators. -/
theorem pairing_pulse (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    pairing (h := h) (t := t) (r := r) (s := s) D m a (pulse D G E u e q) =
      G.lift.zFactor u q * traceForm D G E e q a := by
  simp only [pulse,map_smul,smul_eq_mul,pairing,traceForm,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]
  rw [← mul_assoc (ExteriorAlgebra.ι ℂ _),ι_mul _ (pullForm D m h t r s a),mul_assoc]

/-- For every word `u` of derivatives, every edge `e`, all positions and all positive times the form
`pulse` is `y` times its value on the constant test form `b`. By `pairing_pulse` this value is the
product of the factors of the derivatives and of `traceForm`. -/
def Normalized (b : Grassmann (PosDir n (h+r) (t+s))) (y : Grassmann (Dir D m h t r s)) :=
  ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
    (∀ j, 0 < q.2 j) → pulse D G E u e q = (G.lift.zFactor u q * traceForm D G E e q b) • y

/-- **The factor as the value on a test form.** For `τ(Γ) = 0` there are a constant test form `a`
and a form `y` such that `pulse` is `y` times its value on `a`, for all edges and all words of
derivatives. This includes the case in which the product of the propagators is identically zero. -/
theorem normalize_pulse (ht : tau D G E Finset.univ h t r s = 0) :
    ∃ (a : Grassmann (PosDir n (h+r) (t+s))) (y : Grassmann (Dir D m h t r s)),
      Normalized D G E a y := by
  obtain ⟨y,hy⟩ := pulse_line D G E ht
  by_cases h₀ : ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
      (∀ j, 0 < q.2 j) → pulse D G E u e q = 0
  · exact ⟨0,0,fun {_} u e q hp => (h₀ u e q hp).trans (smul_zero _).symm⟩
  push Not at h₀
  obtain ⟨k₀,u₀,e₀,q₀,hp₀,hn⟩ := h₀
  have hm (i : Fin m) : i ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  have ht₀ (i : Fin m) :
      ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec i)) * pulse D G E u₀ e₀ q₀ = 0 := by
    rw [pulse,mul_smul_comm,internal_time hp₀ ht (hm e₀) 0 (hm i),smul_zero]
  obtain ⟨a,ha⟩ := pos_detect D hn ht₀
  let f : Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ := pairing D m a
  have hf : f y ≠ 0 := by
    intro hz
    apply ha
    change f (pulse D G E u₀ e₀ q₀) = 0
    obtain ⟨c,hc⟩ := hy u₀ e₀ q₀ hp₀
    rw [hc,map_smul,hz,smul_zero]
  refine ⟨a,(f y)⁻¹ • y,?_⟩
  intro k u e q hp
  obtain ⟨c,hc⟩ := hy u e q hp
  rw [← pairing_pulse D G E u e q a,hc,map_smul,smul_eq_mul,smul_smul]
  change c • y = (c * f y * (f y)⁻¹) • y
  rw [mul_assoc,mul_inv_cancel₀ hf,mul_one]

end HTProof.Graph.Defect.Intrinsic
end
