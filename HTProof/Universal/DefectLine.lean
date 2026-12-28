module

public import HTProof.Analysis.TopWedge
public import HTProof.Universal.DefectSeparate

/-!
# One line for the marked currents of a tight graph

Section 7, U8(d). After adjoining the marked time the form fills the
projected relative subspace. Its line is independent of the point,
the clocks, the mark, and the derivative word. On this line a single
test in position differentials detects the current.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)

theorem pulse_line (ht : tau D G Finset.univ h t r s = 0) :
    ∃ y : Grassmann (Dir D m h t r s), ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
      (e : Fin m) (q : X n m h t r s), (∀ j, 0 < q.2 j) → ∃ c : ℂ, pulse D G u e q = c • y := by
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
  have hdim : Module.finrank ℂ W ≤ ((h+r)+(t+s))*(G.edgeList S).length + 1 := by
    unfold W
    change tau D G S h t r s = 0 at ht
    rw [tau,Graph.tau] at ht
    zify [hn] at hr ⊢
    push_cast at ht
    nlinarith
  obtain ⟨y,hy⟩ := wedge_line W hdim
  refine ⟨y,?_⟩
  intro k u e q hp
  have he : e ∈ G.edgeList S := (G.mem_edgeList _ e).mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  let V := fun i => vecsAlong (frame D m h t r s) (G.edgeMap i) q
  have hw := (G.euler_subspace_at S hv (List.length_pos_of_mem he) q (fun i _ => hp i)).1
  obtain ⟨c,hc⟩ := hy (proj D m h t r s (timeVec e) :: (G.edgeList S).flatMap V)
    (by simp [V,List.length_flatMap,vecsAlong_length,mul_comm]) (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨⟨_,G.timeVec_mem S v he⟩,rfl⟩
      obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
      unfold V at hb
      rw [vecs] at hb
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hb
      exact ⟨⟨w,(hw i hi w hw').1⟩,rfl⟩)
  rw [hs,List.map_cons,List.prod_cons] at hc
  unfold V at hc
  rw [pulse,product,List.ofFn_eq_map,prod_propagatorAlong_apply _ (fun i => G.edgeMap i)
    (0 : Fin m → Fin (h+r) → ℂ) _ (fun i _ => hp i),mul_smul_comm,hc,smul_smul,smul_smul]
  exact ⟨_,rfl⟩

theorem pos_detect {y : Grassmann (Dir D m h t r s)} (hy : y ≠ 0)
    (ht : ∀ e, ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * y = 0) :
    ∃ a, coeff Finset.univ (involute (pullForm D m h t r s a) * y) ≠ 0 := by
  have h (l : List (Dir D m h t r s)) :
      ∃ a, (l.map θ).prod * y = involute (pullForm D m h t r s a) * y := by
    induction l with
    | nil => exact ⟨1,by simp⟩
    | cons j l ih =>
      obtain ⟨a,ha⟩ := ih
      rw [List.map_cons,List.prod_cons,mul_assoc,ha]
      have hj : θ j = ExteriorAlgebra.ι ℂ (proj D m h t r s (Pi.single j.val 1)) := by
        rw [θ]
        congr 1
        funext i
        change _ = (Pi.single j.val 1 : J n m h t r s → ℂ) i.val
        by_cases h : i = j
        · simp [h]
        · have hn : i.val ≠ j.val := mt Subtype.ext h
          simp only [@Pi.single_apply,ite_eq_right h,ite_eq_right hn]
      rcases GraphDir.cases j.val with ⟨v,i,he⟩|⟨e,he⟩
      · refine ⟨-θ (toLex (v,i)) * a,?_⟩
        rw [hj,he,map_mul,map_neg,map_mul,map_neg,← mul_assoc]
        have H : involute (pullForm D m h t r s (θ (toLex (v,i)))) =
            -ExteriorAlgebra.ι ℂ (proj D m h t r s (posVec v i)) := by
          simp only [pullForm,AlgHom.comp_apply,posEmbed_θ]
          rw [θ,ExteriorAlgebra.map_apply_ι]
          exact CliffordAlgebra.involute_ι _
        rw [H,neg_neg]
        rfl
      · refine ⟨0,?_⟩
        rw [hj,he,← mul_assoc,ι_mul,mul_assoc,map_zero,map_zero,zero_mul]
        change _ * (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) * y) = 0
        rw [ht,mul_zero]
  obtain ⟨I,hi⟩ := detects y hy
  obtain ⟨a,ha⟩ := h I.sort
  rw [monomial_sorted,ha] at hi
  exact ⟨a,hi⟩

def pairing (m : ℕ) (a : Grassmann (PosDir n (h+r) (t+s))) :
    Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a))

theorem pairing_pulse (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    pairing (h := h) (t := t) (r := r) (s := s) D m a (pulse D G u e q) =
      G.lift.zFactor u q * traceForm D G e q a := by
  simp only [pulse,map_smul,smul_eq_mul,pairing,traceForm,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]
  rw [← mul_assoc (ExteriorAlgebra.ι ℂ _),ι_mul _ (pullForm D m h t r s a),mul_assoc]

/-- One test and one form work simultaneously for every derivative word.
No nonvanishing assumption on the graph or its numerical weight is needed. -/
theorem normalize_pulse (ht : tau D G Finset.univ h t r s = 0) :
    ∃ (a : Grassmann (PosDir n (h+r) (t+s))) (y : Grassmann (Dir D m h t r s)),
      ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
        (∀ j, 0 < q.2 j) → pulse D G u e q = (G.lift.zFactor u q * traceForm D G e q a) • y := by
  obtain ⟨y,hy⟩ := pulse_line D G ht
  by_cases h₀ : ∀ {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (e : Fin m) (q : X n m h t r s),
      (∀ j, 0 < q.2 j) → pulse D G u e q = 0
  · exact ⟨0,0,fun u e q hp => (h₀ u e q hp).trans (smul_zero _).symm⟩
  push Not at h₀
  obtain ⟨k₀,u₀,e₀,q₀,hp₀,hn⟩ := h₀
  have hm (i : Fin m) : i ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  have ht₀ (i : Fin m) :
      ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec i)) * pulse D G u₀ e₀ q₀ = 0 := by
    rw [pulse,mul_smul_comm,internal_time hp₀ ht (hm e₀) 0 (hm i),smul_zero]
  obtain ⟨a,ha⟩ := pos_detect D hn ht₀
  let f : Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ := pairing D m a
  have hf : f y ≠ 0 := by
    intro hz
    apply ha
    change f (pulse D G u₀ e₀ q₀) = 0
    obtain ⟨c,hc⟩ := hy u₀ e₀ q₀ hp₀
    rw [hc,map_smul,hz,smul_zero]
  refine ⟨a,(f y)⁻¹ • y,?_⟩
  intro k u e q hp
  obtain ⟨c,hc⟩ := hy u e q hp
  rw [← pairing_pulse D G u e q a,hc,map_smul,smul_eq_mul,smul_smul]
  change c • y = (c * f y * (f y)⁻¹) • y
  rw [mul_assoc,mul_inv_cancel₀ hf,mul_one]

end HTProof.Graph.Defect
end
