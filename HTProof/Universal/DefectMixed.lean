module

public import HTProof.Universal.DefectCoordinates

/-!
# The restricted graph integral

Section 7, U8(a,b). The test goes on the left of the original ordered
bulk propagators restricted to the defect. Extract the coefficient of
all surviving generators in the induced order, with the position
normalization for the free complex coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)

def leftTest (m r s : ℕ) (I : Finset (PosDir n h t)) :=
  Grassmann.ext (leftDir D m h t r s) (posEmbed (monomial I))

def rightTest (m h t : ℕ) (J : Finset (PosDir Dᶜ.card r s)) :=
  Grassmann.ext (rightDir D m h t r s) (posEmbed (monomial J))

theorem map_vectors {α β : Type} (F : (α → ℂ) →ₗ[ℂ] (β → ℂ)) (l : List (α → ℂ)) :
    ExteriorAlgebra.map F (l.map (ExteriorAlgebra.ι ℂ)).prod =
      ((l.map F).map (ExteriorAlgebra.ι ℂ)).prod := by
  simp only [map_list_prod,List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι]

theorem exchange (J : Finset (PosDir Dᶜ.card r s)) (x : Positions n h t)
    {u : Times m} (hu : u ∈ posTimes m) :
    rightTest D m h t J * Grassmann.ext (leftDir D m h t r s) (G.lift.anchoredForm 0 0 (x,u)) =
      (-1 : ℂ) ^ (J.card * (m * (h+t))) •
       (Grassmann.ext (leftDir D m h t r s) (G.lift.anchoredForm 0 0 (x,u)) * rightTest D m h t J) := by
  obtain ⟨l,hl,he⟩ := monomial_eq_prod J
  have hp : Form.ofFun (planeWave (0 : Fin n → Fin h → ℂ)) =
      (1 : Form (GraphSpace n m h t) (GraphDir n m h t)) := by
    funext z
    simp [Form.ofFun,planeWave]
  rw [anchoredForm,hp,one_mul,List.ofFn_eq_map,
    prod_propagatorAlong_apply _ (fun e => G.lift.anchoredEdgeMap e) 0 _ (p := (x,u))
      (fun i _ => hu i),rightTest,he,map_smul,mul_smul_comm,smul_mul_assoc,smul_comm]
  simp only [Grassmann.ext,posEmbed,map_vectors,prod_mul_prod_comm
    (List.map _ (List.map _ l)),List.length_map,hl]
  simp [List.length_flatMap,vecsAlong_length]

theorem restrict_zero (ho : Off D G) (z : Points D h t r s m) (hp : z.2 ∈ posTimes m) :
    product D G h t r s 0 (ambient D z) = shuffleSign m h t r s •
      (Grassmann.ext (leftDir D m h t r s) (G.lift.anchoredForm 0 0 (z.1.1,z.2)) *
       Grassmann.ext (rightDir D m h t r s) ((pinned D G ho).anchoredForm 0 0 (z.1.2,z.2))) := by
  have he := form_factors D G ho 0 0 (on_ambient D z) hp
  rw [tangent_ambient,normal_ambient,left_eq,right_eq] at he
  simp only [form,Graph.form,anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap,Grassmann.ext] at he ⊢
  exact he

def normalization (D : Finset (Fin n)) (h r : ℕ) : ℂ :=
  (Real.pi ^ (-((h*n + r*Dᶜ.card : ℕ) : ℝ)) : ℝ)

def mixed (u : Fin k → Fin m × Fin (h+r)) (f : JointSpace n Dᶜ.card h t r s → ℂ)
    (K : Finset (Fin m)) (a : Grassmann (Dir D m h t r s)) (z : Points D h t r s m) : ℂ :=
  normalization D h r * f z.1 * G.lift.zFactor u (ambient D z) *
    coeff (output D h t r s K) (a * product D G h t r s 0 (ambient D z))

variable {D} {G : Graph n (m+1)}
  (u : Fin k → Fin (m+1) × Fin (h+r)) {f : JointSpace n Dᶜ.card h t r s → ℂ}
  (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hc hf in
theorem mixed_sharp (K : Finset (Fin (m+1))) (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Sharp (rate D G h t r s K) (mixed D G u f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hv : Survives D G h t r s
  · let ho := hv.off hc
    obtain ⟨b,c,q,w,he⟩ := split_word (t := t) (s := s) D G ho u
    have hp := paired_sharp D G ho I J q w K hg hd (hv.box_rank ho) v hf
    refine (hp.mul (normalization D h r * shuffleSign (m+1) h t r s *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro z τ hτ
    rw [mixed,he,restrict_zero D G ho _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest,rightTest]
    simp only [map_mul,mul_assoc]
    ring
  · refine Sharp.zero.congr ?_
    intro z τ hτ
    have hz : product D G h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hv ⟨_,on_ambient D (z,τ),hτ,0,hn⟩
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

include hg hd hc hf in
theorem mixed_converges (K : Finset (Fin (m+1))) (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Converges (mixed D G u f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) :=
  (mixed_sharp u hg hd hc v hf K I J).toConverges

end HTProof.Graph.Defect
end
