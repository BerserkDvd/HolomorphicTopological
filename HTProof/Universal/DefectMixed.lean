module

public import HTProof.Universal.DefectCoordinates

/-!
# The integrand of a graph with vertices on the defect

Layer U, for statement U8(a,b) of `SPEC.md` with a defect (section 7). The vertices in `D` lie on
the defect. The integrand `mixed` is a function `f` of the positions times a component of the
product of a constant form `a` with the propagators of the edges, restricted to these
configurations. It contains the factors of the derivatives in the shifts and the power of `π` in the
volume of the positions (`normalization`). The component contains the differentials of all positions
and of the Schwinger times of the edges in a set `K` (`output`).

Without shifts the product of the restricted propagators is, up to a sign, the product of two forms,
that of the graph along the defect and that in the normal directions (`restrict_zero`). So the
bounds for such products give `mixed_sharp`: for a connected graph with a vertex on the defect, and
a function `f` which decays in the position of a vertex along the defect, the integral over the
positions converges absolutely, and for small times it has the bound `Sharp` with the exponent
`rate`. In particular the integral over the times in `(0, L]` converges (`mixed_converges`). No
condition on the ranks or on the numbers `τ` is needed: the graph satisfies the condition `Rank`, or
the product of the restricted propagators is identically zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)

/-- A monomial in the differentials of the positions along the defect. -/
def leftTest (m r s : ℕ) (I : Finset (PosDir n h t)) :=
  Grassmann.ext (leftDir D m h t r s) (posEmbed (monomial I))

/-- A monomial in the differentials of the normal positions of the vertices in the bulk. -/
def rightTest (m h t : ℕ) (J : Finset (PosDir Dᶜ.card r s)) :=
  Grassmann.ext (rightDir D m h t r s) (posEmbed (monomial J))

/-- Moving a monomial `J` in the normal differentials past the form of the graph along the defect
gives the sign `(-1)^(|J| m (h+t))`, where `m` is the number of the edges. -/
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
  simp only [Grassmann.ext,posEmbed,map_prod_ι,prod_mul_prod_comm
    (List.map _ (List.map _ l)),List.length_map,hl]
  simp [List.length_flatMap,vecsAlong_length]

/-- Without shifts the product of the restricted propagators is, up to the sign `shuffleSign`, the
form of `G` along the defect times the form of `pinned D G ho` in the normal directions. -/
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

/-- The power of `π` in the volume of the positions: a factor `1/π` for each of the `h` holomorphic
directions of every vertex and for each of the `r` normal holomorphic directions of every vertex in
the bulk. -/
def normalization (D : Finset (Fin n)) (h r : ℕ) : ℂ :=
  (Real.pi ^ (-((h*n + r*Dᶜ.card : ℕ) : ℝ)) : ℝ)

/-- The integrand of a graph with vertices on the defect: the product of the power `normalization`
of `π`, the function `f`, the factors of the derivatives `u`, and the component `output D h t r s K`
of the constant form `a` times the restricted propagators. -/
def mixed (u : Fin k → Fin m × Fin (h+r)) (f : JointSpace n Dᶜ.card h t r s → ℂ)
    (K : Finset (Fin m)) (a : Grassmann (Dir D m h t r s)) (z : Points D h t r s m) : ℂ :=
  normalization D h r * f z.1 * G.lift.zFactor u (ambient D z) *
    coeff (output D h t r s K) (a * product D G h t r s 0 (ambient D z))

variable {D} {G : Graph n (m+1)}
  (u : Fin k → Fin (m+1) × Fin (h+r)) {f : JointSpace n Dᶜ.card h t r s → ℂ}
  (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hc hf in
/-- **The bound for small times.** For a connected graph with a vertex on the defect and any
function `f` which decays with all its derivatives in the position of a vertex along the defect, the
integrand has the property `Sharp` with the exponent `rate D G h t r s K`. The constant form is the
product of a monomial in the differentials along the defect and one in the normal differentials. -/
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
/-- Under the same conditions the integral of `mixed` over the positions, and then that over the
times in `(0, L]`, converges absolutely. -/
theorem mixed_converges (K : Finset (Fin (m+1))) (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s)) :
    Converges (mixed D G u f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) :=
  (mixed_sharp u hg hd hc v hf K I J).toConverges

end HTProof.Graph.Defect
end
