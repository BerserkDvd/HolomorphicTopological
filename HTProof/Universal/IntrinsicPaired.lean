module

public import HTProof.Universal.DefectPaired
public import HTProof.Universal.IntrinsicBerezin
public import HTProof.Universal.IntrinsicConvergence

/-!
# The product of a tangential and a normal form with common times

Layer U, for statement U8 of `SPEC.md` with a defect (section 7).

The integrand of a graph with bulk and defect edges is a product in one exterior algebra. One factor
is the form of a graph `G` in the tangential directions, with all vertices and all edges. The other
factor is the form of a graph `B` in the normal directions. Its vertices are the bulk vertices and a
last vertex at the origin, and its edges are a subset `j` of the edges of `G`, the bulk edges. The
two factors have the differentials of the Schwinger times of these edges in common.

* `normalDir`: the embedding of the differentials of the normal graph into those of all positions
  and times.
* `paired`: a coefficient of the product, for monomials `I` and `J` in the differentials of the test
  form and a function `f` of all positions. It is a finite sum of integrands `jointIntegrand` with
  constant factors (`paired_eq`).
* `paired_converges`: if `G` and `B` are connected, `B` has an edge and the inequality `Rank` holds,
  the integrals over the positions and the times converge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open GraphDir Grassmann
variable {b k l : ℕ} (j : Fin b ↪ Fin m)

/-- The inclusion of the differentials of the positions and of the times of the edges in the subset
`j` into the differentials of the positions and of the times of all edges. -/
def includeTimes : GraphDir n b r s → GraphDir n m r s :=
  fun i => toLex (Sum.map id j (ofLex i))

/-- The inclusion `includeTimes` is injective. -/
theorem include_injective : Function.Injective (includeTimes (n := n) (r := r) (s := s) j) :=
  toLex.injective.comp ((Function.injective_id.sumMap j.injective).comp ofLex.injective)

/-- The embedding of the differentials of the normal graph into those of the configurations with the
vertices in `D` on the defect. The positions of the normal graph are the normal positions of the
bulk vertices, and its `i`-th time is that of the edge `j i`. -/
def normalDir (h t r s : ℕ) : GraphDir Dᶜ.card b r s → Dir D m h t r s :=
  rightDir D m h t r s ∘ includeTimes j

/-- The embedding of the differentials of the normal graph is injective. -/
theorem normal_injective : Function.Injective (normalDir D j h t r s) :=
  (right_inj D).comp (include_injective j)

variable (B : Graph (Dᶜ.card+1) b) (I : Finset (PosDir n h t)) (J : Finset (PosDir Dᶜ.card r s))
  (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
  (f : JointSpace n Dᶜ.card h t r s → ℂ) (K : Finset (Fin m))

/-- The function `f` of the positions times the factors of the derivatives in the shifts, times a
coefficient of the product of the tangential form of `G` and the normal form of `B` at zero shifts.
It is the coefficient of all differentials of the positions and of `dt_K`. The monomials `I` and `J`
are the differentials of the test form. -/
def paired (z : Points D h t r s m) : ℂ :=
  f z.1 * G.lift.zFactor q (z.1.1,z.2) * B.zFactor w (z.1.2,z.2 ∘ j) *
    coeff (output D h t r s K)
      (Grassmann.ext (leftDir D m h t r s)
        (posEmbed (monomial I) * G.lift.anchoredForm 0 0 (z.1.1,z.2)) *
      Grassmann.ext (normalDir D j h t r s)
        (posEmbed (monomial J) * B.anchoredForm 0 0 (z.1.2,z.2 ∘ j)))

/-- The coefficient of the product as a finite sum of products of a coefficient of the tangential
form and one of the normal form, with constant factors. -/
theorem paired_eq (z : Points D h t r s m) :
    paired D G j B I J q w f K z =
      ∑ M, ∑ N, factor (output D h t r s K) (leftDir D m h t r s) (normalDir D j h t r s) M N *
        jointIntegrand G.lift B j I J (Defect.clocks M) (Defect.clocks N) q w f z := by
  rw [paired,expand (j := j) (left_inj D) (normal_injective D j) (output_left D K)
    (fun v i => output_right D K v i) (fun v i k => left_pos D v i (includeTimes j k))
    (right_pos D) (fun _ => rfl)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  simp only [jointIntegrand,scalar,testFunctional,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  ring

variable {m : ℕ} {G : Graph n (m+1)} {j : Fin b ↪ Fin (m+1)}
  {B : Graph (Dᶜ.card+1) b} {f : JointSpace n Dᶜ.card h t r s → ℂ}

/-- **Convergence for the product of a tangential and a normal form.** Let `G` and `B` be connected,
let `B` have an edge, let `Rank` hold, and let `f` with all its derivatives be bounded by a Gaussian
in the tangential position of one vertex. Then the integrals over the positions and the times
converge. -/
theorem paired_converges (hg : G.Connected) (hb : B.Connected) (hp : 0 < b)
    (hr : Rank G.lift B j (h+t) (r+s)) (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
    (q : Fin k → Fin (m+1) × Fin h) (K : Finset (Fin (m+1))) :
    Converges (paired D G j B I J q w f K) := by
  cases b with
  | zero => omega
  | succ b =>
    simp_rw [show paired D G j B I J q w f K = _ from funext (paired_eq D G j B I J q w f K)]
    apply Converges.sum
    intro M
    apply Converges.sum
    intro N
    by_cases hz : orientation (output D h t r s K) (leftDir D (m+1) h t r s)
        (normalDir D j h t r s) M N = 0
    · simp only [factor,hz,zero_mul]
      exact Converges.zero
    have he := (admissible (j := j) (left_inj D) (normal_injective D j) M N (output_left D K)
      (fun v i => output_right D K v i) (fun v i k => left_pos D v i (includeTimes j k))
      (right_pos D) (fun _ => rfl) hz).2.2
    exact (converges j I J _ _ q w (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos)
      hf hr he).mul _

end HTProof.Graph.Defect.Intrinsic
end
