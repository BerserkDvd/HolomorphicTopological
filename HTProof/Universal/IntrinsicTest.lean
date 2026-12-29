module

public import HTProof.Universal.DefectTest
public import HTProof.Universal.IntrinsicMixed
public import HTProof.Universal.IntrinsicWords

/-!
# Convergence of the integral of a graph with bulk and defect edges

Layer U, for statements U8(a) and U8(b) of `SPEC.md` with a defect (section 7). The bulk is
`ℂ^(h+r) × ℝ^(t+s)` and the defect is `ℂ^h × ℝ^t`.

Let the graph be connected, with vertices on the defect and in the bulk, and let the codimension of
the defect be positive. The defect edges are a set `E` of edges between vertices on the defect. The
test form may depend on all positions together.

* `density`: the integrand as a function of the positions and the Schwinger times, with the factors
  of derivatives in the shifts.
* `test_converges`: its integrals converge in the sense of `Converges`. At positive times the
  integral over the positions converges absolutely, and its value is absolutely integrable over the
  times in `(0, L]`.
* `cutoff`: statements U8(a) and U8(b). The integral over the times in `[ε, L]` converges for
  `ε → 0` to the integral over `(0, L]`, and this integral tends to zero for `L → 0`.

There is no condition on the exponents `τ`. If `E` is not the set of all edges between vertices on
the defect, the product of the propagators is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann MeasureTheory Filter Topology

/-- A connected graph with vertices on the defect and in the bulk has a bulk edge. -/
theorem bulk_edges (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty) :
    0 < (G.edgeSet D)ᶜ.card := by
  have h := Finset.card_le_univ (G.contract D).tree
  rw [(G.contract D).card_tree (G.connected_contract D hg hd),Fintype.card_fin] at h
  exact lt_of_lt_of_le (Finset.card_pos.mpr hu) (by omega)

variable {k l : ℕ} {D} {G : Graph n (m+1)}
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
  (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)

include hg hd hu in
/-- The integrals converge for a function `f` of the positions times a monomial in the differentials
of the positions, with a word of tangential and a word of normal derivatives in the shifts. All
derivatives of `f` are bounded by a Gaussian in the tangential position of one vertex. -/
theorem pulled_converges (K : Finset (Fin (m+1))) (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Converges (mixed D G q w f K (pullForm D (m+1) h t r s (monomial M))) := by
  obtain ⟨x,y,he⟩ := decompose D (m+1) h t r s M
  rw [he]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Converges.sum fun I => Converges.sum fun J =>
    (mixed_converges q w hg hd (bulk_edges D G hg hd hu) v hf K I J).mul
      (coeff I x * coeff J y)).congr ?_
  intro z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

/-- **The integrand of a graph with bulk and defect edges**: the coefficient of all differentials of
the positions and of `dt_K` in the test form times the product of the propagators at zero shifts,
times the factors of the derivatives `u` in the shifts. The powers of `π` in the volume of the
positions are included. -/
def density (D : Finset (Fin n)) (G : Graph n (m+1)) (E : Finset (Fin (m+1)))
    (h t r s : ℕ) (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s)))
    (K : Finset (Fin (m+1))) (z : Points D h t r s (m+1)) : ℂ :=
  normalization D h r * G.lift.zFactor u (ambient D z) *
    coeff (output D h t r s K) (pullForm D (m+1) h t r s (a (ambient D z).1) *
      product D G E h t r s 0 (ambient D z))

variable {E : Finset (Fin (m+1))} (he : E ⊆ G.edgeSet D) (hc : 0 < r+s)
  (u : Fin k → Fin (m+1) × Fin (h+r))
  {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))} (ha : IsTestData a)

include hg hd hu he hc ha in
/-- **The convergence theorem** for a connected graph with vertices on the defect and in the bulk:
at positive times the integral of `density` over the positions converges absolutely, and then the
integral over the times in `(0, L]` does. -/
theorem test_converges (K : Finset (Fin (m+1))) :
    Converges (density D G E h t r s u a K) := by
  by_cases hi : E = G.edgeSet D
  · subst E
    rcases split_word (t := t) (s := s) D G u with hz|⟨b,c,p,y,hpy⟩
    · refine Converges.zero.congr ?_
      intro z τ _
      rw [density,hz,mul_zero,zero_mul]
    obtain ⟨v,hv⟩ := ha.exists_enveloped
    refine (Converges.sum fun I => pulled_converges p y hg hd hu K I v
      (pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv I))).congr ?_
    intro z τ _
    have hex (x) : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
    rw [density,hpy,hex]
    simp only [mixed,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
      smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Converges.zero.congr ?_
    intro z τ hτ
    have hz : product D G E h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hi (selection D G (on_ambient D (z,τ)) hτ hc 0 he hn)
    rw [density,hz,mul_zero,map_zero,mul_zero]

include hg hd hu he hc ha in
/-- **Statements U8(a) and U8(b).** The integral over the times in `(0, L]` converges absolutely. It
is the limit for `ε → 0` of the integrals over the box `[ε, L]`, and it tends to zero for
`L → 0`. -/
theorem cutoff {L : ℝ} (hL : 0 < L) :
    let F := density D G E h t r s u a Finset.univ
    IntegrableOn (integratePos F) (cube (m+1) L) volume ∧
    Tendsto (regulated F L) (𝓝[>] 0) (𝓝 (value F L)) ∧
    Tendsto (value F) (𝓝[>] 0) (𝓝 0) := by
  have hp := test_converges hg hd hu he hc u ha Finset.univ
  exact ⟨hp.absolute hL,hp.limit hL,hp.small⟩

end HTProof.Graph.Defect.Intrinsic
end
