module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Universal.DefectMixed
public import HTProof.Universal.IntrinsicFactors

/-!
# Convergence for a function of all positions

Layer U, for statements U8(a) and U8(b) of `SPEC.md` with a defect (section 7).

The defect edges are all edges between vertices on the defect. The integrand `mixed` is a function
`f` of the positions times a coefficient of the product of a form with the propagators, with a word
`q` of tangential derivatives in the shifts of all edges and a word `w` of normal derivatives in the
shifts of the bulk edges. The normal part belongs to the graph `G.contract D`, in which the vertices
on the defect are contracted to one vertex at the origin. Its Schwinger times are those of the bulk
edges.

* `restrict_zero`: at zero shifts the product of the propagators, in the order of the edges, is a
  sign times the product of the tangential form of `G` and the normal form of `G.contract D`.
* `mixed_converges`: for a connected graph with a vertex on the defect and a bulk edge the integrals
  converge in the sense of `Converges`. They converge absolutely over the positions at positive
  times, and then over the times in `(0, L]`. There is no assumption on the exponents `τ`: if the
  inequality `Rank` fails, the product of the propagators is identically zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable {k l : ℕ}

/-- At zero shifts and positive times the product of the propagators is the sign `phase` times the
product of the tangential form of the graph and the normal form of its bulk edges, with the vertices
on the defect contracted to the origin. -/
theorem restrict_zero (z : Points D h t r s m) (hp : z.2 ∈ posTimes m) :
    product D G (G.edgeSet D) h t r s 0 (ambient D z) =
      phase D G h t r s (List.finRange m) •
      (Grassmann.ext (leftDir D m h t r s) (G.lift.anchoredForm 0 0 (z.1.1,z.2)) *
       Grassmann.ext (normalDir D (clocks D G) h t r s)
         ((G.contract D).anchoredForm 0 0 (z.1.2,z.2 ∘ clocks D G))) := by
  have he := factors D G 0 (on_ambient D z) hp
  rw [tangent_ambient,restricted,normal_ambient] at he
  simp only [anchoredForm,Pi.mul_apply,Form.ofFun,planeWave,Pi.zero_apply,
    Function.comp_def,zero_mul,Finset.sum_const_zero,Complex.exp_zero,map_one,one_mul,
    lift_anchoredEdgeMap] at he ⊢
  exact he

/-- The image of the monomial `J` in the differentials of the normal positions does not depend on
the set of the edges of the normal graph. -/
theorem normal_test {b : ℕ} (j : Fin b ↪ Fin m) (J : Finset (PosDir Dᶜ.card r s)) :
    Grassmann.ext (normalDir D j h t r s) (posEmbed (monomial J)) = rightTest D m h t J := by
  rw [rightTest,monomial_eq_prod_θ J rfl]
  simp only [map_list_prod,List.ofFn_eq_map,List.map_map,Function.comp_def,posEmbed_θ,
    ext_θ (normal_injective D j),ext_θ (right_inj D)]
  rfl

/-- The function `f` of the positions times the factors of the tangential derivatives `q` and of the
normal derivatives `w`, and times the coefficient of all differentials of the positions and of
`dt_K` in the form `a` times the product of the propagators. The powers of `π` in the volume of the
positions are included. -/
def mixed (q : Fin k → Fin m × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
    (f : JointSpace n Dᶜ.card h t r s → ℂ) (K : Finset (Fin m))
    (a : Grassmann (Dir D m h t r s)) (z : Points D h t r s m) : ℂ :=
  normalization D h r * f z.1 * G.lift.zFactor q (z.1.1,z.2) *
    (G.contract D).zFactor w (z.1.2,z.2 ∘ clocks D G) *
    coeff (output D h t r s K) (a * product D G (G.edgeSet D) h t r s 0 (ambient D z))

variable {D} {G : Graph n (m+1)}
  (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (G.edgeSet D)ᶜ.card × Fin r)
  {f : JointSpace n Dᶜ.card h t r s → ℂ}
  (hg : G.Connected) (hd : D.Nonempty) (hb : 0 < (G.edgeSet D)ᶜ.card) (v : Fin n)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hd hb hf in
/-- **Convergence for a product of monomials in the tangential and the normal differentials.** Let
the graph be connected, with a vertex on the defect and a bulk edge, and let all derivatives of `f`
be bounded by a Gaussian in the tangential position of one vertex. Then the integrals over the
positions and the times converge. -/
theorem mixed_converges (K : Finset (Fin (m+1))) (I : Finset (PosDir n h t))
    (J : Finset (PosDir Dᶜ.card r s)) :
    Converges (mixed D G q w f K (leftTest D (m+1) r s I * rightTest D (m+1) h t J)) := by
  by_cases hr : Rank G.lift (G.contract D) (clocks D G) (h+t) (r+s)
  · have hp := paired_converges D I J w hg (G.connected_contract D hg hd) hb hr v hf q K
    refine (hp.mul (normalization D h r * phase D G h t r s (List.finRange (m+1)) *
      (-1 : ℂ)^(J.card * ((m+1) * (h+t))))).congr ?_
    intro z τ hτ
    rw [mixed,restrict_zero D G _ hτ,mul_smul_comm,mul_assoc (leftTest D _ _ _ I),
      ← mul_assoc (rightTest D _ _ _ J),exchange D G J _ hτ,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,paired,leftTest]
    simp only [map_mul,mul_assoc,normal_test]
    ring
  · refine Converges.zero.congr ?_
    intro z τ hτ
    have hz : product D G (G.edgeSet D) h t r s 0 (ambient D (z,τ)) = 0 :=
      by_contra fun hn => hr (rank D (on_ambient D (z,τ)) hτ hn)
    rw [mixed,hz,mul_zero,map_zero,mul_zero]

end HTProof.Graph.Defect.Intrinsic
end
