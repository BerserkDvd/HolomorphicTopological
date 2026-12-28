module

public import HTProof.Universal.DefectTestSplit
public import HTProof.Universal.GraphSplitTestMoment

/-!
# The cutoff theorem for the original restricted graph

Section 7, U8(a,b). Use ordinary bulk test data, evaluated on restricted
positions. No rank, survival or separation hypothesis is imposed.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical

variable {n m h t r s k : ℕ} {D : Finset (Fin n)}
  {G : Graph n (m+1)} (u : Fin k → Fin (m+1) × Fin (h+r))
  (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)

theorem pulled_envelope {v : Fin n}
    {f : Positions n (h+r) (t+s) → ℂ} (hf : Enveloped (envelope (pin v) 1) f) :
    Enveloped (fun z => envelope (pin v) 1 z.1) (f ∘ merge D h t r s) := by
  have hm (z : JointSpace n Dᶜ.card h t r s) :
      envelope (pin v) 1 (merge D h t r s z) ≤ envelope (pin v) 1 z.1 := by
    simp only [envelope,quad_pin,Pi.one_apply,div_one,Real.exp_le_exp,neg_le_neg_iff]
    simp [Space.esq,merge,Fin.sum_univ_add]
    have hp := Space.esq_nonneg (anchorPos _ r s z.2 (collapse D v))
    unfold Space.esq at hp
    linarith
  have hh := hf.comp_linear (merge D h t r s)
  refine ⟨hh.1,fun d => ?_⟩
  obtain ⟨C,hC⟩ := hh.2 d
  exact ⟨|C|,fun z => (hC z).trans (mul_le_mul (le_abs_self _) (hm z)
    (Real.exp_pos _).le (abs_nonneg _))⟩

include hg hd hc in
theorem pulled_sharp (K : Finset (Fin (m+1))) (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Sharp (rate D G h t r s K) (mixed D G u f K (pullForm D (m+1) h t r s (monomial M))) := by
  obtain ⟨x,y,he⟩ := decompose D (m+1) h t r s M
  rw [he]
  have hex {α : Type} [LinearOrder α] [Fintype α] (z : Grassmann α) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  refine (Sharp.sum fun I => Sharp.sum fun J =>
    (mixed_sharp u hg hd hc v hf K I J).mul (coeff I x * coeff J y)).congr ?_
  intro z τ _
  conv_rhs => rw [hex x,hex y]
  simp only [mixed,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc (coeff _ x),mul_left_comm (coeff _ x)]
  rfl

include hg hd hc in
theorem pulled_converges (K : Finset (Fin (m+1))) (M : Finset (PosDir n (h+r) (t+s)))
    {f : JointSpace n Dᶜ.card h t r s → ℂ} (v : Fin n)
    (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f) :
    Converges (mixed D G u f K (pullForm D (m+1) h t r s (monomial M))) :=
  (pulled_sharp u hg hd hc K M v hf).toConverges

def integrand (D : Finset (Fin n)) (G : Graph n (m+1)) (h t r s : ℕ)
    (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s)))
    (z : Points D h t r s (m+1)) : ℂ :=
  normalization D h r * G.lift.zFactor u (ambient D z) *
    coeff Finset.univ (pullForm D (m+1) h t r s (a (ambient D z).1) *
      product D G h t r s 0 (ambient D z))

def componentDensity (D : Finset (Fin n)) (G : Graph n (m+1)) (h t r s : ℕ)
    (u : Fin k → Fin (m+1) × Fin (h+r))
    (a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s)))
    (K : Finset (Fin (m+1))) (z : Points D h t r s (m+1)) : ℂ :=
  normalization D h r * G.lift.zFactor u (ambient D z) *
    coeff (output D h t r s K) (pullForm D (m+1) h t r s (a (ambient D z).1) *
      product D G h t r s 0 (ambient D z))

include hg hd hc in
theorem component_sharp (K : Finset (Fin (m+1))) {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))}
    (ha : IsTestData a) : Sharp (rate D G h t r s K) (componentDensity D G h t r s u a K) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  refine (Sharp.sum fun I => pulled_sharp u hg hd hc K I v
    (pulled_envelope (D := D) (h := h) (t := t) (r := r) (s := s) (v := v) (hv I))).congr ?_
  intro z τ _
  have hex (x) : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
  rw [componentDensity,hex]
  simp only [mixed,ambient,Function.comp_apply,map_sum,map_smul,Finset.sum_mul,
    smul_mul_assoc,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include hg hd hc in
theorem component_converges (K : Finset (Fin (m+1))) {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))}
    (ha : IsTestData a) : Converges (componentDensity D G h t r s u a K) :=
  (component_sharp u hg hd hc K ha).toConverges

include hg hd hc in
theorem test_converges {a : Form (Positions n (h+r) (t+s)) (PosDir n (h+r) (t+s))}
    (ha : IsTestData a) : Converges (integrand D G h t r s u a) := by
  simpa only [show componentDensity D G h t r s u a Finset.univ = integrand D G h t r s u a
    from funext fun z => by rw [componentDensity,output_top,integrand]]
      using component_converges u hg hd hc Finset.univ ha

end HTProof.Graph.Defect
end
