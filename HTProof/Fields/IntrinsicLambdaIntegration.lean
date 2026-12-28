module

public import HTProof.Universal.IntrinsicSurface
public import HTProof.Fields.IntrinsicLambdaChoice

/-! # U4(b) and F2. The mixed polynomial satisfies the vertex relation modulo totals. -/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
open Filter Topology
variable (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)

def symbol (t : ℕ) (q : List (Fin m × Fin (h+r))) :=
  Graph.Defect.Intrinsic.mixedPoly D G E q.get t hg hd hu had hc

theorem symbol_perm {x y : List (Fin m × Fin (h+r))} (he : x.Perm y) :
    symbol D G E hc hg hd hu had t x = symbol D G E hc hg hd hu had t y :=
  Graph.Defect.Intrinsic.mixed_perm D G E hc hg hd hu had he

variable (q : List (Fin m × Fin (h+r)))

theorem symbol_limit (a : Probe (n+1) h t r s) :
    Tendsto (Graph.Defect.Intrinsic.probeFlux D G E q.get a) (𝓝[>] 0)
      (𝓝 (Graph.Defect.action a (symbol D G E hc hg hd hu had t q))) := by
  rw [symbol,← Graph.Defect.Intrinsic.local_polynomial]
  exact (Graph.Defect.Intrinsic.local_marked D G E q.get hg hd hu had hc).2 a

theorem symbol_total (t : ℕ) (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) :
    MvPolynomial.X (v,j) * symbol D G E hc hg hd hu had t q +
      ∑ e, (G.lift.incidence e v : ℂ) • symbol D G E hc hg hd hu had t ((e,j)::q) ∈
        ideal (n+1) r (0 : Lambda.Mom h) := by
  refine action_kernel (t := t) (s := s) v _ fun a => ?_
  let b : Probe (n+1) h t r s := ⟨_,a.test.partialJet id [(v,j)]⟩
  have hb := symbol_limit D G E hc hg hd hu had q b
  have he := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) =>
    (symbol_limit D G E hc hg hd hu had ((e,j)::q) a).const_mul (G.lift.incidence e v : ℂ)
  have hz : Graph.Defect.action b (symbol D G E hc hg hd hu had t q) +
      ∑ e, (G.lift.incidence e v : ℂ) *
        Graph.Defect.action a (symbol D G E hc hg hd hu had t ((e,j)::q)) = 0 := by
    refine tendsto_nhds_unique (hb.add he) (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun L hL => ?_))
    simp only [b,Graph.Defect.Intrinsic.probe_vertex D G E hc hg hd hu had q a v j hv hL,
      neg_mul,Finset.sum_neg_distrib,neg_add_cancel]
  have hx := action_substitute a id [(v,j)] (symbol D G E hc hg hd hu had t q)
  rw [substitute_id,show variablesOf [(v,j)] = MvPolynomial.X (v,j) by simp [variablesOf]] at hx
  simp only [map_add,map_sum,map_smul,smul_eq_mul,← hx]
  exact hz

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end
