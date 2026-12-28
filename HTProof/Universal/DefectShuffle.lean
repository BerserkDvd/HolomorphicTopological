module

public import HTProof.Analysis.OrderedShuffle
public import HTProof.Universal.DefectInside

/-!
# Separating the inner propagators in the original edge order

Section 7, U8(d). Shuffle whole propagators, then include the ordered
product on the induced graph. External edges still use the original
positions of their endpoints. Only the external clocks enter their
product.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def edgeSign (d : ℕ) : ℂ :=
  ((-1 : ℂ)^d) ^ invCount (fun e => e ∈ G.edgeSet C) (List.finRange m)

def outside (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  (((List.finRange m).filter fun i => i ∉ G.edgeSet C).map fun e =>
    propagatorAlong (frame D m h t r s) (G.edgeMap e) 0 q).prod

theorem product_inside {q : X n m h t r s} (hp : ∀ i, 0 < q.2 i) :
    product D G h t r s 0 q = edgeSign G C (h+r+(t+s)) •
      (ExteriorAlgebra.map (innerForms D G C h t r s)
        (product (innerMarks D C) (G.induced C) h t r s 0 (subpoint G C q)) * outside D G C q) := by
  let w := fun e => propagatorAlong (frame D m h t r s) (G.edgeMap e) 0 q
  have hh (i j) : w i * w j = (-1 : ℂ)^(h+r+(t+s)) • (w j * w i) :=
    propagatorAlong_mul_comm _ _ _ _ _ (hp i) (hp j)
  rw [product,Pi.list_prod_apply,List.map_ofFn,List.ofFn_eq_map]
  change ((List.finRange m).map w).prod = _
  rw [ordered_shuffle (fun e => e ∈ G.edgeSet C) hh,sorted_filter]
  refine congrArg (fun z => edgeSign G C (h+r+(t+s)) • (z * outside D G C q)) ?_
  rw [product,Pi.list_prod_apply,List.map_ofFn,List.ofFn_eq_map,map_list_prod,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => inner_prop D G C i 0 (hp _))

theorem same_edge {p q : X n m h t r s} {e : Fin m} (hx : p.1 = q.1) (ht : p.2 e = q.2 e) :
    G.edgeMap e p = G.edgeMap e q := by
  change (p.1 (G.src e) - p.1 (G.tgt e),p.2 e) = (q.1 (G.src e) - q.1 (G.tgt e),q.2 e)
  rw [hx,ht]

theorem outside_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) (hp : ∀ e ∉ G.edgeSet C, 0 < p.2 e) :
    outside D G C p = outside D G C q := by
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  have hn := of_decide_eq_true (List.mem_filter.mp he).2
  have h := ht e hn
  have hq := (hp e hn).trans_eq h
  rw [propagatorAlong_apply _ _ _ (hp e hn),propagatorAlong_apply _ _ _ hq]
  simp only [vecsAlong,same_edge G hx h]

end HTProof.Graph.Defect
end
