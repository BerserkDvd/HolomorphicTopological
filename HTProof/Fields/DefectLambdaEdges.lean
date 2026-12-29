module

public import HTProof.Fields.DefectLambdaFree
public import HTProof.Fields.DefectLambdaSource

/-!
# The output of a graph after a change of the order and the directions of its edges

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). The graph has a vertex on the
defect, and all its edges carry the propagator of the bulk of dimension `d`. A permutation of the
edges and a reversal of the edges in a set `S` change its momentum polynomial by the signs of the
propagators, modulo the total momenta along the defect (`edge_relation`). The same holds for the
contraction of the edges with inputs of momenta `μ v`, modulo the ideal shifted by the momentum of
the output (`transport`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Filter Topology Koszul
variable (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (hc : 0 < r+s)
  (hd : D.Nonempty) (hg : A.Connected) (hm : 0 < m)
  (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m))

include hd hg hm in
/-- If the edges are permuted by `σ` and those in `S` are reversed, the momentum polynomial changes
by the signs of the propagators, modulo the total momenta along the defect. -/
theorem edge_relation (t : ℕ) (q : List (Fin m × Fin (h+r))) :
    reflectWord S q.get • Marked.symbol D ((A.orient S).permEdges σ.symm) t hc
        (List.ofFn (Prod.map σ id ∘ q.get)) -
      (edgeOrder σ (h+r+(t+s)) * Graph.orientation S (h+r+(t+s))) •
        Marked.symbol D A t hc q ∈ ideal (n+1) r (0 : Lambda.Mom h) := by
  refine action_kernel (t := t) (s := s) 0 _ fun a => ?_
  have h₁ := (symbol_limit D _ hc hd ((hg.orient S).permEdges σ.symm) hm
    (List.ofFn (Prod.map σ id ∘ q.get)) a).const_mul (reflectWord S q.get)
  have h₂ := (symbol_limit D A hc hd hg hm q a).const_mul
    (edgeOrder σ (h+r+(t+s)) * Graph.orientation S (h+r+(t+s)))
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero]
  refine tendsto_nhds_unique (h₁.congr (fun L => ?_)) h₂
  have hq : Prod.map σ.symm id ∘ (Prod.map σ id ∘ q.get) = q.get := by
    funext i
    apply Prod.ext <;> simp
  have hs {k : ℕ} (f : Fin k → Fin m × Fin (h+r)) :
      surface D ((A.orient S).permEdges σ.symm) (List.ofFn f).get a.a L =
      surface D ((A.orient S).permEdges σ.symm) f a.a L := by
    simp [surface,flow,field,Graph.Defect.source,Graph.zFactor,← List.prod_ofFn]
  rw [hs,surface_permEdges,hq,surface_orient,edgeOrder_self σ (by omega),permSign]
  linear_combination (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : ℂ)^(h+r+(t+s)+1) *
    Graph.orientation S (h+r+(t+s)) * (vertexFactor h)⁻¹ * surface D A q.get a.a L *
      reflectWord_sq S q.get

variable (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))
include hd hg hm in
/-- **If the edges are permuted by `σ` and those in `S` are reversed, the contraction of the edges
changes by the signs of the propagators**, for inputs with the momenta `μ v` and modulo the total
momenta shifted by the momentum of the output. -/
theorem transport (t : ℕ) (U : EdgeJets m (Fin k) (h+r)) :
    Marked.reduce D ((A.orient S).permEdges σ.symm) (source ρ μ) t hc
        (transportEdges σ S k (h+r) U) -
      (edgeOrder σ (h+r+(t+s)) * Graph.orientation S (h+r+(t+s))) •
        Marked.reduce D A (source ρ μ) t hc U ∈ ideal k r (tangent μ) := by
  induction U using wordJet_induction with
  | add U V hu hv =>
    rw [map_add,map_add,map_add,smul_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet,← List.prod_ofFn]]
    generalize List.ofFn q = w
    rw [transport_word,map_smul,Marked.reduce_word,
      show wordJet (Prod.map σ id ∘ w.get) P =
        wordJet (List.ofFn (Prod.map σ id ∘ w.get)).get P by simp [wordJet,← List.prod_ofFn],
      Marked.reduce_word]
    have H := Ideal.mul_mem_left _ P (source_mem ρ μ (edge_relation D A hc hd hg hm σ S t w))
    simpa only [map_sub,map_smul,mul_sub,mul_smul_comm] using H

end HTProof.Pairing.Defect.Momentum
end
