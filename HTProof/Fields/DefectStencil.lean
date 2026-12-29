module

public import HTProof.Fields.ComposeJets
public import HTProof.Universal.DefectCutOperator

/-!
# The momentum polynomial of an induced graph, in the bulk or with vertices on the defect

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). If a set `C` of vertices comes
together, the induced graph on `C` acts on the contracted graph by its momentum polynomial. If one
of the vertices in `C` is on the defect, this is the polynomial `Graph.Defect.mixedPoly`. If not, it
is the polynomial of a Laman graph in the bulk. The polynomial `symbol` treats both cases together.
It contains the normalization of the volume of the defect in the first case, and a sign in the
second one.

* `symbol_perm`: it does not depend on the order of the derivatives in the shifts.
* `symbol_zero`: it is zero unless `τ = 0` for the graph.
* `cut_symbol`: the operator `Graph.Defect.cutOperator` of the set `C` is `symbol` for the induced
  graph, with the sign `Graph.Defect.insertionOrientation`. The momentum of a vertex acts by the
  derivative in its position and by the derivatives in the shifts of the edges which leave `C`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m)
  (hc : 0 < r+s) (q : List (Fin m × Fin (h+r)))

/-- **The momentum polynomial of the graph `G`** with the vertices `D` on the defect, after the
derivatives `q` in the shifts of its edges. If a vertex is on the defect, it is
`Graph.Defect.mixedPoly`, divided by `vertexFactor h`. If `D` is empty, it is the polynomial of the
graph in the bulk of dimension `d`, times `(-1)^(d(n-1))` for `n` vertices, and it is zero unless
the graph is Laman. If the graph is not connected, it is zero. -/
def symbol (t : ℕ) (hc : 0 < r+s) (q : List (Fin m × Fin (h+r))) : Momenta n h r :=
  if hg : G.Connected then
    if hd : D.Nonempty then
      (vertexFactor h)⁻¹ • mixedPoly D G q.get t hg hd hc
    else if G.Laman (h+r) (t+s) then
      (-1 : ℂ)^((h+r+(t+s))*(n-1)) • G.substituteI (t+s) q X
    else 0
  else 0

/-- The polynomial of a graph with a vertex on the defect does not depend on the order of the
derivatives in the shifts. -/
theorem mixed_perm (hg : G.Connected) (hd : D.Nonempty)
    {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v) :
    mixedPoly D G u.get t hg hd hc = mixedPoly D G v.get t hg hd hc := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p := by
    let Y := fun i : Fin m × Fin (h+r) => -yCoord i.2 (G.lift.anchoredEdgeMap i.1 p)
    have hs (w : List (Fin m × Fin (h+r))) : (w.map Y).prod = ∏ j, Y (w.get j) := by
      rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    exact (hs u).symm.trans (((hu.map Y).prod_eq).trans (hs v))
  have eq : (fun a : Probe n h t r s => localValue D G u.get a) =
      fun a => localValue D G v.get a := by
    simp only [localValue,probeFlux,flow,field,source,he]
  let R := fun (f : Probe n h t r s → ℂ) (P : Momenta n h r) =>
    P ∈ allowedSpan D h r ∧ (¬ Graph.Defect.Laman D G h t r s → P = 0) ∧
    ∀ a, f a = action a P
  have choose_eq {f g : Probe n h t r s → ℂ} (h₁ : ∃ P, R f P) (h₂ : ∃ P, R g P)
      (e : f = g) : h₁.choose = h₂.choose := by subst g; rfl
  exact choose_eq (exists_polynomial D G u.get hg hd hc)
    (exists_polynomial D G v.get hg hd hc) eq

/-- The polynomial of a Laman graph in the bulk does not depend on the order of the derivatives in
the shifts. -/
theorem bulk_perm {H T : ℕ} (hl : G.Laman H T) (hd : 0 < H+T)
    {u v : List (Fin m × Fin H)} (hu : u.Perm v) :
    G.substituteI T u X = (G.substituteI T v X : Jets (Fin n) H) := by
  let e := Function.Embedding.refl (Fin n)
  have hw (a : List (Fin m × Fin H)) :
      onBlock G T e id (withEdges a (1 : Jets (Fin n) H)) = G.substituteI T a X := by
    rw [onBlock_withEdges G hl hd,one_mul]
    congr 1
    funext i
    simp [jetAt,e]
  have he (a : List (Fin m × Fin H)) :
      withEdges a (1 : Jets (Fin n) H) =
      (a.map fun i => (X (.inl i.1,i.2) : Jets (Letter m (Fin n)) H)).prod := by
    rw [withEdges,map_one,one_mul]
    conv_rhs => arg 1; arg 2; rw [← List.ofFn_get a]
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [← hw,← hw,he,he,(hu.map _).prod_eq]

/-- The polynomial `symbol` does not depend on the order of the derivatives in the shifts. -/
theorem symbol_perm {u v : List (Fin m × Fin (h+r))} (hu : u.Perm v) :
    symbol D G t hc u = symbol D G t hc v := by
  unfold symbol
  split
  · rename_i hg
    split
    · rename_i hd
      rw [mixed_perm D G hc hg hd hu]
    · split
      · rename_i hl
        rw [bulk_perm G hl (by omega) hu]
      · rfl
  · rfl

/-- The polynomial `symbol` is zero if `τ ≠ 0` for the whole graph. -/
theorem symbol_zero (ht : Graph.Defect.tau D G Finset.univ h t r s ≠ 0) :
    symbol D G t hc q = 0 := by
  unfold symbol
  split
  · rename_i hg
    split
    · rename_i hd
      rw [poly_zero D G _ hg hd hc (fun he => ht he.1),smul_zero]
    · rename_i hd
      rw [Finset.not_nonempty_iff_eq_empty.mp hd] at ht
      simp [Graph.Defect.tau,loss] at ht
      exact ite_eq_right (fun h => ht h.1)
  · rfl

/-- **The operator of the set `C`** is the momentum polynomial `symbol` of the induced graph on `C`,
with the sign `insertionOrientation`. The operator `momentumOperator` is put in for the momentum of
a vertex. -/
theorem cut_symbol (C : Finset (Fin n)) (hn : C.Nonempty) (hi : (G.induced C).Connected)
    (u : Fin k → Fin m × Fin (h+r)) :
    cutOperator D G C u t hc =
      insertionOrientation D G C h t r s • aeval (G.momentumOperator C)
        (symbol (innerMarks D C) (G.induced C) t hc (G.innerWord C u)) := by
  by_cases ht : Graph.Defect.tau D G C h t r s = 0
  · rw [cutOperator,dite_eq_left (And.intro ht (And.intro hn hi)),symbol,dite_eq_left hi]
    split
    · rw [map_smul,smul_smul]
    · split
      · rw [map_smul,smul_smul,insertionPoly,
          map_substituteI _ _ _ (G.momentumOperator C) _ (fun _ => aeval_X _ _) (t+s)]
      · rw [map_zero,smul_zero]
  · have hne : Graph.Defect.tau (innerMarks D C) (G.induced C) Finset.univ h t r s ≠ 0 := by
      rwa [tau_inner,liftSet_top]
    rw [cutOperator,dite_eq_right (fun he => ht he.1),symbol_zero _ _ hc _ hne,
      map_zero,smul_zero]

end HTProof.Pairing.Marked
end
