module

public import HTProof.Fields.ExteriorBlock
public import HTProof.Universal.DefectSubgraph
public import HTProof.Fields.DefectWick

/-!
# The two stages of the mixed Wick sum

Section 7, D3. Before taking either cutoff limit one may sum over a
connected inner matching, then a connected matching of its surviving
letters. The uncontracted letters and the total loop power agree. No
dimension count on the quotient or the inner graph is needed.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Graph TensorProduct MeasureTheory
open scoped Classical

variable {n m l h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)

def active (A : Graph (n+1) m) :=
  A.Connected ∧ (A.edgeSet C).Nonempty ∧ (A.induced C).Connected

def firstActive (x : Inside w C) := x.val.val.Nonempty ∧ (insideGraph C x).Connected

theorem active_iff (A : Graph (n+1) m) :
    active C A ↔ ((A.edgeSet C).Nonempty ∧ (A.induced C).Connected) ∧ (A.contract C).Connected := by
  constructor
  · rintro ⟨hg,he,hi⟩
    obtain ⟨j,hj⟩ := he
    exact ⟨⟨⟨j,hj⟩,hi⟩,A.connected_contract C hg ⟨_,((A.mem_edgeSet C j).mp hj).1⟩⟩
  · rintro ⟨⟨he,hi⟩,ho⟩
    exact ⟨connected_of_contract _ _ hi ho,he,hi⟩

theorem active_joined :
    active C (graph (joined C x y)) ↔ firstActive C x ∧ (graph y).Connected := by
  rw [active_iff,firstActive,← Finset.card_pos,← Finset.card_pos,
    graph_inner C _ (fun _ F => F.Connected),graph_outer C _ (fun _ F => F.Connected),
    joined_cut]
  refine and_congr (and_congr (iff_of_eq (congrArg (0 < ·) (inner_count C x y).symm)) Iff.rfl) ?_
  exact iff_of_eq (expand_graph C x.val y (fun _ F => F.Connected))

theorem active_loops (hx : firstActive C x) (hy : (graph y).Connected) :
    loops (n+1) (joined C x y).val.card =
      loops C.card x.val.val.card + loops (Cᶜ.card+1) y.val.card := by
  have h := (active_iff C _).mp ((active_joined C x y).mpr ⟨hx,hy⟩)
  rw [inner_count C x y,outer_count C x y]
  exact loops_cut _ _ h.1.2 h.2

theorem joined_sum {M : Type} [AddCommMonoid M] (F : Matching w → M) :
    (∑ p : Matching w, if active C (graph p) ∧ 0 < (unused p).card then F p else 0) =
      ∑ x : Inside w C, if firstActive C x then
        ∑ y : Next C x.val, if (graph y).Connected ∧ 0 < (unused y).card then
          F (joined C x y) else 0 else 0 := by
  rw [sum_joined C]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : firstActive C x
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [active_joined,final_count,hx,true_and]
  · simp [active_joined,hx]

variable (L c a : ℝ)

def atCut (d : Graph.Defect.Diagram h t r s) : ℂ :=
  if hn : n+1 = d.n then d.separated (d.G.edgeSet (hn ▸ C)) L c a else 0

theorem split_eval {M : Type} [AddCommGroup M] [Module ℂ M]
    {k : ℕ} (A : Graph (n+1) (m+1)) (D : Finset (Fin (n+1))) (hd : D.Nonempty)
    (hg : A.Connected) (b : TestForm (n+1) (h+r) (t+s)) (hb : IsTestData b)
    (u : Fin k → Fin (m+1) × Fin (h+r)) (v : M) :
    let d : Graph.Defect.Diagram h t r s := ⟨n+1,m,k,D,hd,A,hg,b,hb,u⟩
    Graph.Defect.Series.eval (fun d => d.cutSum L c a) (Finsupp.single d v) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        Graph.Defect.Series.eval (atCut B L c a) (Finsupp.single d v) else 0 := by
  intro d
  simp only [Graph.Defect.Series.eval,Finsupp.lsum_single,LinearMap.smul_apply,
    LinearMap.id_apply,Graph.Defect.Diagram.cutSum,Graph.Defect.Diagram.cuts,
    Finset.sum_filter,Finset.sum_smul,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : (A.edgeSet B).Nonempty
  · by_cases hi : (A.induced B).Connected <;> simp [active,hg,hi,hB,d,atCut]
  · have hz : d.separated (A.edgeSet B) L c a = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro τ _
      apply Finset.sum_eq_zero
      exact fun e _ => (hB ⟨_,e.prop⟩).elim
    change (if (A.induced B).Connected then d.separated (A.edgeSet B) L c a else 0) • v = _
    simp [hz,active,hB]

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {k : ℕ} {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D : Finset (Fin (n+1))) (hd : D.Nonempty)
  (z : Fin k → ι) (v : Fin k → Fin (n+1)) (b : R)
  (A : Graph (n+1) m) (hg : A.Connected) (hk : 0 < k)

open Graph.Defect.Series in
theorem edgeWord_cuts (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    eval (fun d => d.cutSum L c a) (edgeWord φ D hd z v b A hg hk q l) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        eval (atCut B L c a) (edgeWord φ D hd z v b A hg hk q l) else 0 := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    simp only [edgeWord,map_sum]
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
    exact split_eval L c a A D hd hg _ (φ.remainder_test z j hk v l) q.get _

open Graph.Defect.Series

theorem polynomial_cuts (P : EdgeJets m (Fin k) (h+r)) :
    eval (fun d => d.cutSum L c a) (polynomial φ D hd z v b A hg hk P) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B A then
        eval (atCut B L c a) (polynomial φ D hd z v b A hg hk P) else 0 := by
  rw [← Finset.sum_filter]
  simp only [polynomial,map_sum,map_smul]
  rw [Finset.sum_comm (s := (Finset.univ.erase Finset.univ).filter (fun B => active B A))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edgeWord_cuts,← Finset.sum_filter,Finset.smul_sum]

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (X : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (r₀ : Fin (n+1) → R)

theorem term_cuts (p : Matching (JetWord.owner X)) :
    eval (fun d => d.cutSum L c a) (term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, if active B (graph p) ∧ 0 < (unused p).card then
        eval (atCut B L c a) (term D hd G ψ ℏ X u r₀ p) else 0 := by
  unfold term
  split
  · rename_i hp
    simp only [map_smul,hp.2,and_true]
    rw [polynomial_cuts,← Finset.sum_filter,Finset.smul_sum,Finset.sum_filter]
  · simp

def nestedCut (B : Finset (Fin (n+1))) :=
  ∑ i : Inside (JetWord.owner X) B, if firstActive B i then
    ∑ j : Next B i.val, if (graph j).Connected ∧ 0 < (unused j).card then
      eval (atCut B L c a) (term D hd G ψ ℏ X u r₀ (joined B i j)) else 0 else 0

theorem matching_cuts :
    eval (fun d => d.cutSum L c a) (∑ p, term D hd G ψ ℏ X u r₀ p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, nestedCut L c a D hd G ψ ℏ X u r₀ B := by
  rw [map_sum]
  simp_rw [term_cuts]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => joined_sum B (fun p =>
    eval (atCut B L c a) (term D hd G ψ ℏ X u r₀ p))

end HTProof.Pairing.Defect
end
