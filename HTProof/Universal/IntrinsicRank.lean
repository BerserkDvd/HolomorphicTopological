module

public import HTProof.Universal.IntrinsicVanish

/-!
# Simultaneous rank with fewer normal Schwinger variables

Section 7, U3 and U8. Collapsing the defect vertices deletes exactly
the intrinsic edges. A prefix in any sector has N tangent edges and
K bulk edges. Both greedy forests use their own inherited order.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)

def clocks : Fin (G.edgeSet D)ᶜ.card ↪ Fin m :=
  ⟨fun i => G.outerEdge D i,Subtype.val_injective.comp (G.outerEdge D).injective⟩

def Prefix {b : ℕ} (j : Fin b ↪ Fin m)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin b)) (N K : ℕ) : Prop :=
  ∀ i, (σ.symm (j (τ i))).val < N ↔ i.val < K

def Rank {a p b : ℕ} (A : Graph (a+1) m) (B : Graph (p+1) b)
    (j : Fin b ↪ Fin m) (d c : ℕ) : Prop :=
  ∀ σ τ N K, 1 ≤ N → N ≤ m → K ≤ b → Prefix j σ τ N K →
    d*N + c*K + 1 ≤ d*rk (A.permEdges σ) N + c*rk (B.permEdges τ) K + N

variable (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin (G.edgeSet D)ᶜ.card))
  {N K : ℕ} (hf : Prefix (clocks D G) σ τ N K)

include hf in
theorem normal_span (W : Submodule ℂ (Dir D m h t r s → ℂ)) (i : Fin r ⊕ Fin s)
    (hw : ∀ j : Forest ((G.contract D).permEdges τ) K,
      dx D G h t r s (normal h t r s i) (clocks D G (τ j)) ∈ W)
    (e : Fin m) (he : e.val < N) : dx D G h t r s (normal h t r s i) (σ e) ∈ W := by
  let f := fun v => proj D m h t r s (posVec v (normal h t r s i))
  let x := Fin.lastCases (motive := fun _ : Fin (Dᶜ.card+1) => Dir D m h t r s → ℂ)
    0 (fun j => f (outerVertex D j))
  have hx (v : Fin n) : x (collapse D v) = f v := by
    by_cases hv : v ∈ D
    · rw [(collapse_last D _).mpr hv]
      simp [x,f,proj_normal D hv]
    · simp [x,collapse,hv]
  by_cases hd : σ e ∈ G.edgeSet D
  · obtain ⟨ha,hb⟩ := (G.mem_edgeSet _ _).mp hd
    rw [dx,map_sub,proj_normal D ha,proj_normal D hb,sub_zero]
    exact W.zero_mem
  let B := (G.contract D).permEdges τ
  have hv (j) : x (B.src j) - x (B.tgt j) =
      dx D G h t r s (normal h t r s i) (clocks D G (τ j)) := by
    change x (collapse D _) - x (collapse D _) = _
    rw [hx,hx,dx,map_sub]
    rfl
  obtain ⟨j,hj⟩ := (τ.trans (G.outerEdge D).toEquiv).surjective ⟨σ e,Finset.mem_compl.mpr hd⟩
  have heq : clocks D G (τ j) = σ e := congrArg Subtype.val hj
  rw [← heq,← hv]
  refine tree_span B x W K (fun a ha ha' => ?_) j
    ((hf j).mp (by rw [heq,σ.symm_apply_apply]; exact he))
  rw [hv]
  exact hw ⟨a,Finset.mem_filter.mpr ⟨ha,ha'⟩⟩

include hf in
theorem positions (h t r s : ℕ) (hN : N ≤ m) :
    ∃ W : Submodule ℂ (Dir D m h t r s → ℂ),
      (∀ e : Fin m, e.val < N → proj D m h t r s (timeVec (σ e)) ∈ W) ∧
      (∀ e : Fin m, e.val < N → ∀ i, dx D G h t r s i (σ e) ∈ W) ∧
      Module.finrank ℂ W ≤ (h+t) * rk (G.lift.permEdges σ) N +
        (r+s) * rk ((G.contract D).permEdges τ) K + N := by
  let P := proj D m h t r s
  let V := Dir D m h t r s → ℂ
  let f : (((Fin h ⊕ Fin t) × Forest (G.lift.permEdges σ) N) ⊕
      ((Fin r ⊕ Fin s) × Forest ((G.contract D).permEdges τ) K)) ⊕ ↥(headSet m N) → V :=
    Sum.elim (Sum.elim
      (fun i => dx D G h t r s (tangent h t r s i.1) (σ i.2))
      (fun i => dx D G h t r s (normal h t r s i.1) (clocks D G (τ i.2))))
      (fun i => P (timeVec (σ i)))
  let W := Submodule.span ℂ (Set.range f)
  refine ⟨W,fun e he => Submodule.subset_span ⟨.inr ⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,he⟩⟩,rfl⟩,?_,?_⟩
  · intro e he i
    rcases split_dir i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact tree_differential (tangential_rep D G) σ N W j
        (fun k => Submodule.subset_span ⟨.inl (.inl (j,k)),rfl⟩) e he
    · exact normal_span D G σ τ hf W j
        (fun k => Submodule.subset_span ⟨.inl (.inr (j,k)),rfl⟩) e he
  · refine (finrank_range_le_card (R := ℂ) f).trans (le_of_eq ?_)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,headSet,
      Fin.card_filter_val_lt,min_eq_right hN]
    rfl

include hf in
theorem prefix_count (hk : K ≤ (G.edgeSet D)ᶜ.card) :
    let L := (List.finRange m).filter fun i => (σ.symm i).val < N
    (L.filter fun e => e ∉ G.edgeSet D).length = K := by
  intro L
  have hl : L.Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  have he : (L.filter fun e => e ∉ G.edgeSet D).toFinset =
      (headSet (G.edgeSet D)ᶜ.card K).map (τ.toEmbedding.trans (clocks D G)) := by
    ext e
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
      Finset.mem_map,headSet,Finset.mem_filter,Finset.mem_univ,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨he,ho⟩
      obtain ⟨i,hi⟩ := (τ.trans (G.outerEdge D).toEquiv).surjective ⟨e,Finset.mem_compl.mpr (fun h => ho (List.mem_toFinset.mp h))⟩
      have hj : clocks D G (τ i) = e := congrArg Subtype.val hi
      exact ⟨i,(hf i).mp (hj.symm ▸ he),hj⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(hf i).mpr hi,fun h => Finset.mem_compl.mp (G.outerEdge D (τ i)).prop (List.mem_toFinset.mpr h)⟩
  rw [he,Finset.card_map,headSet,Fin.card_filter_val_lt,min_eq_right hk]

theorem rank {m : ℕ} {G : Graph n (m+1)} {q : X n (m+1) h t r s}
    (hq : On D q) (hp : ∀ e, 0 < q.2 e) {z : Fin (m+1) → Fin (h+r) → ℂ}
    (hn : product D G (G.edgeSet D) h t r s z q ≠ 0) :
    Rank G.lift (G.contract D) (clocks D G) (h+t) (r+s) := by
  intro σ τ N K hN hm hk hf
  obtain ⟨W,hw,hx,hd⟩ := positions D G σ τ hf h t r s hm
  have hlt : W ⊓ LinearMap.ker (radial D q) < W := by
    refine lt_of_le_of_ne inf_le_left fun he => ?_
    have ht0 : proj D (m+1) h t r s (timeVec (σ 0)) ∈ W ⊓ LinearMap.ker (radial D q) :=
      he.symm ▸ hw 0 hN
    have h0 : radial D q (proj D (m+1) h t r s (timeVec (σ 0))) = 0 := ht0.2
    rw [radial_proj hq,euler_timeVec] at h0
    exact (hp _).ne' (Complex.ofReal_eq_zero.mp (by simpa using h0))
  let L := (List.finRange (m+1)).filter fun i => (σ.symm i).val < N
  have hl : L.length = N := by
    have he : L.toFinset = (headSet (m+1) N).map σ.toEmbedding := by
      ext i
      simp [L,headSet]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),he,
      Finset.card_map,headSet,Fin.card_filter_val_lt,min_eq_right hm]
  have ha := dimension D G _ hp z hn (l := L) List.filter_sublist
    (W ⊓ LinearMap.ker (radial D q)) (by
      intro e he
      have he' : (σ.symm e).val < N := of_decide_eq_true (List.mem_filter.mp he).2
      have h1 := hw (σ.symm e) he'
      have h2 := hx (σ.symm e) he'
      rw [σ.apply_symm_apply] at h1 h2
      exact edge_in hq e (hp e) W h1 h2)
  change _ + (r+s) * (L.filter fun e => e ∉ G.edgeSet D).length ≤ _ at ha
  rw [hl,show (L.filter fun e => e ∉ G.edgeSet D).length = K from
    prefix_count D G σ τ hf hk] at ha
  exact lt_of_le_of_lt ha ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hd)

end HTProof.Graph.Defect.Intrinsic
end
