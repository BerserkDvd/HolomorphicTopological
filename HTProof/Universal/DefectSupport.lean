module

public import HTProof.Universal.DefectRank

/-!
# Power counting for graphs whose product of propagators is not zero

Layer U, for statements U3, U6 and U8 of `SPEC.md` with a defect (section 7). Consider a graph
without defect edges. The product of its propagators, restricted to the configurations with the
vertices `D` on the defect, can vanish identically. If it does not (`Survives`), the graph has the
following properties.

* `Survives.off`: if the defect is smaller than the bulk, no edge joins two vertices on the defect.
* `Survives.sparse`: `τ(Γ[S]) ≥ 0` for every set `S` of vertices such that `Γ[S]` has an edge.
* `Survives.box_rank`, `Survives.plane_rank`: if no edge joins two vertices on the defect, then for
  every order of the edges and every `N ≥ 1` the ranks of the first `N` edges satisfy the inequality
  `Rank`. These edges need not form a connected graph.

Hence for a connected graph with a vertex on a defect which is smaller than the bulk either the
product of the propagators is zero, or the integrals converge: `positive` is the statement for test
forms which are products of a tangential and a normal form, and `projective` the one for the plane
waves of U6.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical

variable {n m p b h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {A : Graph (p+1) m} {B : Graph (b+1) m}

/-- The edges with a number less than `N` which belong to the greedy spanning tree of `A`. -/
abbrev Forest (A : Graph (p+1) m) (N : ℕ) := ↥(A.tree.filter fun i => i.val < N)

/-- Let `W` be a subspace which contains the differentials of the relative positions, in a given
direction, of the edges in `Forest`, for the order `σ` of the edges. Then `W` contains those of all
of the first `N` edges. -/
theorem tree_differential {ι : Type} {u : ι ↪ (Fin (h+r) ⊕ₗ Fin (t+s))}
    (hr : Represents D G h t r s A u) (σ : Equiv.Perm (Fin m)) (N : ℕ)
    (W : Submodule ℂ (Dir D m h t r s → ℂ)) (i : ι)
    (hw : ∀ j : Forest (A.permEdges σ) N, dx D G h t r s (u i) (σ j) ∈ W)
    (e : Fin m) (he : e.val < N) : dx D G h t r s (u i) (σ e) ∈ W := by
  obtain ⟨x,hx⟩ := hr i
  rw [hx]
  refine tree_span (A.permEdges σ) x W N (fun j hj hj' => ?_) e he
  rw [← show dx D G h t r s (u i) (σ j) = x ((A.permEdges σ).src j) -
      x ((A.permEdges σ).tgt j) from hx (σ j)]
  exact hw ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩

/-- **The span of the differentials of the first `N` edges**, of their times and their relative
positions, has at most the dimension `(h+t) rk_A(N) + (r+s) rk_B(N) + N`. The graphs `A` and `B`
represent the differentials along the defect and normal to it. -/
theorem positions (ht : Represents D G h t r s A (tangent h t r s))
    (hn : Represents D G h t r s B (normal h t r s)) (σ : Equiv.Perm (Fin m))
    (N : ℕ) (hN : N ≤ m) :
    ∃ W : Submodule ℂ (Dir D m h t r s → ℂ),
      (∀ e : Fin m, e.val < N → proj D m h t r s (timeVec (σ e)) ∈ W) ∧
      (∀ e : Fin m, e.val < N → ∀ i, dx D G h t r s i (σ e) ∈ W) ∧
      Module.finrank ℂ W ≤ (h+t) * rk (A.permEdges σ) N + (r+s) * rk (B.permEdges σ) N + N := by
  let P := proj D m h t r s
  let V := Dir D m h t r s → ℂ
  let f : (((Fin h ⊕ Fin t) × Forest (A.permEdges σ) N) ⊕
      ((Fin r ⊕ Fin s) × Forest (B.permEdges σ) N)) ⊕ ↥(headSet m N) → V :=
    Sum.elim (Sum.elim
      (fun i => dx D G h t r s (tangent h t r s i.1) (σ i.2))
      (fun i => dx D G h t r s (normal h t r s i.1) (σ i.2)))
      (fun i => P (timeVec (σ i)))
  let W := Submodule.span ℂ (Set.range f)
  refine ⟨W,fun e he => Submodule.subset_span ⟨.inr ⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,he⟩⟩,rfl⟩,?_,?_⟩
  · intro e he i
    rcases split_dir i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact tree_differential ht σ N W j
        (fun k => Submodule.subset_span ⟨.inl (.inl (j,k)),rfl⟩) e he
    · exact tree_differential hn σ N W j
        (fun k => Submodule.subset_span ⟨.inl (.inr (j,k)),rfl⟩) e he
  · refine (finrank_range_le_card (R := ℂ) f).trans (le_of_eq ?_)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,headSet,
      Fin.card_filter_val_lt,min_eq_right hN]
    rfl

/-- Let `W` contain the differentials of the time and of the relative position of an edge, whose
time is positive. Then the one-forms of its propagator, restricted to the configurations with the
vertices `D` on the defect, are in `W` and are annihilated by the Euler vector field. -/
theorem edge_in {q : X n m h t r s} (hq : On D q) (e : Fin m) (hp : 0 < q.2 e)
    (W : Submodule ℂ (Dir D m h t r s → ℂ))
    (he : proj D m h t r s (timeVec e) ∈ W)
    (hx : ∀ i, dx D G h t r s i e ∈ W)
    (v : Dir D m h t r s → ℂ) (hv : v ∈ vecsAlong (frame D m h t r s) (G.edgeMap e) q) :
    v ∈ W ⊓ LinearMap.ker (radial D q) := by
  rw [vecs] at hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [Submodule.mem_inf,LinearMap.mem_ker,radial_proj hq]
  simp only [vecsAlong,List.mem_append,List.mem_ofFn] at hu
  rcases hu with ⟨a,rfl⟩|⟨b,rfl⟩
  · refine ⟨?_,G.euler_symVec_yD e a hp⟩
    rw [G.symVec_yD,map_add,map_smul,map_smul,map_smul]
    exact W.add_mem (W.smul_mem _ (W.smul_mem _ he)) (W.smul_mem _ (hx _))
  · refine ⟨?_,G.euler_symVec_sD e b hp⟩
    rw [G.symVec_sD,map_add,map_smul,map_smul,map_smul]
    exact W.add_mem (W.smul_mem _ (W.smul_mem _ he)) (W.smul_mem _ (hx _))

/-- **The inequality `Rank`.** If the product of the propagators is not zero at one point, then for
every order of the edges and every `N ≥ 1` one has
`(h+t+r+s) N + 1 ≤ (h+t) rk_A(N) + (r+s) rk_B(N) + N`. -/
theorem forced {G : Graph n (m+1)} {A : Graph (p+1) (m+1)} {B : Graph (b+1) (m+1)}
    (ht : Represents D G h t r s A (tangent h t r s))
    (hn : Represents D G h t r s B (normal h t r s))
    {q : X n (m+1) h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e)
    {z : Fin (m+1) → Fin (h+r) → ℂ} (hz : product D G h t r s z q ≠ 0) :
    Rank A B (h+t) (r+s) := by
  intro σ N hN hm
  obtain ⟨W,hw,hx,hd⟩ := positions ht hn σ N hm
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
  by_contra! hbad
  apply hz
  rw [product,List.ofFn_eq_map]
  refine prod_propagatorAlong_eq_zero _ (fun e => G.edgeMap e) z (l' := L)
    List.filter_sublist (fun e _ => hp e) (W ⊓ LinearMap.ker (radial D q)) ?_ ?_
  · intro e he
    have he' : (σ.symm e).val < N := of_decide_eq_true (List.mem_filter.mp he).2
    have h1 := hw (σ.symm e) he'
    have h2 := hx (σ.symm e) he'
    rw [σ.apply_symm_apply] at h1 h2
    exact edge_in hq e (hp e) W h1 h2
  · rw [hl,show h+r+(t+s) = h+t+(r+s) by omega]
    exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hd.trans (by omega))

/-- The product of the propagators of the graph is not zero for some positions with the vertices `D`
on the defect, some positive times and some shifts. -/
def Survives (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ) : Prop :=
  ∃ q : X n m h t r s, On D q ∧ (∀ e, 0 < q.2 e) ∧
    ∃ z : Fin m → Fin (h+r) → ℂ, product D G h t r s z q ≠ 0

/-- If the product of the propagators is not zero and the defect is smaller than the bulk, no edge
joins two vertices on the defect. -/
theorem Survives.off (hv : Survives D G h t r s) (hc : 0 < r+s) : Off D G := by
  obtain ⟨q,hq,hp,z,hz⟩ := hv
  exact fun e he => hz (direct D G hq hp hc e he.1 he.2 z)

/-- If the product of the propagators is not zero, then `τ(Γ[S]) ≥ 0` for every set `S` of vertices
such that `Γ[S]` has an edge. -/
theorem Survives.sparse (hv : Survives D G h t r s) (S : Finset (Fin n))
    (hs : 0 < (G.edgeList S).length) : 0 ≤ tau D G S h t r s := by
  obtain ⟨q,hq,hp,z,hz⟩ := hv
  exact le_of_not_gt fun ht => hz (vanish D G S hq hs hp ht z)

/-- The inequality `Rank` for test forms, for which all vertices move: for the graph along the
defect and the graph `pinned` in the normal directions, in which the vertices on the defect are
identified. -/
theorem Survives.box_rank {G : Graph n (m+1)}
    (hv : Survives D G h t r s) (ho : Off D G) :
    Rank G.lift (pinned D G ho) (h+t) (r+s) := by
  obtain ⟨q,hq,hp,z,hz⟩ := hv
  exact forced (tangential_rep D G) (normal_rep ho) hq hp hz

/-- The inequality `Rank` for plane waves, for which the last vertex is at position zero. -/
theorem Survives.plane_rank {G : Graph (n+1) (m+1)} {D : Finset (Fin (n+1))}
    (hv : Survives D G h t r s) (ho : Off D G) :
    Rank G (pinned D G ho) (h+t) (r+s) := by
  obtain ⟨q,hq,hp,z,hz⟩ := hv
  refine forced ?_ (normal_rep ho) hq hp hz
  intro i
  refine ⟨fun v => proj D (m+1) h t r s (posVec v (tangent h t r s i)),fun e => ?_⟩
  rw [dx,map_sub]

open Grassmann MeasureTheory Filter Topology

/-- **Convergence for a connected graph with a vertex on the defect**, for test forms which are
products of a tangential and a normal form. Either the product of the propagators is zero, or the
integral over the times in `(0,L]` converges absolutely, is the limit of the integrals over `[ε,L]`
for `ε → 0`, and tends to zero for `L → 0`. -/
theorem positive {G : Graph n (m+1)} (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (h t : ℕ) :
    (∀ q : X n (m+1) h t r s, On D q → (∀ e, 0 < q.2 e) →
      ∀ z, product D G h t r s z q = 0) ∨
    ∃ ho : Off D G, ∀ {k l : ℕ} {a : Form (Fin n → Space h t) (PosDir n h t)}
      {b : Form (Fin Dᶜ.card → Space r s) (PosDir Dᶜ.card r s)},
      IsTestData a → (∀ I, Enveloped 1 (Form.coeff I b)) →
      ∀ (q : Fin k → Fin (m+1) × Fin h) (u : Fin l → Fin (m+1) × Fin r),
      (∀ L : ℝ, 0 < L →
        IntegrableOn (component ho q u a b Finset.univ) (cube (m+1) L) volume ∧
        Tendsto (fun ε : ℝ => ∫ x in Set.Icc (fun _ => ε) (fun _ => L),
          component ho q u a b Finset.univ x) (𝓝[>] 0) (𝓝 (amplitude ho q u a b L))) ∧
      Tendsto (amplitude ho q u a b) (𝓝[>] 0) (𝓝 0) := by
  by_cases hv : Survives D G h t r s
  · let ho := hv.off hc
    have hr := hv.box_rank ho
    exact .inr ⟨ho,fun {_ _ _ _} ha hb q u =>
      ⟨fun _ hL => ⟨absolute ho hg hd hr ha hb q u _ hL,
        u8a ho hg hd hr ha hb q u hL⟩,u8b ho hg hd hr ha hb q u⟩⟩
  · exact .inl fun q hq hp z => by_contra fun h => hv ⟨q,hq,hp,z,h⟩

/-- **U6 for a connected graph with a vertex on the defect** and plane waves: either the product of
the propagators is zero, or the integrals over the faces `t_e = 1` of the unit cube of the times
converge absolutely. -/
theorem projective {G : Graph (n+1) (m+1)} {D : Finset (Fin (n+1))}
    (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) (h t : ℕ) :
    (∀ q : X (n+1) (m+1) h t r s, On D q → (∀ e, 0 < q.2 e) →
      ∀ z, product D G h t r s z q = 0) ∨
    ∃ ho : Off D G, ∀ {k l : ℕ} (lam : Fin n → Fin h → ℂ)
      (mu : Fin Dᶜ.card → Fin r → ℂ) (z : Fin (m+1) → Fin h → ℂ)
      (w : Fin (m+1) → Fin r → ℂ) (q : Fin k → Fin (m+1) × Fin h)
      (u : Fin l → Fin (m+1) × Fin r) (e : Fin (m+1)),
      IntegrableOn (density ho lam mu z w q u t s e) (timeCube m) volume := by
  by_cases hv : Survives D G h t r s
  · let ho := hv.off hc
    exact .inr ⟨ho,fun {_ _} => u6 ho hg hd (hv.plane_rank ho)⟩
  · exact .inl fun q hq hp z => by_contra fun h => hv ⟨q,hq,hp,z,h⟩

end HTProof.Graph.Defect
end
