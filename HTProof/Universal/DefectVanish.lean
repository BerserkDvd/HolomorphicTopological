module

public import HTProof.Universal.DefectForm

/-!
# Products of propagators which vanish on the defect

Layer U, for statement U3 of `SPEC.md` with a defect (section 7). The bulk has the dimension
`d = h+r+t+s` and the defect the dimension `p = h+t`. Let `D` be the set of the vertices on the
defect. All edges are bulk edges. The restriction of a form to the defect is its restriction to the
configurations with the vertices `D` on the defect. Let `S` be a set of vertices such that the
induced graph `Γ[S]` has an edge.

* `tau`: the exponent `τ(Γ[S])` of section 7 of `SPEC.md`.
* `kernel_bound`, `rank_bound`: the one-forms of the propagators of `Γ[S]` are relative forms which
  are annihilated by the Euler vector field. If `k ≥ 1` vertices of `S` are on the defect, the
  restriction to the defect maps `(k-1) (r+s)` independent forms of this kind to zero. This gives an
  upper bound for the dimension of the span of the restricted one-forms.
* `vanish`: if `τ(Γ[S]) < 0`, the product of the propagators, restricted to the defect, is zero.
* `direct`, `pure`: it is also zero if a bulk edge joins two vertices on the defect, for example if
  there is an edge and all vertices are on the defect. Here the defect must be smaller than the
  bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open Complex
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (S : Finset (Fin n))

/-- The number of directions in which the vertex `v` can move: `h+t` for a vertex on the defect and
`h+r+t+s` for the others. -/
def width (h t r s : ℕ) (v : Fin n) := h+t + if v ∈ D then 0 else r+s

/-- The sum of the numbers `width` over the vertices in `S`: `h+t` for each of them, and `r+s` more
for each one in the bulk. -/
theorem width_sum :
    ∑ i ∈ S, width D h t r s i = (h+t)*S.card + (r+s)*(S \ D).card := by
  have he : S.filter (fun i => i ∉ D) = S \ D := by ext; simp
  have hc (i : Fin n) : (if i ∈ D then 0 else r+s) = if i ∉ D then r+s else 0 := by
    by_cases hi : i ∈ D <;> simp [hi]
  simp only [width,Finset.sum_add_distrib,hc,← Finset.sum_filter,
    he,Finset.sum_const,smul_eq_mul]
  ring

/-- The number `(k-1) (r+s)` of relative normal directions which are lost by the restriction to the
defect, if `k ≥ 1` vertices of `S` are on the defect. It is zero for `k = 0`. -/
def loss (r s : ℕ) := ((S ∩ D).card - 1) * (r+s)

/-- The exponent `τ(Γ[S])` of section 7 of `SPEC.md` for a graph with bulk edges only: the exponent
for the bulk minus `loss`. For `b` vertices in the bulk, `a ≥ 1` vertices on the defect and `x`
edges it is `d b + p a - (d-1) x - 1 - p`. -/
def tau (h t r s : ℕ) : ℤ :=
  G.tau (h+r) (t+s) S - loss D S r s

/-- The span of the differentials of the relative positions of the vertices in `S` and of the times
of the edges of `Γ[S]`, intersected with the kernel of the contraction with the Euler vector field
at the point `q`. -/
def relative (v₀ : Fin n) (q : X n m h t r s) : Submodule ℂ (J n m h t r s → ℂ) :=
  G.subspace S v₀ ⊓ LinearMap.ker (euler q)

private theorem card_le {K V : Type} [Fintype K] [DecidableEq K] [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (z : K → V) (ev : K → V →ₗ[ℂ] ℂ)
    (coord : ∀ i j, ev j (z i) = if j = i then 1 else 0) :
    Fintype.card K ≤ Module.finrank ℂ V := by
  have hz : LinearIndependent ℂ z := by
    refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
    have he := congrArg (ev j) hg
    simpa [map_sum,coord] using he
  exact hz.fintype_card_le_finrank

/-- The restriction to the configurations with the vertices `D` on the defect maps a subspace of
`relative` of dimension at least `loss` to zero. -/
theorem kernel_bound {v₀ : Fin n} (hv : v₀ ∈ S ∩ D) {q : X n m h t r s} (hq : On D q) :
    loss D S r s ≤ Module.finrank ℂ (LinearMap.ker
      ((proj D m h t r s).comp (relative G S v₀ q).subtype)) := by
  let W := relative G S v₀ q
  let P := (proj D m h t r s).comp W.subtype
  let B := (S ∩ D).erase v₀
  let K := ↥B × (Fin r ⊕ Fin s)
  have hm (i : K) : i.1.val ∈ S ∩ D := (Finset.mem_erase.mp i.1.prop).2
  have hv' := Finset.mem_inter.mp hv
  let z (i : K) : LinearMap.ker P :=
    ⟨⟨posVec i.1.val (normal h t r s i.2) - posVec v₀ (normal h t r s i.2),
      G.posVec_sub_mem S v₀ (Finset.mem_inter.mp (hm i)).1 hv'.1 _,
      by
        change euler q (posVec i.1.val (normal h t r s i.2) - posVec v₀ (normal h t r s i.2)) = 0
        rw [map_sub,euler_normal D hq (Finset.mem_inter.mp (hm i)).2,
          euler_normal D hq hv'.2,sub_self]⟩,
      by
        change proj D m h t r s (posVec i.1.val (normal h t r s i.2) -
          posVec v₀ (normal h t r s i.2)) = 0
        rw [map_sub,proj_normal D (Finset.mem_inter.mp (hm i)).2,proj_normal D hv'.2,sub_self]⟩
  let ev (j : K) : LinearMap.ker P →ₗ[ℂ] ℂ :=
    (LinearMap.proj (GraphDir.pos j.1.val (normal h t r s j.2))).comp
      (W.subtype.comp (LinearMap.ker P).subtype)
  have coord (i j : K) : ev j (z i) = if j = i then 1 else 0 := by
    have hn : j.1.val ≠ v₀ := (Finset.mem_erase.mp j.1.prop).1
    change (posVec i.1.val (normal h t r s i.2) - posVec v₀ (normal h t r s i.2) :
      J n m h t r s → ℂ) (GraphDir.pos j.1.val (normal h t r s j.2)) = _
    have h0 : GraphDir.pos (m := m) j.1.val (normal h t r s j.2) ≠
        GraphDir.pos v₀ (normal h t r s i.2) := by
      simp [GraphDir.pos,Sum.inlₗ,hn]
    rw [Pi.sub_apply,posVec,posVec,Pi.single_eq_of_ne h0,sub_zero]
    by_cases hij : j = i
    · rw [hij,Pi.single_eq_same,ite_eq_left rfl]
    · rw [ite_eq_right hij,Pi.single_eq_of_ne]
      intro he
      have eq : j.1.val = i.1.val ∧ normal h t r s j.2 = normal h t r s i.2 := by
        simpa only [GraphDir.pos,Sum.inlₗ,toLex_inj,Sum.inl.injEq,Prod.mk.injEq] using he
      exact hij (Prod.ext (Subtype.ext eq.1) ((normal h t r s).injective eq.2))
  have hcard : loss D S r s = Fintype.card K := by
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_coe,Finset.card_erase_of_mem hv]
    rfl
  exact hcard.trans_le (card_le z ev coord)

/-- **The rank of the restricted one-forms.** The one-forms of the propagators of `Γ[S]`, restricted
to the configurations with the vertices `D` on the defect, are in a space whose dimension plus
`loss` is less than `(|S|-1) d` plus the number of the edges of `Γ[S]`. -/
theorem rank_bound {q : X n m h t r s} (hq : On D q) (hk : 0 < (G.edgeList S).length)
    (hp : ∀ e ∈ G.edgeList S, 0 < q.2 e) :
    ∃ W : Submodule ℂ (Dir D m h t r s → ℂ),
      (∀ e ∈ G.edgeList S, ∀ v ∈ vecsAlong (frame D m h t r s) (G.edgeMap e) q, v ∈ W) ∧
      Module.finrank ℂ W + loss D S r s <
        (S.card - 1) * ((h+r)+(t+s)) + (G.edgeList S).length := by
  obtain ⟨v₀,hv,hvD⟩ : ∃ v₀ ∈ S, (S ∩ D).Nonempty → v₀ ∈ S ∩ D := by
    by_cases he : (S ∩ D).Nonempty
    · obtain ⟨v,hv⟩ := he
      exact ⟨v,(Finset.mem_inter.mp hv).1,fun _ => hv⟩
    · obtain ⟨e,he'⟩ := List.exists_mem_of_length_pos hk
      exact ⟨G.src e,((G.mem_edgeList S e).mp he').1,fun h => (he h).elim⟩
  let W := relative G S v₀ q
  let P := (proj D m h t r s).comp W.subtype
  obtain ⟨hw,_,hd⟩ := G.euler_subspace_at S hv hk q hp
  refine ⟨LinearMap.range P,?_,?_⟩
  · intro e he v hmem
    rw [vecs] at hmem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hmem
    exact ⟨⟨u,hw e he u hu⟩,rfl⟩
  · have hb : loss D S r s ≤ Module.finrank ℂ (LinearMap.ker P) := by
      by_cases he : (S ∩ D).Nonempty
      · exact kernel_bound D G S (hvD he) hq
      · simp [loss,Finset.not_nonempty_iff_eq_empty.mp he]
    exact lt_of_le_of_lt (Nat.add_le_add_left hb _)
      ((P.finrank_range_add_finrank_ker).trans_lt hd)

/-- **U3 for graphs with vertices on a defect.** If `Γ[S]` has an edge and `τ(Γ[S]) < 0`, the
product of all propagators, restricted to the configurations with the vertices `D` on the defect, is
zero at positive times and for all shifts. -/
theorem vanish {q : X n m h t r s} (hq : On D q) (hk : 0 < (G.edgeList S).length)
    (hp : ∀ e, 0 < q.2 e) (ht : tau D G S h t r s < 0) (z : Fin m → Fin (h+r) → ℂ) :
    product D G h t r s z q = 0 := by
  obtain ⟨W,hw,hd⟩ := rank_bound D G S hq hk (fun e _ => hp e)
  rw [product,List.ofFn_eq_map]
  refine prod_propagatorAlong_eq_zero _ (fun e => G.edgeMap e) z (l' := G.edgeList S)
    List.filter_sublist (fun e _ => hp e) W hw ?_
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hk
  have hs : 1 ≤ S.card := Finset.card_pos.mpr ⟨G.src e,((G.mem_edgeList S e).mp he).1⟩
  rw [tau,Graph.tau] at ht
  zify [hs] at hd ⊢
  push_cast at ht
  nlinarith


/-- **A bulk edge between two vertices on the defect** makes the product of the propagators zero, at
positive times and for all shifts, if the defect is smaller than the bulk. So all derivatives in the
shifts are zero too. -/
theorem direct {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e)
    (hc : 0 < r+s) (e : Fin m) (hu : G.src e ∈ D) (hv : G.tgt e ∈ D)
    (z : Fin m → Fin (h+r) → ℂ) : product D G h t r s z q = 0 := by
  let A : Finset (Fin n) := {G.src e,G.tgt e}
  have ha : A.card = 2 := Finset.card_pair (G.src_ne_tgt e)
  have hi : A ∩ D = A := Finset.inter_eq_left.mpr (by
    intro v hv'
    rcases Finset.mem_insert.mp hv' with rfl | h'
    · exact hu
    · exact (Finset.mem_singleton.mp h').symm ▸ hv)
  have he : e ∈ G.edgeList A := by simp [mem_edgeList,A]
  have hk : 0 < (G.edgeList A).length := List.length_pos_of_mem he
  apply vanish D G A hq hk hp _ z
  rw [tau,Graph.tau,loss,hi,ha]
  norm_num
  have hk' : 1 ≤ ((G.edgeList A).length : ℤ) := by exact_mod_cast hk
  nlinarith [mul_nonneg (show 0 ≤ (h : ℤ)+r+(t+s)-1 by omega)
    (sub_nonneg.mpr hk')]

/-- The product of the propagators of the bulk is zero if all vertices are on the defect, there is
an edge, and the defect is smaller than the bulk. -/
theorem pure {q : X n m h t r s} (hq : On Finset.univ q) (hp : ∀ e, 0 < q.2 e)
    (hc : 0 < r+s) (hm : 0 < m) (z : Fin m → Fin (h+r) → ℂ) :
    product Finset.univ G h t r s z q = 0 :=
  direct _ G hq hp hc ⟨0,hm⟩ (Finset.mem_univ _) (Finset.mem_univ _) z

end HTProof.Graph.Defect
end
