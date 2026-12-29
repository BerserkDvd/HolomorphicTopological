module

public import HTProof.Fields.ComposeJets
public import HTProof.Fields.MarkedVertex

/-!
# The quadratic identities for the contractions along one graph

Layer F, for statement D1 of `SPEC.md`, section 5. Let `G` be a graph with letters at its vertices.
For a set `C` of vertices the letters are contracted first along the induced graph on `C` and then
along the graph in which `C` is contracted to one vertex. Let both graphs be Laman graphs
(`pairBlock`). The sum over all such `C`, with the signs of the quadratic identities U7, is a sum of
total derivatives (`quadratic_jets`). It is not assumed that `G` satisfies the conditions of U7.
They hold if there is at least one such set `C`: for `τ(G) = 1` see `count_of_pair`, and for the
conditions on the induced graphs see `Graph.sparse_of_induced_contract`.

`quadratic_letters` is the same statement for the values in an algebra with derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {n m k H T : ℕ} {ι : Type} [Fintype ι]
variable (G : Graph (n+1) (m+1))

/-- The graph `G` is connected and has an edge with both ends in `C`, and the induced graph on `C`
and the graph in which `C` is contracted to a vertex are Laman graphs. -/
abbrev pairBlock (C : Finset (Fin (n+1))) (H T : ℕ) :=
  accepts G C H T (fun _ F => F.Laman H T)

/-- If there is a set `C` with `pairBlock G C H T`, the number `τ(G)` is one. -/
theorem count_of_pair {C : Finset (Fin (n+1))} (h : pairBlock G C H T) :
    G.tau H T Finset.univ = 1 := by
  obtain ⟨_,_,hi,ho⟩ := h
  have hs := G.tau_induced_univ C (H := H) (T := T)
  have he : expand C Finset.univ = Finset.univ := by ext; simp
  have ht := ho.1
  rw [G.tau_contract_of_mem C (Finset.mem_univ _), he, ← hs, hi.1] at ht
  omega

/-- For a connected graph with `τ(G) = 1` the sets `C` with `pairBlock G C H T` are the sets of the
quadratic identities U7. -/
theorem pairBlock_iff (hg : G.Connected) (ht : G.tau H T Finset.univ = 1)
    (C : Finset (Fin (n+1))) :
    pairBlock G C H T ↔ C ∈ G.maximalLamanSets H T := by
  rw [G.mem_maximalLamanSets_iff ht, G.mem_properLamanSets]
  constructor
  · rintro ⟨_,he,hi,ho⟩
    refine ⟨⟨?_,he,hi⟩,ho⟩
    rintro rfl
    have h := hi.1
    rw [tau_induced_univ, ht] at h
    contradiction
  · rintro ⟨⟨_,he,hi⟩,ho⟩
    exact ⟨hg,he,hi,ho⟩

/-- **The quadratic identities for polynomials in the derivatives of the letters.** The sum of the
two successive contractions over all sets `C`, with the signs of U7, is a sum of total
derivatives. -/
theorem quadratic_jets (r : ι → Fin (n+1)) (hd : 0 < H + T)
    (q : Fin k → Fin (m+1) × Fin H) (P : Jets ι H) :
    (∑ C, if pairBlock G C H T then
      G.insertionSign C (H+T) • twice r G C T q P else 0) ∈ totals ι H := by
  by_cases h : ∃ C, pairBlock G C H T
  · obtain ⟨B,hB⟩ := h
    have hg := hB.1
    have ht := count_of_pair G hB
    have hs := G.sparse_of_induced_contract B hd hB.2.2.1.2 hB.2.2.2.2
    have he : Finset.univ.filter (fun C => pairBlock G C H T) = G.maximalLamanSets H T := by
      ext C
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), pairBlock_iff G hg ht]
    rw [← Finset.sum_filter, he, mem_totals_iff]
    intro x hx
    rw [map_sum, ← mul_zero (eval x P), ← G.u7 hg hs hd ht (sources r x) q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨hi,ho⟩ := (G.mem_maximalLamanSets_iff ht).mp hC
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_twice r G C hg hd hi ho q P hx]
    ring
  · push Not at h
    simp [h]

variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

/-- The product of an element without derivatives and a total derivative is a total derivative. -/
theorem mul_constant_mem {w y : A} (hw : ∀ a, d.D a w = 0)
    (hy : y ∈ outputDerivatives d) : w * y ∈ outputDerivatives d := by
  suffices outputDerivatives d ≤ (outputDerivatives d).comap (LinearMap.mulLeft ℂ w) from this hy
  apply iSup_le
  intro a z hz
  obtain ⟨u,rfl⟩ := hz
  apply Submodule.mem_comap.mpr
  refine Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range (d.D a) from ⟨w*u,?_⟩)
  rw [d.leibniz, hw, zero_mul, zero_add]
  rfl

/-- The quadratic identities for the values in an algebra with derivatives. The constant factor `w`
can contain pairings and parameters. -/
theorem quadratic_letters (r : Fin k → Fin (n+1)) (L : Letters d k) (hd : 0 < H + T)
    {b : ℕ} (q : Fin b → Fin (m+1) × Fin H) (P : Jets (Fin k) H)
    (w : A) (hw : ∀ a, d.D a w = 0) :
    (∑ C, if pairBlock G C H T then
      G.insertionSign C (H+T) • (w * L.realize (twice r G C T q P)) else 0) ∈ outputDerivatives d := by
  have h := mul_constant_mem hw (L.realize_mem (quadratic_jets G r hd q P))
  rw [map_sum, Finset.mul_sum] at h
  convert h using 1
  refine Finset.sum_congr rfl fun C _ => ?_
  split <;> simp

end HTProof.Pairing
