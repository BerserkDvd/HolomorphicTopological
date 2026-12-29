module

public import HTProof.Universal.DefectJointLimit
public import HTProof.Universal.IntrinsicRank
public import HTProof.Universal.IntrinsicSector

/-!
# Orders of the times of all edges and of the bulk edges

Layer U, for statements U6 and U8 of `SPEC.md` with a defect (section 7).

The bounds for the integrals over the positions are proved in each region where the Schwinger times
increase in an order `σ` of the edges. The bulk edges are a subset of the edges, given by an
embedding `j`. The order `σ` induces an order `order j σ` of the bulk edges, and `sub j σ` gives the
places of the bulk edges in the order `σ`.

* `majorized`: let a function of the times be, for every order `σ`, the product of a function with
  the bound `Estimate` for a graph `A` with all edges and a function of the times of the bulk edges
  with this bound for a graph `B`. If the two sets of time differentials are disjoint and the
  inequality `Rank` holds, then the function has the bound `Majorized` on the unit cube: its
  absolute value times the product of all times is at most a constant times the square root of each
  time.
* `pair`: this applies to the products of coefficients of two forms in the times which have the
  bounds in every order (`Controlled`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {m b n p d c : ℕ} (j : Fin b ↪ Fin m) (σ : Equiv.Perm (Fin m))

/-- The order of the edges in the subset `j` which is induced by the order `σ` of all edges. -/
def order : Equiv.Perm (Fin b) := Tuple.sort (σ.symm ∘ j)

/-- The place, in the order `σ` of all edges, of the `i`-th edge of the subset `j` in the induced
order. -/
def sub : Fin b ↪ Fin m :=
  ((order j σ).toEmbedding.trans j).trans σ.symm.toEmbedding

/-- The places of the edges of the subset increase in the induced order. -/
theorem sub_mono : Monotone (sub j σ) :=
  Tuple.monotone_sort (σ.symm ∘ j)

/-- The times of the edges of the subset, from the times `u` listed in the order `σ`. -/
theorem restrict_time (u : Times m) :
    u ∘ sub j σ ∘ (order j σ).symm = u ∘ σ.symm ∘ j := by
  funext i
  simp [sub]

/-- Disjoint sets of time differentials remain disjoint if the edges are renamed by the orders `σ`
and `order j σ`. -/
theorem disjoint {K : Finset (Fin m)} {U : Finset (Fin b)} (hd : Disjoint K (U.map j)) :
    Disjoint (K.map σ.symm.toEmbedding)
      ((U.map (order j σ).symm.toEmbedding).map (sub j σ)) := by
  rw [Finset.map_map,show (order j σ).symm.toEmbedding.trans (sub j σ) =
    j.trans σ.symm.toEmbedding by ext i; simp [sub],← Finset.map_map]
  simpa using hd

variable {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {K : Finset (Fin (m+1))} {U : Finset (Fin (b+1))}
  {j : Fin (b+1) ↪ Fin (m+1)} (hr : Rank A B j d c) (hd : Disjoint K (U.map j))

/-- A function of the times which is continuous at positive times, and which in every order of the
times has the bound with the square root of the smallest time, has the bound `Majorized`. -/
theorem sorted_bound (F : Times (m+1) → ℂ)
    (hc : ∀ u : Times (m+1), (∀ i, 0 < u i) → ContinuousAt F u)
    (hs : ∀ σ : Equiv.Perm (Fin (m+1)), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Times (m+1),
      (∀ i, 0 < u i) → Monotone u → u (Fin.last m) ≤ 1 →
      ‖F (u ∘ σ.symm)‖ * ∏ i, u i ≤ C * Real.sqrt (u 0)) :
    Majorized F := by
  choose C h0 h using hs
  refine ⟨hc,∑ σ, C σ,Finset.sum_nonneg fun σ _ => h0 σ,fun t ht i => ?_⟩
  let σ := Tuple.sort t
  have hm : Monotone (t ∘ σ) := Tuple.monotone_sort t
  have hh := h σ (t ∘ σ) (fun e => (ht _ (Set.mem_univ _)).1) hm (ht _ (Set.mem_univ _)).2
  have hx : t ∘ σ ∘ σ.symm = t := by funext e; simp
  rw [Function.comp_assoc,hx,show (∏ i, (t ∘ σ) i) = ∏ i, t i from Equiv.prod_comp σ t] at hh
  have hi : (t ∘ σ) 0 ≤ t i := by
    simpa using hm (show (0 : Fin (m+1)) ≤ σ.symm i from Fin.zero_le _)
  exact hh.trans (mul_le_mul (Finset.single_le_sum (f := C) (fun k _ => h0 k) (Finset.mem_univ σ))
    (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => h0 k))

include hr hd in
/-- **From the bounds in every order to the unit cube.** If the function `F` is in every order the
product of a function with the bound of `A` and a function with the bound of `B`, for disjoint sets
of time differentials, and if `Rank` holds, then `F` has the bound `Majorized`. -/
theorem majorized (F : Times (m+1) → ℂ)
    (hc : ∀ u : Times (m+1), (∀ i, 0 < u i) → ContinuousAt F u)
    (hs : ∀ σ : Equiv.Perm (Fin (m+1)),
      ∃ f : Times (m+1) → ℂ, ∃ g : Times (b+1) → ℂ,
        Estimate (A.permEdges σ) (K.map σ.symm.toEmbedding) d f ∧
        Estimate (B.permEdges (order j σ)) (U.map (order j σ).symm.toEmbedding) c g ∧
        ∀ u, (∀ i, 0 < u i) → f u * g (u ∘ sub j σ) = F (u ∘ σ.symm)) :
    Majorized F := by
  refine sorted_bound F hc fun σ => ?_
  obtain ⟨f,g,hf,hg,he⟩ := hs σ
  obtain ⟨C,hC,h⟩ := sector (sub j σ) (sub_mono j σ) hf hg (disjoint j σ hd)
    (fun N M hn hm hM hsub => hr σ (order j σ) N M hn hm hM hsub)
  exact ⟨C,hC,fun u hu hm hl => by rw [← he u hu]; exact h u hu hm hl⟩

open Grassmann
include hr hd in
/-- The product of a coefficient of a form in the times of all edges and a coefficient of a form in
the times of the bulk edges has the bound `Majorized`, if both forms have the bounds in every order,
the sets of time differentials are disjoint and `Rank` holds. -/
theorem pair {F : TimeForm (m+1)} {G : TimeForm (b+1)}
    (hf : Controlled A d F) (hg : Controlled B c G) :
    Majorized (fun u => coeff K (F u) * coeff U (G (u ∘ j))) := by
  refine majorized hr hd _ (fun u hu => (hf.1 K u hu).mul
    ((hg.1 U (u ∘ j) (fun i => hu _)).comp (x := u) (f := fun v => v ∘ j) (continuous_pi fun i => continuous_apply (j i)).continuousAt))
    fun σ => ⟨_,_,hf.2 σ _,hg.2 (order j σ) _,?_⟩
  intro u _
  simp only [Function.comp_assoc,restrict_time]
  have hm {l : ℕ} (τ : Equiv.Perm (Fin l)) (I : Finset (Fin l)) :
      (I.map τ.symm.toEmbedding).map τ.toEmbedding = I := by ext; simp
  rw [hm,hm]

end HTProof.Graph.Defect.Intrinsic
end
