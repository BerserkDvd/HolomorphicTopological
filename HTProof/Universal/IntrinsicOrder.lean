module

public import HTProof.Universal.IntrinsicSector
public import HTProof.Universal.DefectJointLimit

/-!
# Comparing the orders of the full and restricted times

Section 7, U6 and U8. Sort the full set once, then read the induced
order on the bulk clocks. This also works when times coincide.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {m b n p d c : ℕ} (j : Fin b ↪ Fin m) (σ : Equiv.Perm (Fin m))

def order : Equiv.Perm (Fin b) := Tuple.sort (σ.symm ∘ j)

def sub : Fin b ↪ Fin m :=
  ((order j σ).toEmbedding.trans j).trans σ.symm.toEmbedding

theorem sub_mono : Monotone (sub j σ) :=
  Tuple.monotone_sort (σ.symm ∘ j)

theorem restrict_time (u : Times m) :
    u ∘ sub j σ ∘ (order j σ).symm = u ∘ σ.symm ∘ j := by
  funext i
  simp [sub]

theorem disjoint {K : Finset (Fin m)} {U : Finset (Fin b)} (hd : Disjoint K (U.map j)) :
    Disjoint (K.map σ.symm.toEmbedding)
      ((U.map (order j σ).symm.toEmbedding).map (sub j σ)) := by
  rw [Finset.map_map,show (order j σ).symm.toEmbedding.trans (sub j σ) =
    j.trans σ.symm.toEmbedding by ext i; simp [sub],← Finset.map_map]
  simpa using hd

variable {A : Graph (n+1) (m+1)} {B : Graph (p+1) (b+1)}
  {K : Finset (Fin (m+1))} {U : Finset (Fin (b+1))}
  {j : Fin (b+1) ↪ Fin (m+1)} (hr : Rank A B j d c) (hd : Disjoint K (U.map j))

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
