module

public import HTProof.Universal.GraphPlaneLimit
public import HTProof.Universal.GraphCollisionWords
public import HTProof.Universal.GraphSplitSlots

/-!
# Factorization on one open face

Layer U, statement U7. Preserve the edge order on each
piece. The limit is a product at the effective inner momentum, with
the sign from the slot shuffle and the Berezin integral. The words
on the two pieces only need to partition the original labels with
multiplicity.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n M s r a b H T k : ℕ} {G : Graph (n + 1) M} (S : G.Split s r a b)
  {u : Fin a → ℝ} {τ : Fin b → ℝ}
  {B : Fin a → Fin s → ℂ} {D : Fin b → Fin r → ℂ}

theorem currentProduct_merge (E : Finset (Slot M H T))
    (J : Fin a → Fin H → ℂ) (P : Fin b → Fin H → ℂ) :
    currentProduct E (S.mergeT J P) =
      currentProduct (S.inR E) J * currentProduct (S.outR E) P := by
  have hin : S.inR (holPart E) = holPart (S.inR E) := by
    ext i
    simp [holPart, mem_inR_iff]
  have hout : S.outR (holPart E) = holPart (S.outR E) := by
    ext i
    simp [holPart, mem_outR_iff]
  unfold currentProduct
  rw [S.prod_split, hin, hout]
  simp only [mergeT_ein, mergeT_eout]

def PartitionsWord (q : Fin k → Fin M × Fin H)
    (l : List (Fin a × Fin H)) (w : List (Fin b × Fin H)) : Prop :=
  ∀ x : Fin M × Fin H → ℂ,
    (l.map (fun i => x (S.ein i.1, i.2))).prod *
    (w.map (fun i => x (S.eout i.1, i.2))).prod = ∏ j, x (q j)

variable {q : Fin k → Fin M × Fin H} {l : List (Fin a × Fin H)} {w : List (Fin b × Fin H)}

theorem shiftWeight_merge (z : Fin M → Fin H → ℂ) (hq : S.PartitionsWord q l w)
    (J : Fin a → Fin H → ℂ) (P : Fin b → Fin H → ℂ) :
    shiftWeight z q (S.mergeT J P) =
      shiftWeight (z ∘ S.ein) l.get J * shiftWeight (z ∘ S.eout) w.get P := by
  have hp {A : Type} (v : List A) (x : A → ℂ) :
      (v.map x).prod = ∏ j, x (v.get j) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have h := hq (fun i => -S.mergeT J P i.1 i.2)
  rw [hp, hp] at h
  unfold shiftWeight
  rw [← h, ← S.edge.symm.sum_comp, Fintype.sum_sum_type, neg_add, Complex.exp_add]
  simp only [ein, eout, mergeT, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]
  ac_rfl

theorem planeLimit_factor (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    (T : ℕ) (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ)
    (z : Fin M → Fin H → ℂ) (hq : S.PartitionsWord q l w) :
    S.planeLimit T K lam z q u τ B D =
      (-1 : ℂ) ^ S.slotInv H T * S.koszul H T K *
      (Grassmann.coeff (S.inK K)
        (S.inner.omegaD T (S.effectiveMomentum D lam) (z ∘ S.ein) l.get u) *
       Grassmann.coeff (S.outK K)
        (S.outer.omegaD T (lam ∘ S.vout) (z ∘ S.eout) w.get τ)) := by
  rw [S.inner.coeff_omegaD_response hin _ _ _ _ hu hB,
    S.outer.coeff_omegaD_response hout _ _ _ _ hτ hD, planeLimit, splitCurrent,
    S.shiftWeight_merge z hq, ← Equiv.sum_comp (S.slotPair H T).symm, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun A _ => ?_
  rw [S.blowConst_zero hi ho, S.slotWeight_merge, S.currentProduct_merge,
    S.inR_realPart, S.outR_realPart, S.inR_pair, S.outR_pair]
  ring

/-- Factorization at fixed positive inner and exterior times, in all
degrees of the time form and with arbitrary shift words. -/
theorem tendsto_omegaD_factor (hg : G.Connected)
    (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j) (hD : S.outer.IsResponse τ D)
    (T : ℕ) (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ)
    (z : Fin M → Fin H → ℂ) (hq : S.PartitionsWord q l w) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ (S.inK K).card * Grassmann.coeff K
      (G.omegaD T lam z q (S.mergeT (L • u) τ))) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ S.slotInv H T * S.koszul H T K *
        (Grassmann.coeff (S.inK K)
          (S.inner.omegaD T (S.effectiveMomentum D lam) (z ∘ S.ein) l.get u) *
         Grassmann.coeff (S.outK K)
          (S.outer.omegaD T (lam ∘ S.vout) (z ∘ S.eout) w.get τ)))) := by
  obtain ⟨B,hB⟩ := S.inner.exists_response hin hu
  rw [← S.planeLimit_factor hin hout hi ho hu hτ hB hD T K lam z hq]
  exact S.tendsto_coeff_omegaD hg hin hout hu hτ hB hD T K lam z q

theorem tendsto_omega_factor (hg : G.Connected)
    (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hi : StrictMono S.ein) (ho : StrictMono S.eout)
    (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j) (hD : S.outer.IsResponse τ D)
    (T : ℕ) (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ) (z : Fin M → Fin H → ℂ) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ (S.inK K).card * Grassmann.coeff K
      (G.omega T lam z (S.mergeT (L • u) τ))) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ S.slotInv H T * S.koszul H T K *
        (Grassmann.coeff (S.inK K)
          (S.inner.omega T (S.effectiveMomentum D lam) (z ∘ S.ein) u) *
         Grassmann.coeff (S.outK K)
          (S.outer.omega T (lam ∘ S.vout) (z ∘ S.eout) τ)))) := by
  have hq : S.PartitionsWord (Fin.elim0 : Fin 0 → Fin M × Fin H) [] [] := by
    intro x
    simp
  simpa only [List.length_nil, omegaD_nil] using
    S.tendsto_omegaD_factor hg hin hout hi ho hu hτ hD T K lam z hq

end HTProof.Graph.Split
