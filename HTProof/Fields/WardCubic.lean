module

public import HTProof.Fields.WardBlocks

/-!
# The cubic test at positive scale

Layer D, for D3. The first comparison is a sum on triples with
a two-element collision. It is exact whenever the fourth power
of the ideal vanishes, even if the supplied bound is larger.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul Taylor
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  [Fintype β] {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (P : Parameters R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (L : ℝ)

private theorem triple_pairs :
    ((Finset.univ.erase (Finset.univ : Finset (Fin 3))).filter (fun B => 2 ≤ B.card)) =
      Finset.univ.powersetCard 2 := by
  ext B
  rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_powersetCard]
  have h : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  constructor
  · rintro ⟨⟨hne,_⟩,hb⟩
    have hl := Finset.card_lt_card (show B ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun h => hne (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩)
    exact ⟨Finset.subset_univ _,by omega⟩
  · rintro ⟨_,hb⟩
    exact ⟨⟨fun he => by rw [he,h] at hb; contradiction,Finset.mem_univ _⟩,hb.ge⟩

variable (hd : 0 < H+T) (hL : 0 < L)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)

include hd hL hp hc ht

theorem ward_of_blocks
    (h : ∀ k, k+3 < P.bound → ∀ (e : Fin (k+3) → β) (B : Finset (Fin (k+3))),
      B ≠ Finset.univ → 2 ≤ B.card → G.blockDifference φ P X v c L e B = 0) :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L := by
  rw [← sub_eq_zero,G.ward_blocks φ P X v c L hd hp hc ht hL]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_zero,smul_zero]
  intro e _
  refine Finset.sum_eq_zero fun B hB => ?_
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hB
  exact h k (by omega) e B (Finset.mem_erase.mp hm).1 hs

omit hd hL hp ht [Fintype β] in
theorem blockDifference_large {b n : ℕ} (hb : P.ideal^b = ⊥) (hn : b ≤ n+1)
    (e : Fin (n+1) → β) (B : Finset (Fin (n+1))) :
    G.blockDifference φ P X v c L e B = 0 := by
  by_cases hs : B.card < 2
  · exact G.blockDifference_small φ P X v c L e B hs
  have hsum : b ≤ Bᶜ.card + B.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h := B.card_le_univ
    rw [Fintype.card_fin] at h
    omega
  have hm : cutValue (G.markedFamily φ P X v c L) e B = 0 :=
    G.markedFamily_large φ P X v c L hc hb _ _ _ _ hsum
  rw [blockDifference,hm,sub_zero,survivingBlock]
  refine Finset.sum_eq_zero fun x _ => ?_
  split
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [TestField.survivingTerm]
    split
    · let f := Koszul.count (oddPlaces G.odd (labels (X ∘ e))) (JetWord.owner (X ∘ e))
      have hmem (C : Finset (Fin (n+1))) :
          Koszul.collect f (v ∘ e) (c ∘ e) C ∈ P.ideal^C.card := by
        rw [← Koszul.collect_restrict _ _ _ C rfl]
        exact Koszul.collect_mem _ _ _ (fun i => hc _)
      have hz := Ideal.mul_mem_mul (hmem Bᶜ) (Ideal.mul_mem_left _ (P.hbar ^
        loops B.card x.val.val.card) (hmem B))
      rw [← Submodule.pow_add _ (n := B.card) (by omega)] at hz
      have he := Ideal.pow_le_pow_right (I := P.ideal) hsum hz
      rw [hb,Ideal.mem_bot] at he
      rw [he,mul_zero,TensorProduct.tmul_zero,smul_zero]
    · rfl
  · rfl

theorem ward_blocks_bound {b : ℕ} (hb : P.ideal^b = ⊥) :
    G.effectiveDefect φ P.hbar X v c P.bound L - G.etaVariation φ P X v c L =
      ∑ k ∈ Finset.range (b-3), (Nat.factorial (k+3) : ℂ)⁻¹ •
        ∑ e : Fin (k+3) → β,
          ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+3))) with 2 ≤ B.card,
            G.blockDifference φ P X v c L e B := by
  rw [G.ward_blocks φ P X v c L hd hp hc ht hL]
  rcases le_total P.bound b with h|h
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_eq_zero,smul_zero]
    exact fun e _ => Finset.sum_eq_zero fun B _ =>
      G.blockDifference_large φ P X v c L hc P.nil (by omega) e B
  · symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_eq_zero,smul_zero]
    exact fun e _ => Finset.sum_eq_zero fun B _ =>
      G.blockDifference_large φ P X v c L hc hb (by omega) e B

theorem ward_fourth (h4 : P.ideal^4 = ⊥) :
    G.effectiveDefect φ P.hbar X v c P.bound L - G.etaVariation φ P X v c L =
      (6 : ℂ)⁻¹ • ∑ e : Fin 3 → β,
        ∑ B ∈ Finset.univ.powersetCard 2, G.blockDifference φ P X v c L e B := by
  have hf : (Nat.factorial 3 : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [G.ward_blocks_bound φ P X v c L hd hL hp hc ht h4,
    show 4-3 = 1 from rfl,Finset.sum_range_one,triple_pairs,hf]

theorem ward_cubic_blocks_iff (h4 : P.ideal^4 = ⊥) :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L ↔
      ∑ e : Fin 3 → β,
        ∑ B ∈ Finset.univ.powersetCard 2, G.blockDifference φ P X v c L e B = 0 := by
  rw [← sub_eq_zero,G.ward_fourth φ P X v c L hd hL hp hc ht h4,smul_eq_zero]
  simp

end HTProof.Pairing.Operator.PairingData
end
