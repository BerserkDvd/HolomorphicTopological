module

public import HTProof.Fields.ProperOrder
public import HTProof.Fields.MarkedFamily
public import HTProof.Fields.TaylorRegroup

/-!
# The Ward difference on common labelled blocks

Layer D, statement D3. Both sides use the same ordered input
tuple, the same proper subset and a single factorial. The local
difference compares the contraction on surviving jets with the
average over marked slots on the quotient tuple.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul Taylor
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T n : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (L : ℝ)

def blockDifference (e : Fin (n+1) → β) (B : Finset (Fin (n+1))) : Response σ R :=
  G.survivingBlock φ P.hbar (X ∘ e) (v ∘ e) (c ∘ e) L B -
    cutValue (G.markedFamily φ P X v c L) e B

theorem markedFamily_small (m j : ℕ) (e : Fin m → β) (g : Fin j → β)
    (hs : m = 0 ∨ j < 2) : G.markedFamily φ P X v c L m j e g = 0 := by
  match m,j with
  | 0,_ | _+1,0 | _+1,1 => rfl
  | _+1,_+2 => omega

theorem blockDifference_small (e : Fin (n+1) → β) (B : Finset (Fin (n+1))) (hs : B.card < 2) :
    G.blockDifference φ P X v c L e B = 0 := by
  rw [blockDifference,cutValue,G.markedFamily_small φ P X v c L _ _ _ _ (Or.inr hs),
    sub_zero,survivingBlock]
  refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => ?_
  obtain ⟨a,ha⟩ := hx.1
  have hh := x.prop a ha
  exact hs.not_ge (Finset.one_lt_card.mpr ⟨_,hh.1,_,hh.2,x.val.prop.separate a ha⟩)

theorem markedFamily_proper (e : Fin (n+1) → β) :
    ∑ B, cutValue (G.markedFamily φ P X v c L) e B =
    ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (n+1))),
      cutValue (G.markedFamily φ P X v c L) e B := by
  symm
  refine Finset.sum_subset (Finset.erase_subset _ _) fun B hB hn => ?_
  have he : B = Finset.univ := by
    by_contra h
    exact hn (Finset.mem_erase.mpr ⟨h,hB⟩)
  rw [cutValue]
  exact G.markedFamily_small φ P X v c L _ _ _ _ (Or.inl (by simp [he]))

variable [Fintype β] (hd : 0 < H+T)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)

include hd hp hc ht

theorem markedEtaOrder_regroup :
    ∑ i ∈ Finset.range (P.bound-3), G.markedEtaOrder φ P X v c L i =
      ∑ k ∈ Finset.range (P.bound-3), (Nat.factorial (k+3) : ℂ)⁻¹ •
        ∑ e : Fin (k+3) → β, ∑ B, cutValue (G.markedFamily φ P X v c L) e B := by
  simp_rw [G.markedEtaOrder_weights φ P X v c L hd hp ht]
  refine regroup_cuts _ _ fun i j e g h => ?_
  rcases h with h|h|h
  · exact G.markedFamily_small φ P X v c L _ _ _ _ (Or.inl h)
  · exact G.markedFamily_small φ P X v c L _ _ _ _ (Or.inr h)
  · exact G.markedFamily_large φ P X v c L hc P.nil _ _ _ _ h

theorem ward_blocks (hL : 0 < L) :
    G.effectiveDefect φ P.hbar X v c P.bound L - G.etaVariation φ P X v c L =
      ∑ k ∈ Finset.range (P.bound-3), (Nat.factorial (k+3) : ℂ)⁻¹ •
        ∑ e : Fin (k+3) → β,
          ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+3))) with 2 ≤ B.card,
            G.blockDifference φ P X v c L e B := by
  rw [G.ward_remainder φ P X v c L hd hp hc ht,Finset.sum_sub_distrib,
    G.markedEtaOrder_regroup φ P X v c L hd hp hc ht,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.properOrder_split φ P X v c hd hL hp ht,← smul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.markedFamily_proper φ P X v c L,← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hn => ?_
  exact G.blockDifference_small φ P X v c L e B
    (lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hB,h⟩)))

end HTProof.Pairing.Operator.PairingData
end
