module

public import HTProof.Fields.LastAmplitude
public import HTProof.Fields.WardCubic

/-!
# The marked half of a Ward block

Layer D, for D3. Both computations now have the same parameter
order, the same crossing and one exterior evaluation per inner
matching. On the marked side only inner outputs with nonzero
local jet class are retained.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul Taylor
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T n k j : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (h : R) (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  (L : ℝ) (B : Finset (Fin (n+1)))

def activeBlock (ho : Bᶜ.card = k+1) (hi : B.card = j+1) : Response σ R :=
  let y := x ∘ B.orderEmbOfFin hi
  exteriorCrossing B t (H+T) •
    ∑ p : G.activeMatches y, G.lastAmplitude φ h L (x ∘ Bᶜ.orderEmbOfFin ho)
      (collect (degree G.odd ∘ x) t r Bᶜ *
        (h ^ loops B.card p.val.val.card * collect (degree G.odd ∘ x) t r B))
      (labels y ∘ freeLabel p.val) (G.activePolynomial y p)

private theorem sum_ordered {N : ℕ} (hB : B.card = N) :
    ∑ i, (t ∘ B.orderEmbOfFin hB) i = ∑ i ∈ B, t i := by
  rw [← Finset.sum_coe_sort B]
  exact Fintype.sum_equiv (B.orderIsoOfFin hB).toEquiv _ _ fun _ => rfl

theorem activeBlock_eq (ho : Bᶜ.card = k+1) (hi : B.card = j+1) :
    G.activeBlock φ h x t r L B ho hi =
      ∑ p, G.markedMatching φ h L (x ∘ Bᶜ.orderEmbOfFin ho) (t ∘ Bᶜ.orderEmbOfFin ho)
        (r ∘ Bᶜ.orderEmbOfFin ho) (x ∘ B.orderEmbOfFin hi) (t ∘ B.orderEmbOfFin hi)
        (r ∘ B.orderEmbOfFin hi) p := by
  rw [activeBlock,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [markedMatching,sum_ordered,sum_ordered,matchWeight,← Function.comp_assoc,
    collect_restrict,← Function.comp_assoc,collect_restrict,
    show loops B.card p.val.val.card = loops (j+1) p.val.val.card by rw [hi]]
  rfl

variable (P : Parameters R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (hG : G.fields.Compatible) (hd : 0 < H+T)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))

include hG hd hp

theorem markedCut_eq (e : Fin (n+1) → β) (ho : Bᶜ.card = k+1) (hi : B.card = j+2) :
    cutValue (G.markedFamily φ P X v c L) e B =
      G.activeBlock φ P.hbar (X ∘ e) (v ∘ e) (c ∘ e) L B ho hi := by
  have aux {m d : ℕ} (hm : Bᶜ.card = m) (hd' : B.card = d) :
      cutValue (G.markedFamily φ P X v c L) e B =
        G.markedFamily φ P X v c L m d (e ∘ Bᶜ.orderEmbOfFin hm) (e ∘ B.orderEmbOfFin hd') := by
    subst m d
    rfl
  rw [aux ho hi,G.markedFamily_matchings φ L hG hd P X v c hp,G.activeBlock_eq]
  rfl

theorem ward_of_matchings [Fintype β] (hc : ∀ i, c i ∈ P.ideal)
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) (hL : 0 < L)
    (hm : ∀ d, d+3 < P.bound → ∀ (e : Fin (d+3) → β) (C : Finset (Fin (d+3)))
      (u z : ℕ) (ho : Cᶜ.card = u+1) (hi : C.card = z+2),
      G.survivingBlock φ P.hbar (X ∘ e) (v ∘ e) (c ∘ e) L C =
        G.activeBlock φ P.hbar (X ∘ e) (v ∘ e) (c ∘ e) L C ho hi) :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L := by
  refine G.ward_of_blocks φ P X v c L hd hL hp hc ht fun d hd' e C hn hs => ?_
  have hl := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hn)
  rw [Finset.card_univ] at hl
  have ho : Cᶜ.card = Cᶜ.card-1+1 := by rw [Finset.card_compl]; omega
  have hi : C.card = C.card-2+2 := by omega
  rw [blockDifference,G.markedCut_eq φ L C P X v c hG hd hp e ho hi,
    hm d hd' e C _ _ ho hi,sub_self]

end HTProof.Pairing.Operator.PairingData
end
