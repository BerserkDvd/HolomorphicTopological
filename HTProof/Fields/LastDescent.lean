module

public import HTProof.Fields.ExteriorTotal
public import HTProof.Fields.LastAmplitude

/-!
# The marked amplitude on local jet classes

Layer D, D3. There is at least one vertex besides the marked
one. Each connected exterior graph therefore has an edge, so
vertex integration by parts applies. This allows summation over
all inner matchings, including those whose output class vanishes.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T k l j : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (L : ℝ) (x : Fin (k+1) → JetWord ι H) (b : R) (d : Fin l → ι)
  (hd : 0 < H+T) (hL : 0 < L)

include hd hL

theorem letterAmplitude_total (w : Fin l → Fin (k+2)) (v : Fin (k+2)) (i : Fin H)
    (P : Jets (Fin l) H) :
    G.letterAmplitude φ h L b w d (atInput w v i * P) = 0 := by
  rw [letterAmplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matchingAmplitude_eq]
  split
  · rename_i hp
    have hm : 0 < p.val.card := by
      have ht := edge_bound _ hp.1
      omega
    rw [map_mul,arrange_input,φ.exteriorValue_total _ _ _ _ hp.2 hp.1 hm hd hL,
      TensorProduct.zero_tmul,smul_zero]
  · rfl

theorem lastAmplitude_mem {P : Jets (Fin l) H} (hp : P ∈ totals (Fin l) H) :
    G.lastAmplitude φ h L x b d P = 0 := by
  suffices ∀ Q, G.lastAmplitude φ h L x b d (P * Q) = 0 by simpa using this 1
  change P ∈ Submodule.span (Jets (Fin l) H) (Set.range total) at hp
  induction hp using Submodule.span_induction with
  | mem P h' =>
    obtain ⟨i,rfl⟩ := h'
    intro Q
    rw [lastAmplitude,LinearMap.comp_apply,append_total (JetWord.owner x),
      G.letterAmplitude_total _ _ _ _ _ hd hL]
  | zero => intro Q; simp
  | add a b _ _ ha hb =>
    intro Q
    rw [add_mul,map_add,ha,hb,zero_add]
  | smul a b _ hb =>
    intro Q
    rw [smul_eq_mul,mul_comm a,mul_assoc,hb]

def lastClass (hd : 0 < H+T) (hL : 0 < L) : JetClass l H →ₗ[ℂ] Response σ R :=
  ((totals (Fin l) H).restrictScalars ℂ).liftQ (G.lastAmplitude φ h L x b d)
    (fun _ hp => G.lastAmplitude_mem φ h L x b d hd hL hp)

theorem lastClass_apply (P : Jets (Fin l) H) :
    G.lastClass φ h L x b d hd hL (jetClass _ _ P) = G.lastAmplitude φ h L x b d P := rfl

theorem sum_lastAmplitude (y : Fin (j+1) → JetWord ι H) (c : ℕ → R) :
    (∑ p : G.activeMatches y, G.lastAmplitude φ h L x (c p.val.val.card)
      (labels y ∘ freeLabel p.val) (G.activePolynomial y p)) =
    ∑ p : Matching (JetWord.owner y), G.lastAmplitude φ h L x (c p.val.card)
      (labels y ∘ freeLabel p) (G.outputPolynomial (labels y) p (tensorJets (jets y))) := by
  let f := fun p : Matching (JetWord.owner y) => G.lastAmplitude φ h L x (c p.val.card)
    (labels y ∘ freeLabel p) (G.outputPolynomial (labels y) p (tensorJets (jets y)))
  refine Eq.trans (b := ∑ p ∈ G.activeMatches y, f p) ?_ ?_
  · simp only [activePolynomial]
    exact Finset.sum_coe_sort _ f
  refine Finset.sum_subset (f := f) (Finset.subset_univ _) fun p _ hp => ?_
  unfold f
  rw [G.active_iff,not_not] at hp
  rw [← G.lastClass_apply _ _ _ _ _ _ hd hL,outputPolynomial_class,hp,map_zero]

end HTProof.Pairing.Operator.PairingData
end
