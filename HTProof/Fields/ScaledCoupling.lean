module

public import HTProof.Fields.ScaledPairing

/-!
# Rescaling the coupling

Layers F and D, section 4.3 of `SPEC.md`. If the coupling is multiplied by a complex number `u`, a
graph with `n` vertices is multiplied by `u^n`. A Laman graph with `b` loops has `n = 2 + (H+T-1) b`
vertices, so eta is multiplied by `u^2` and the loop parameter by `u^(H+T-1)`
(`PairingData.eta_smul`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct Operator JetWord
open scoped Classical

/-- Scalar factors of the inputs come out of the ordered product. -/
theorem collect_smul {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} (f t : Fin n → ℕ) (s : Fin n → ℂ)
    (r : Fin n → R) (B : Finset (Fin n)) :
    collect f t (fun i => s i • r i) B = (∏ i ∈ B, s i) • collect f t r B := by
  have h (l : List (Fin n)) :
      (l.map fun i => s i • r i).prod = (l.map s).prod • (l.map r).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  rw [collect, collect, h, smul_comm, indices_prod]

/-- A Laman graph with `b` loops has `2 + (H+T-1) b` vertices. -/
theorem laman_vertex_count {n m H T : ℕ} (F : Graph n m) (hd : 0 < H + T) (hL : F.Laman H T) :
    n = 2 + (H + T - 1) * loops n m := by
  have h := laman_degree F hd hL
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  rw [hd', Nat.add_sub_cancel] at h
  rw [hd', Nat.add_sub_cancel, loops]
  rcases le_total n (m + 1) with hn | hn
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hn
    rw [hb, Nat.add_sub_cancel_left]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hn, mul_zero]
    nlinarith

namespace Operator.PairingData

variable {ι R β : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} (G : PairingData ι H T) (u : ℂ)
  (hd : 0 < H + T) (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R)
  (h : R)

theorem wordBracket_smul : G.wordBracket hd x t (fun i => u • r i) h =
    u ^ 2 • G.wordBracket hd x t r (u ^ (H + T - 1) • h) := by
  rw [wordBracket_sum, wordBracket_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · have hn := laman_vertex_count (graph p) hd hp.2.1
    have hu : u ^ (n + 1) = u ^ 2 * (u ^ (H + T - 1)) ^ loops (n + 1) p.val.card := by
      rw [← pow_mul, ← pow_add]
      exact congrArg _ hn
    rw [collect_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu, smul_pow,
      smul_mul_assoc, mul_smul_comm, tmul_smul, tmul_smul, smul_smul]
  · have h0 : G.output (labels x) 1 p (tensorJets (jets x)) = 0 := ite_eq_right hp
    rw [h0, map_zero, zero_tmul, zero_tmul, smul_zero]

theorem finiteEta_smul [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    G.finiteEta hd h X v (fun i => u • c i) b =
      u ^ 2 • G.finiteEta hd (u ^ (H + T - 1) • h) X v c b := by
  have hw {k : ℕ} (e : Fin (k + 1) → β) :
      G.wordBracket hd (X ∘ e) (v ∘ e) ((fun i => u • c i) ∘ e) h =
        u ^ 2 • G.wordBracket hd (X ∘ e) (v ∘ e) (c ∘ e) (u ^ (H + T - 1) • h) :=
    G.wordBracket_smul u hd (X ∘ e) (v ∘ e) (c ∘ e) h
  simp only [finiteEta, etaOrder, hw, Finset.smul_sum, smul_comm (u ^ 2)]

/-- The words of a presentation of `g` present `u g`. -/
theorem present_smul [Fintype β] (X : β → JetWord ι H) (c : β → R) :
    G.present X (fun i => u • c i) = u • G.present X c := by
  simp only [present, tmul_smul, Finset.smul_sum]

/-- **Rescaling the coupling** multiplies eta by `u^2` and the loop parameter by `u^(H+T-1)`. -/
theorem eta_smul (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T)) :
    (G.eta hd hG P (u • g)).val =
      u ^ 2 • (G.eta hd hG (P.withLoop (u ^ (H + T - 1))) g).val := by
  obtain ⟨γ, _, Y, v, c, hq, hc, ht, he⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  have hc' (i : γ) : u • c i ∈ P.ideal := by
    rw [← algebraMap_smul R u, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (hc i)
  rw [G.eta_eq hd hG P (u • g) Y v (fun i => u • c i) P.nil hq hc'
      (fun i => by rw [map_smul, ht, smul_comm]) (by rw [G.present_smul, he]; rfl),
    G.eta_eq hd hG (P.withLoop (u ^ (H + T - 1))) g Y v c P.nil hq hc ht he, G.finiteEta_smul]

omit u in
/-- Two rescalings of the loop parameter are one. -/
theorem eta_withLoop_mul (hG : G.fields.Compatible) {P : Parameters R} (g : G.SpaceAt P (H + T))
    (a b : ℂ) : (G.eta hd hG ((P.withLoop a).withLoop b) g).val =
      (G.eta hd hG (P.withLoop (b * a)) g).val := by
  obtain ⟨γ, _, Y, v, c, hq, hc, ht, he⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  rw [G.eta_eq hd hG ((P.withLoop a).withLoop b) g Y v c P.nil hq hc ht he,
    G.eta_eq hd hG (P.withLoop (b * a)) g Y v c P.nil hq hc ht he]
  change G.finiteEta hd (b • a • P.hbar) Y v c P.bound = _
  rw [smul_smul]

end Operator.PairingData

end HTProof.Pairing
end
