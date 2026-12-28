module

public import HTProof.Fields.TreeLevel
public import HTProof.Fields.ConnectedExpansion

/-!
# Rescaling the pairing

Layers F and D, section 4.3 of `SPEC.md`. If the pairing is multiplied by a complex number `κ`, a
graph with `m` edges is multiplied by `κ^m`. On a Laman graph `m = 1 + (H+T) b` with `b` loops, so
eta is multiplied by `κ` and the loop parameter by `κ^(H+T)` (`PairingData.eta_scale`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct Operator JetWord
open scoped Classical

/-- The same parameter algebra with the loop parameter multiplied by a complex number. -/
abbrev Parameters.withLoop {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (s : ℂ) :
    Parameters R where
  parity := P.parity
  invol := P.invol
  graded := P.graded
  ideal := P.ideal
  stable := P.stable
  bound := P.bound
  nil := P.nil
  hbar := s • P.hbar
  central x := (P.central x).smul_left s
  even := by rw [map_smul, P.even]

theorem Parameters.withLoop_one {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) :
    P.withLoop 1 = P := by
  cases P
  simp only [Parameters.withLoop, one_smul]

/-- A Laman graph with `m` edges and `b` loops has `m = 1 + (H+T) b`. -/
theorem laman_edge_count {n m H T : ℕ} (F : Graph n m) (hd : 0 < H + T) (hL : F.Laman H T)
    (hm : 0 < m) : m = 1 + (H + T) * loops n m := by
  have h := laman_degree F hd hL
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  rw [hd', Nat.add_sub_cancel] at h
  rw [hd', loops]
  have hn : n ≤ m + 1 := by
    by_contra hn
    push Not at hn
    have := Nat.mul_le_mul_left (d + 1) hn
    nlinarith
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hn
  rw [hb, Nat.add_sub_cancel_left]
  nlinarith

namespace Operator.PairingData

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} (G : PairingData ι H T) (κ : ℂ)

/-- The free theory with the pairing multiplied by `κ`. -/
abbrev scale : PairingData ι H T where
  odd := G.odd
  pair i j := κ * G.pair i j
  parity i j h := G.parity i j fun h0 => h (by rw [h0, mul_zero])

theorem scale_compatible (hG : G.fields.Compatible) : (G.scale κ).fields.Compatible := by
  intro i j
  have h : G.pair j i = (-1 : ℂ) ^ (H + T) * exchange G.odd i j * G.pair i j := hG i j
  change κ * G.pair j i = (-1 : ℂ) ^ (H + T) * exchange G.odd i j * (κ * G.pair i j)
  rw [h]
  ring

theorem wickFactor_scale {l : ℕ} {w : Fin l → Fin (n + 1)} (a : Fin l → ι) (p : Matching w) :
    wickFactor (oddPlaces G.odd a) ((G.scale κ).fields.coeff a) p =
      κ ^ p.val.card * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p := by
  have h (e : Edge l) : (G.scale κ).fields.coeff a e = κ * G.fields.coeff a e := by
    change (if _ then (0 : ℂ) else κ * G.pair _ _) = κ * (if _ then (0 : ℂ) else G.pair _ _)
    rw [mul_ite, mul_zero]
  rw [wickFactor, wickFactor, Finset.prod_congr rfl fun e _ => h e, Finset.prod_mul_distrib,
    Finset.prod_const, mul_left_comm]

theorem output_scale_pairing {l : ℕ} {w : Fin l → Fin (n + 1)} (a : Fin l → ι) (c : ℂ) (p : Matching w)
    (Q : Jets (Fin l) H) : (G.scale κ).output a c p Q = κ ^ p.val.card • G.output a c p Q := by
  unfold output
  split_ifs
  · rw [G.wickFactor_scale κ a p, smul_comm (κ ^ p.val.card), smul_smul (κ ^ p.val.card),
      mul_left_comm]
  · rw [smul_zero]

variable (hd : 0 < H + T) (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ)
  (r : Fin (n + 1) → R) (h : R)

theorem wordBracket_scale : (G.scale κ).wordBracket hd x t r h =
    κ • G.wordBracket hd x t r (κ ^ (H + T) • h) := by
  rw [wordBracket_sum, wordBracket_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [G.output_scale_pairing κ, map_smul]
  by_cases hp : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · have hm := laman_edge_count (graph p) hd hp.2.1 (Finset.card_pos.mpr hp.1)
    have hk : κ ^ p.val.card = κ * (κ ^ (H + T)) ^ loops (n + 1) p.val.card := by
      rw [← pow_mul, ← pow_succ']
      exact congrArg _ (hm.trans (add_comm _ _))
    rw [smul_pow, smul_mul_assoc, tmul_smul, ← smul_tmul', smul_smul, hk]
    rfl
  · have h0 : G.output (labels x) 1 p (tensorJets (jets x)) = 0 := ite_eq_right hp
    rw [h0, map_zero, map_zero, smul_zero, zero_tmul, zero_tmul, smul_zero]

theorem finiteEta_scale [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    (G.scale κ).finiteEta hd h X v c b = κ • G.finiteEta hd (κ ^ (H + T) • h) X v c b := by
  simp only [finiteEta, etaOrder, G.wordBracket_scale κ, Finset.smul_sum, smul_comm κ]

/-- **Rescaling the pairing** multiplies eta by `κ` and the loop parameter by `κ^(H+T)`. -/
theorem eta_scale (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T)) :
    ((G.scale κ).eta hd (G.scale_compatible κ hG) P g).val =
      κ • (G.eta hd hG (P.withLoop (κ ^ (H + T))) g).val := by
  obtain ⟨γ, _, Y, u, c, hq, hc, ht, he⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  rw [(G.scale κ).eta_eq hd (G.scale_compatible κ hG) P g Y u c P.nil hq hc ht he,
    G.eta_eq hd hG (P.withLoop (κ ^ (H + T))) g Y u c P.nil hq hc ht he, G.finiteEta_scale κ hd]

variable [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J)

theorem connectedTerm_scale (p : Matching (JetWord.owner x)) :
    (G.scale κ).connectedTerm φ h x t r p = κ ^ p.val.card • G.connectedTerm φ h x t r p := by
  unfold connectedTerm
  split_ifs
  · rw [G.wickFactor_scale κ (labels x) p, mul_smul]
    rfl
  · rw [smul_zero]

end Operator.PairingData

end HTProof.Pairing
end
