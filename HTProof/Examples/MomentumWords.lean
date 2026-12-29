module

public import HTProof.Examples.DefectBasic
public import HTProof.Fields.OneLoop

/-!
# Terms with one loop on a holomorphic defect

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^s` and the defect is `ℂ^h` with
`h ≥ 1`, so there is no topological direction along the defect. The density on the defect is
`E = (-1)^(r+s) ∑ b_i R^i + U`, where `R^i` and `U` contain no momenta of the defect, and the
condition `TreeCoupled` is assumed. Write `∑ b_i R^i` as a sum of words with one momentum each
(`ChiralDefect.MomentumWords`). This is always possible (`ChiralDefect.exists_momentumWords`).

A term of the vector field on the defect has at most one loop, and the terms with one loop come from
the brackets of `h+1` of these words. Their class is `ChiralDefect.MomentumWords.loops`. So

* the vector field on the defect is the variation of `E` under the total charge, plus the class of
  the terms with one loop (`ChiralDefect.MomentumWords.eta`),
* and the densities `F` in the bulk and `E` on the defect define a theory if and only if `F` does,
  `𝒬 R^i = 0` for all `i`, `𝒬 U` is a total derivative along the defect, up to a constant, and the
  terms with one loop cancel (`ChiralDefect.MomentumWords.consistent_iff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct Defect.Intrinsic
open scoped Classical

namespace ChiralDefect

open DefectData (IsMomentum line_ends not_isMomentum paired_fields)
open PairingData (loopPart loopPart_degree loopTotal pairs_le wordBracket_loop eta_one_loop)

section Eta

variable {ι κ : Type} {h r s : ℕ} {G : PairingData ι (h + r) (0 + s)} {o : κ → Bool} {B : Set ι}
  [Fintype κ]

theorem degree_jetWord {ν : Type} {H n : ℕ} (odd : ν → Bool) (a : Fin (n + 1) → ν)
    (p : Fin (n + 1) → Fin H → ℕ) : JetWord.degree odd (jetWord a p) = oddTotal (odd ∘ a) := by
  rw [JetWord.degree, oddPlaces, Finset.card_filter, oddTotal]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if odd (a i) = true then 1 else 0) = (odd (a i)).toNat
  cases odd (a i) <;> rfl

/-- The part `(-1)^(r+s) ∑ b_i R^i` of a density on the defect, which is linear in the momenta, as a
finite sum of words with coefficients. Each word has at most one momentum and the parity of the
dimension of the defect. -/
structure MomentumWords (D : DefectData G o B) where
  Index : Type
  finite : Fintype Index
  len : Index → ℕ
  label : ∀ i, Fin (len i + 1) → Label ι (κ ⊕ κ) r
  order : ∀ i, Fin (len i + 1) → Fin h → ℕ
  coeff : Index → ℂ
  one : ∀ i a a', IsMomentum (label i a) → IsMomentum (label i a') → a = a'
  parity : ∀ i, coeff i ≠ 0 → (-1 : ℂ) ^ oddTotal ((line G o).odd ∘ label i) = (-1) ^ h
  value : ∑ i, coeff i • product (line G o).odd (label i) (order i) =
    (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i

attribute [instance] MomentumWords.finite

/-- Every density which is linear in the momenta has such words. -/
theorem exists_momentumWords (D : DefectData G o B) (hh : 0 < h) :
    Nonempty (MomentumWords D) := by
  let C (n : ℕ) (a : Fin n → Label ι (κ ⊕ κ) r) : Prop :=
    0 < n ∧ ∀ i j : Fin n, IsMomentum (a i) → IsMomentum (a j) → i = j
  have h1 : (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i ∈
      wordSpan (line G o).odd C := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    refine jet_mul_wordSpan _ _ _ (fun n b hb => ⟨n.succ_pos, ?_⟩) (adjoin_wordSpan _ _ (D.baseR i))
    have h0 (j : Fin (n + 1)) (hj : IsMomentum
        ((Fin.cons (.inr (.inr i)) b : Fin (n + 1) → Label ι (κ ⊕ κ) r) j)) : j = 0 := by
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hj (not_isMomentum (hb j))
    exact fun i j hi hj => (h0 i hi).trans (h0 j hj).symm
  let D' : DefectData G o B := ⟨D.R, 0, D.baseR, zero_mem _, D.parityR, Homogeneous.zero⟩
  have h2 : Homogeneous (line G o).odd (h + 0)
      ((-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i) := by
    have h3 := D'.density_parity (t := 0) hh
    rwa [show D'.density = (-1 : ℂ) ^ (r + s) • ∑ i, jet (line G o).odd (.inr (.inr i)) 0 * D.R i
      from add_zero _] at h3
  obtain ⟨w, hw⟩ := exists_words _ h1 h2
  have hl (i : w.index) : w.len i - 1 + 1 = w.len i := Nat.sub_add_cancel (w.good i).1
  have key (n m : ℕ) (hn : n = m) (a : Fin m → Label ι (κ ⊕ κ) r) (p : Fin m → Fin h → ℕ) :
      product (line G o).odd (a ∘ Fin.cast hn) (p ∘ Fin.cast hn) = product (line G o).odd a p ∧
        oddTotal ((line G o).odd ∘ a ∘ Fin.cast hn) = oddTotal ((line G o).odd ∘ a) := by
    subst hn
    exact ⟨rfl, rfl⟩
  exact ⟨{
    Index := w.index
    finite := w.finite
    len := fun i => w.len i - 1
    label := fun i => w.label i ∘ Fin.cast (hl i)
    order := fun i => w.order i ∘ Fin.cast (hl i)
    coeff := w.coeff
    one := fun i a a' ha ha' => Fin.cast_injective (hl i) ((w.good i).2 _ _ ha ha')
    parity := fun i _ => (congrArg _ (key _ _ (hl i) (w.label i) (w.order i)).2).trans (w.parity i)
    value := (Finset.sum_congr rfl fun i _ => congrArg _
      (key _ _ (hl i) (w.label i) (w.order i)).1).trans hw }⟩

namespace MomentumWords

variable {D : DefectData G o B} (W : MomentumWords D)

/-- **The terms with one loop**, from the brackets of `h+1` words. -/
def loops : In (line G o).odd h :=
  loopTotal (fun i => jetWord (W.label i) (W.order i)) W.coeff (line G o)

/-- Words without momenta do not contribute to the terms with one loop. -/
theorem loops_elim {J : Type} [Fintype J] {Y : J → JetWord (Label ι (κ ⊕ κ) r) h}
    (hY : ∀ i a, ¬IsMomentum ((Y i).label a)) (y : J → ℂ) :
    loopTotal (Sum.elim (fun i => jetWord (W.label i) (W.order i)) Y) (Sum.elim W.coeff y)
      (line G o) = W.loops := by
  let X := Sum.elim (fun i => jetWord (W.label i) (W.order i)) Y
  have hX (i : W.Index ⊕ J) (a b : Fin (X i).len) (ha : IsMomentum ((X i).label a))
      (hb : IsMomentum ((X i).label b)) : a = b := by
    rcases i with i | i
    · exact W.one i a b ha hb
    · exact absurd ha (hY i a)
  rw [loops, loopTotal, loopTotal]
  refine (Fintype.sum_of_injective (fun w : Fin (h + 1) → W.Index => Sum.inl ∘ w)
    (Sum.inl_injective.comp_left) _ _ (fun u hu => ?_) fun w => rfl).symm
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => by_contra fun h0 => hu ?_)
  have h2 := (pairs_le (M := fun i => i.isLeft = true) (line G o) line_ends hX (fun i a hi => ?_)
    u p fun h => h0 (by rw [h, map_zero])).2 (Finset.mem_filter.mp hp).2
  · exact ⟨fun v => (u v).getLeft (h2 v), funext fun v => by simp⟩
  · rcases i with w | i
    · rfl
    · exact absurd hi (hY i a)

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- Eta of the theory on the defect: the value at `ħ = 0` and the terms with one loop. -/
theorem line_eta (hh : 0 < h) (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    ((line G o).eta hh (line_compatible G o) P
      ((line G o).coupling P (D.density_parity (t := 0) hh) hx hx')).val =
    ((line G o).eta hh (line_compatible G o) (P.withLoop 0) ((line G o).coupling (P.withLoop 0)
      (D.density_parity (t := 0) hh) hx hx')).val +
        ((h + 1).factorial : ℂ)⁻¹ • W.loops ⊗ₜ[ℂ] (P.hbar * x ^ (h + 1)) := by
  obtain ⟨w, hw⟩ := exists_words _ (adjoin_wordSpan _ (baseLetters B) D.baseU) D.parityU
  have hY (i : {i : w.index // 0 < w.len i}) (a) : ¬IsMomentum ((w.input i).label a) :=
    not_isMomentum (w.good i.val a)
  rw [← W.loops_elim hY (fun i => w.coeff i.val)]
  refine eta_one_loop (β := IsMomentum) _ (line G o) line_ends ?_ hh (line_compatible G o) P _ hx
    hx'
    ?_ ?_
  · intro i a b ha hb
    rcases i with i | i
    · exact W.one i a b ha hb
    · exact absurd ha (hY i a)
  · intro i hi
    rcases i with i | i
    · exact (congrArg ((-1 : ℂ) ^ ·) (degree_jetWord _ _ _)).trans (W.parity i hi)
    · exact (line G o).degree_input w i
  · rw [DefectData.density, ← W.value, map_add, add_tmul, map_sum, sum_tmul]
    refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_
      (((line G o).present_input w x).trans
        (congrArg (fun y => (line G o).localClass y ⊗ₜ[ℂ] x) hw)))
    refine Finset.sum_congr rfl fun i _ => ?_
    change (line G o).wordClass (jetWord (W.label i) (W.order i)) ⊗ₜ[ℂ] (W.coeff i • x) = _
    rw [jetWord, PairingData.localClass_word, map_smul, tmul_smul, smul_tmul']

variable [Fintype ι] {F : Alg G.odd (h + r)}

/-- **The vector field on a holomorphic defect** for a density which is linear in the momenta, under
the condition `TreeCoupled`, by which only graphs with a single edge join the bulk to the defect in
the vector field. The first term is the class of the total charge of the density on the defect, the
second one is the sum of the terms with one loop. -/
theorem eta (hh : 0 < h) (hc : 0 < r + s) (hF : Homogeneous G.odd (h + r + (0 + s)) F)
    (hG : G.fields.Compatible) (hm : TreeCoupled G F B) (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible h 0 o) hh hc (G.coupling P hF hx hx')
      ((line G o).coupling P (D.density_parity (t := 0) hh) hx hx')).val =
    (-1 : ℂ) ^ (h + r + (0 + s)) • (line G o).localClass
        (D.charge hc hF D.density) ⊗ₜ[ℂ] (x * x) +
      (((h + 1).factorial : ℂ)⁻¹ * PairingData.loopSign h) •
        W.loops ⊗ₜ[ℂ] (P.hbar * x ^ (h + 1)) := by
  have hE := D.density_parity (t := 0) hh
  let c := PairingData.loopSign (h + 0)
  have h1 := defectEta_tree G (cotangent h 0 o) P hG (cotangent_compatible h 0 o) hh hc hF hE
    (D.density_charged hm) hx hx' hx hx'
  have h2 := defectEta_tree G (cotangent h 0 o) (P.withLoop 0) hG (cotangent_compatible h 0 o) hh hc
    hF hE (D.density_charged hm) hx hx' hx hx'
  have h3 := D.eta_momentum_limit (P.withLoop 0) hx hx' hh hc hF hG hm (zero_smul _ _)
  have h4 := W.line_eta hh (P.withLoop c) hx hx'
  have h5 := (line G o).eta_paired_limit paired_fields hh (line_compatible G o)
    ((P.withLoop c).withLoop 0) hE hx hx' (zero_smul _ _)
  have h6 := (line G o).eta_paired_limit paired_fields hh (line_compatible G o)
    ((P.withLoop 0).withLoop c) hE hx hx' (by
      change c • (0 : ℂ) • P.hbar = 0
      rw [zero_smul, smul_zero])
  refine h1.trans ?_
  refine (congrArg (_ + ·) (h4.trans (congrArg (· + _) (h5.trans h6.symm)))).trans ?_
  rw [← add_assoc]
  refine congrArg₂ (· + ·) (h2.symm.trans h3) ?_
  change ((h + 1).factorial : ℂ)⁻¹ • W.loops ⊗ₜ[ℂ] ((c • P.hbar) * x ^ (h + 1)) = _
  rw [smul_mul_assoc, tmul_smul, smul_smul]
  rfl

/-- **The criterion for a holomorphic defect** with a density which is linear in the momenta. Let
the density `F` define a theory in the bulk, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑
b_i R^i + U` define a theory with a defect if and only if `𝒬 R^i = 0` for all `i`, `𝒬 U` is a total
derivative along the defect, up to a constant, and the terms with one loop cancel. -/
theorem consistent_iff (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F B) : Consistent G (cotangent h 0 o) F D.density ↔
      (∀ a, D.charge hc hb.homogeneous (D.R a) = 0) ∧
        (line G o).localClass (D.charge hc hb.homogeneous D.U) = 0 ∧ W.loops = 0 := by
  have h0 (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x) := W.eta hh hc hb.homogeneous hb.compatible hm P hx hx'
  rw [← and_assoc]
  constructor
  · intro he
    have h1 := D.class_zero (t := 0) he hc hm
    refine ⟨(D.class_zero_iff hc hb.homogeneous).mp h1, ?_⟩
    have hx := Parameters.coupling_mem (h + 3)
    have h3 := ((consistent_iff_eta (t := 0) hh hc hb.compatible (cotangent_compatible h 0 o)
      hb.homogeneous (D.density_parity hh)).mp he).2 _ _ _ hx rfl
    have h4 := (h0 _ _ _ hx rfl).symm.trans (congrArg Subtype.val h3)
    rw [h1, zero_tmul, smul_zero] at h4
    refine PairingData.zero_of_tmul (PairingData.parameter_ne_zero h)
      ((smul_eq_zero.mp ((zero_add _).symm.trans h4)).resolve_left ?_)
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
    unfold PairingData.loopSign
    split_ifs
    · exact pow_ne_zero _ (by norm_num)
    · exact one_ne_zero
  · rintro ⟨h1, h2⟩
    refine (consistent_iff_eta (t := 0) hh hc hb.compatible (cotangent_compatible h 0 o)
      hb.homogeneous (D.density_parity hh)).mpr ⟨hb, fun R _ _ P x hx hx' => Subtype.ext ?_⟩
    refine (h0 R P x hx hx').trans ?_
    rw [(D.class_zero_iff hc hb.homogeneous).mpr h1, h2, zero_tmul, zero_tmul, smul_zero, smul_zero,
      add_zero]
    rfl

end MomentumWords

end Eta

end ChiralDefect

end HTProof.Pairing.Examples
end
