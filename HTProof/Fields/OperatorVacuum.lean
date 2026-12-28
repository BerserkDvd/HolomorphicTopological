module

public import HTProof.Fields.OperatorBracket
public import HTProof.Fields.PolarizedSquare

/-!
# Removing vacuum contractions

Layers F and D, statements F1, F2 and D1. A connected outer Laman
pairing must use a surviving letter at the marked input. Fully
contracted final terms are constants. Consequently one can discard
vacuum terms at both stages of the polarized identity. The loop
parameter here is specialized to an arbitrary complex scalar.
-/

@[expose] public section

noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n l H T m : ℕ} {w : Fin l → Fin (n+1)}

private theorem incident (G : Graph (n+1) m) (hg : G.Connected) (hl : G.Laman H T)
    (v : Fin (n+1)) : ∃ e, G.src e = v ∨ G.tgt e = v := by
  by_contra hn
  have hv (u) : v = u := by
    have h := hg v u
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e,h⟩ := h
      exact (hn ⟨e,h.elim (fun h => .inl (h.1.trans ih.symm))
        (fun h => .inr (h.2.trans ih.symm))⟩).elim
  have hm : m = 0 := by
    by_contra he
    let e : Fin m := ⟨0,Nat.pos_of_ne_zero he⟩
    exact G.src_ne_tgt e ((hv _).symm.trans (hv _))
  have hn' : n = 0 := by
    have he := (hv 0).symm.trans (hv (Fin.last n))
    simpa using (congrArg Fin.val he).symm
  have ht := hl.1
  rw [tau, ← edgeSet_card] at ht
  have hz : (G.edgeSet Finset.univ).card = 0 := by
    have hs := (G.edgeSet Finset.univ).card_le_univ
    rw [Fintype.card_fin] at hs
    omega
  rw [hz, Finset.card_univ, Fintype.card_fin, hn'] at ht
  norm_num at ht

/-- The outer bracket cannot use a vacuum result as its marked input. -/
theorem inner_survivor (B : Finset (Fin (n+1))) (a : Inside w B) (b : Outside B a.val)
    (ha : acceptsPair B H T (fun _ F => F.Laman H T) a b) :
    ∃ i ∈ unused a.val, w i ∈ B := by
  obtain ⟨e,he⟩ := incident _ ha.2.2.1 ha.2.2.2 (Fin.last _)
  have hf (i) (hi : i ∈ ends (label b.val e)) : i ∈ unused a.val := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f h h' => ?_⟩
    exact Finset.disjoint_left.mp (b.prop _ h _ (label_mem b.val e)) h' hi
  rcases he with he|he
  · exact ⟨_,hf (ofLex (label b.val e)).1 (by simp [ends]), (collapse_last B _).mp he⟩
  · exact ⟨_,hf (ofLex (label b.val e)).2 (by simp [ends]), (collapse_last B _).mp he⟩

namespace Operator

variable {ι : Type} {odd : ι → Bool}

theorem remove_empty {k : ℕ} (L : Letters (derivatives odd H) k) (hk : k = 0)
    (P : Jets (Fin k) H) : remove odd H (L.realize P) = 0 := by
  subst k
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add, map_add, h, h', add_zero]
  | monomial p c =>
    rw [Letters.realize_monomial, Letters.word, orderedProduct, ← Algebra.algebraMap_eq_smul_one,
      remove_scalar]

/-- Realize only the terms with external legs. -/
def positiveTerm (p : Matching w) (L : Letters (derivatives odd H) l)
    (Q : Jets (Fin (unused p).card) H) : Op odd H :=
  if (unused p).Nonempty then remove odd H ((freeLetters p L).realize Q) else 0

theorem positiveTerm_eq (p : Matching w) (L : Letters (derivatives odd H) l)
    (Q : Jets (Fin (unused p).card) H) :
    positiveTerm p L Q = remove odd H ((freeLetters p L).realize Q) := by
  rw [positiveTerm]
  split
  · rfl
  · rename_i h
    exact (remove_empty _ (by rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]) _).symm

namespace PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (P : Jets (Fin l) H) (c : ℂ)

theorem bracket_positive (hw : Monotone w) (hd : 0 < H+T) :
    G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c) hw hd
      (inputWord G.odd w a P) =
    (totalsOp G.odd H).mkQ (∑ p : Matching w,
      (c ^ loops (n+1) p.val.card * (diagonal (H+T) (n+1) *
        wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p)) •
          positiveTerm p (G.fields.letters a) (wickJet p T P)) := by
  rw [bracket_word, wickBracket, LinearMap.sum_apply, map_sum (remove _ _)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wickTerm_apply, ← map_pow, ← Algebra.smul_def, map_smul, map_smul,
    positiveTerm_eq, smul_smul]
  rfl

variable (w)

/-- The polarized sum with vacuum terms omitted at both stages. -/
def positiveSquare : Op G.odd H :=
  let s := oddPlaces G.odd a
  ∑ B : Finset (Fin (n+1)), ∑ x : Inside w B,
    if ∃ i ∈ unused x.val, w i ∈ B then
      ∑ y : Outside B x.val,
        if acceptsPair B H T (fun _ F => F.Laman H T) x y then
          let p := glue B ⟨x,y⟩
          (c ^ loops B.card x.val.val.card) •
            ((c ^ loops (Bᶜ.card + 1) y.val.val.card) •
              (nestedFactor s (G.fields.coeff a) B x y (H+T) •
                positiveTerm p (G.fields.letters a)
                  (direct B (freeOwner p) (graph p) T (arrange p P))))
        else 0
    else 0

theorem positiveSquare_eq :
    G.positiveSquare w a P c = remove G.odd H
      (wickSum w (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) P T
        (algebraMap ℂ _ c)) := by
  unfold positiveSquare wickSum wickBlock
  dsimp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  split
  · refine Finset.sum_congr rfl fun y _ => ?_
    split
    · rw [← map_pow, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
        map_smul, map_smul, positiveTerm_eq]
    · rw [map_zero]
  · rename_i hx
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right (fun ha => hx (inner_survivor B x y ha)), map_zero]

/-- Comparison with both independently ordered Taylor sums. -/
theorem positiveSquare_class (hd : 0 < H+T) (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    (totalsOp G.odd H).mkQ (G.positiveSquare w a P c) =
      (totalsOp G.odd H).mkQ (remove G.odd H (polarizedSquare w (oddPlaces G.odd a)
        (G.fields.coeff a) (G.fields.letters a) P T (algebraMap ℂ _ c))) := by
  rw [positiveSquare_eq, ← project_mk, ← project_mk]
  exact congrArg (project G.odd H) (polarizedSquare_class w (oddPlaces G.odd a)
    (G.fields.coeff a) (G.fields.letters a) P hd hw (G.fields.pair_parity a)
      (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)).symm

theorem positiveSquare_zero (hd : 0 < H+T) (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    (totalsOp G.odd H).mkQ (G.positiveSquare w a P c) = 0 := by
  have hz := wickSum_zero w (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) P
    hd hw (G.fields.pair_parity a) (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)
  rw [positiveSquare_eq, ← project_mk, Submodule.mkQ_apply, hz, map_zero]

end PairingData

end Operator

end HTProof.Pairing
end
