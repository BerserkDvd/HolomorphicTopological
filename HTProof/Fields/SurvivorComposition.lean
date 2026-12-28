module

public import HTProof.Fields.SurvivorJets
public import HTProof.Fields.SurvivorSigns
public import HTProof.Fields.WickSum

/-!
# Substitution into the exterior Wick bracket

Layers F and D, statements F1 and D1. Sum over an inner matching
only. For each such choice the entire exterior sum is the ordinary
Wick bracket on the remaining letters. Its input at the marked
vertex is the first jet polynomial, with all exterior jets retained.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n l H T : ℕ} {w : Fin l → Fin (n+1)} (s : Finset (Fin l))
  (η : Edge l → ℂ) (B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)

def firstSign := signs (s.filter fun i => w i ∈ B) (grouped w) (grouped (rankOf x.val))

theorem survivor_signs (hw : Monotone w) :
    nestedSigns s w (rankOf (joined B x y)) B ((graph (joined B x y)).edgeSet B) =
      firstSign s B x * signs (freeOdd x.val s) (grouped (collapse B ∘ freeOwner x.val))
        (grouped (rankOf y)) := by
  rw [nestedSigns, pack_first B x y hw, firstSign]
  congr 1
  have he : (s.filter fun i =>
      rankOf (joined B x y) i ∉ marked ((graph (joined B x y)).edgeSet B)) =
      (freeOdd x.val s).map (freeLabel x.val).toEmbedding := by
    rw [Within.freeOdd_map]
    ext i
    simp [marked_iff]
  rw [he,signs,signs]
  simp only [Finset.prod_map, show ∀ i, (freeLabel x.val).toEmbedding i = freeLabel x.val i
    from fun _ => rfl, (freeLabel x.val).lt_iff_lt,input_second B x hw,pack_second]

def freePair (p : Matching w) : Edge (unused p).card → ℂ := η ∘ embedEdge (freeLabel p)

def firstFactor (d : ℕ) :=
  diagonal d B.card * firstSign s B x * ∏ e ∈ x.val.val, η e

theorem survivor_factor (hw : Monotone w) (d : ℕ) :
    nestedFactor s η B x (expand B x.val y) d =
      (thetaSign s w B * firstFactor s η B x d) *
        (diagonal d (Bᶜ.card+1) * wickFactor (freeOdd x.val s) (freePair η x.val) y) := by
  have he : ∏ e ∈ (expand B x.val y).val.val, η e = ∏ e ∈ y.val, freePair η x.val e :=
    Finset.prod_map _ _ _
  unfold nestedFactor
  dsimp only
  rw [he, ← show joined B x y = glue B ⟨x,expand B x.val y⟩ from rfl, survivor_signs s B x y hw,
    firstFactor,wickFactor]
  ring

variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A} (L : Letters d l)
  (P : Jets (Fin l) H)

theorem wickTerm_off {v : Fin l → Fin (n+1)} (q : Matching v) (hbar : A)
    (h : ¬((graph q).Connected ∧ (graph q).Laman H T)) :
    wickTerm q s η L hbar T P = 0 := by
  have hz {m : ℕ} (F : Graph (n+1) m) (r : Fin (unused q).card → Fin (n+1))
      (R : Jets (Letter m (Fin (unused q).card)) H) (h : ¬(F.Connected ∧ F.Laman H T)) :
      applyI F T r R = 0 := by
    cases m <;> simp [applyI,h]
  rw [wickTerm_apply,hz _ _ _ h,map_zero,smul_zero,mul_zero]

def allowedFirst (H T : ℕ) := x.val.val.Nonempty ∧ (insideGraph B x).Laman H T

theorem accepts_expand_iff :
    acceptsPair B H T (fun _ F => F.Laman H T) x (expand B x.val y) ↔
      allowedFirst B x H T ∧ ((graph y).Connected ∧ (graph y).Laman H T) := by
  unfold acceptsPair allowedFirst
  dsimp only
  rw [expand_graph B x.val y (fun _ F => F.Connected),
    expand_graph B x.val y (fun _ F => F.Laman H T), and_assoc]

def nextBracket (T : ℕ) (hbar : A) :=
  wickBracket (collapse B ∘ freeOwner x.val) (freeOdd x.val s)
    (freePair η x.val) (freeLetters x.val L) hbar T (firstJet B x T P)

variable (w) in
def substitutedBlock (T : ℕ) (hbar : A) (B : Finset (Fin (n+1))) : A :=
  ∑ x : Inside w B,
    if allowedFirst B x H T then
      hbar ^ loops B.card x.val.val.card *
        ((thetaSign s w B * firstFactor s η B x (H+T)) • nextBracket s η B x L P T hbar)
    else 0

variable (w) in
def substitutedSum (T : ℕ) (hbar : A) : A :=
  ∑ B, substitutedBlock w s η L P T hbar B

theorem substitutedBlock_eq (hw : Monotone w) (T : ℕ) (hbar : A) (C : Finset (Fin (n+1))) :
    substitutedBlock w s η L P T hbar C = wickBlock w s η L P T hbar C := by
  rw [substitutedBlock,wickBlock]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (survivorEquiv C a.val)]
  split
  · rename_i ha
    rw [nextBracket, wickBracket, LinearMap.sum_apply, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [show survivorEquiv C a.val b = expand C a.val b from rfl, accepts_expand_iff,
      ha, true_and]
    split
    · rw [expand_card, survivor_factor _ _ _ _ _ hw, show glue C ⟨a,survivorEquiv C a.val b⟩ =
          joined C a b from rfl, direct_realize C a b ha.1,
        wickTerm_apply, ← mul_smul_comm, mul_smul (thetaSign _ _ _ * firstFactor _ _ _ _ _)]
      rfl
    · rename_i h
      rw [wickTerm_off _ _ _ _ _ _ h,smul_zero,mul_zero]
  · rename_i ha
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    exact ite_eq_right fun h => ha ((accepts_expand_iff C a b).mp h).1

theorem substitutedSum_eq (hw : Monotone w) (T : ℕ) (hbar : A) :
    substitutedSum w s η L P T hbar = wickSum w s η L P T hbar := by
  exact Finset.sum_congr rfl fun C _ => substitutedBlock_eq _ _ _ _ hw T hbar C

theorem substitutedSum_zero (hm : Monotone w) (hd : 0 < H+T) (hw : Parity s w (H+T))
    (hp : PairParity s η (H+T)) (hbar : A) (hh : ∀ i, d.D i hbar = 0) :
    (outputDerivatives d).mkQ (substitutedSum w s η L P T hbar) = 0 := by
  rw [substitutedSum_eq _ _ _ _ hm]
  exact wickSum_zero w s η L P hd hw hp hbar hh

end HTProof.Pairing
end
