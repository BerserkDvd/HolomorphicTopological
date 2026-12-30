module

public import HTProof.Strings.WordLetters
public import HTProof.Uniform.DefectFields

/-!
# Uniform couplings with few letters of a kind

Layer F, for statement M6 of `SPEC.md`, section 8. Let some of the fields have the kind `K`, for example the momenta.
The uniform couplings with at most `n` letters of the kind `K` in each product of words are `fewCouplings`. For `n ≤ 1`
they are the sums of families of letters with a permutation with the same property (`exists_family_few`). On a defect
the letters of the kind `K` are the restrictions of the letters of the bulk of this kind (`wallKind`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open scoped Classical

section Few

variable {ι A R : Type} [Ring R] [Algebra ℂ R]

/-- **The uniform couplings with at most `n` letters of the kind `K`**, for example of momenta: the combinations as in
`couplings` in which every product of words has at most `n` letters of the kind `K`. -/
def fewCouplings (odd : ι → Bool) (q : Types ι A) (H : ℕ) (P : Parameters R) (free K : ι → Prop) (n d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Coeff A R) :=
  Submodule.span ℂ {y | ∃ (L : List (List (Jet ι H))) (t : ℕ) (c : Coeff A R),
    L ≠ [] ∧ (∀ w ∈ L, (letterTypes q H).IsClosed w) ∧ (c ∈ Coeff.ideal A P ∨ ∀ w ∈ L, ∀ j ∈ w, free j.1) ∧
    Coeff.parity A P c = (-1 : ℂ) ^ t • c ∧ (-1 : ℂ) ^ ((L.map (deg (letterOdd odd H))).sum + t) = (-1 : ℂ) ^ d ∧
    (L.map fun w => w.countP fun j => K j.1).sum ≤ n ∧ y = wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c}

variable {odd : ι → Bool} {q : Types ι A} {H : ℕ} {P : Parameters R} {free K : ι → Prop} {n d : ℕ}

theorem fewCouplings_le : fewCouplings odd q H P free K n d ≤ couplings odd q H P free d :=
  Submodule.span_mono fun _ ⟨L, t, c, h0, h1, h2, h3, h4, _, h5⟩ => ⟨L, t, c, h0, h1, h2, h3, h4, h5⟩

theorem fewCouplings_mono {m : ℕ} (h : n ≤ m) : fewCouplings odd q H P free K n d ≤ fewCouplings odd q H P free K m d :=
  Submodule.span_mono fun _ ⟨L, t, c, h0, h1, h2, h3, h4, h6, h5⟩ => ⟨L, t, c, h0, h1, h2, h3, h4, h6.trans h, h5⟩

/-- A product of closed words with at most `n` letters of the kind `K` and with an even coefficient in the ideal. -/
theorem words_few {L : List (List (Jet ι H))} (h0 : L ≠ []) (h1 : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (hd : (-1 : ℂ) ^ (L.map (deg (letterOdd odd H))).sum = (-1) ^ d)
    (hn : (L.map fun w => w.countP fun j => K j.1).sum ≤ n) {c : Coeff A R} (hc : c ∈ Coeff.ideal A P)
    (he : Coeff.parity A P c = c) : wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c ∈ fewCouplings odd q H P free K n d :=
  Submodule.subset_span ⟨L, 0, c, h0, h1, .inl hc, by rw [he, pow_zero, one_smul], by rw [add_zero, hd], hn, rfl⟩

/-- A product of closed words, each with at most one letter of the kind `K`, as letters with a permutation. -/
theorem exists_traceWord_stops (K : ι → Prop) (L : List (List (Jet ι H))) (h0 : L ≠ [])
    (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w) (hT : ∀ w ∈ L, w.countP (fun j => K j.1) ≤ 1) :
    ∃ (X : TraceWord q H) (n : ℕ), OneStop (fun s => K (X.label s)) X.next ∧ X.words = L.length ∧
      stops (fun s => K (X.label s)) = (L.map fun w => w.countP fun j => K j.1).sum ∧
        X.degree odd = (L.map (deg (letterOdd odd H))).sum ∧ (∀ s, ∃ w ∈ L, ∃ m, (X.label s, m) ∈ w) ∧
          wordClass odd H (wordProduct _ L) = (-1 : ℂ) ^ n • X.class' odd := by
  obtain ⟨k, j, π, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_permutation_stops (letterOdd odd H) (letterTypes q H)
    (fun j => K j.1) L hL hT
  have hk : 0 < k := by
    by_contra h8
    obtain rfl : k = 0 := by omega
    exact absurd h2.symm (by rw [cycleCount]; exact fun h9 => h0 (List.length_eq_zero_iff.mp h9))
  let p : Fin k × Fin H →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => (j x.1).2 x.2
  refine ⟨⟨⟨k, hk, fun s => (j s).1, separate p⟩, π, h1⟩, n, h6, h2, h7, ?_, fun s => ?_, ?_⟩
  · rw [← h3]
    exact card_oddPlaces _
  · obtain ⟨w, hw, hs⟩ := h4 s
    exact ⟨w, hw, (j s).2, hs⟩
  · rw [h5, map_smul]
    refine congrArg (_ • ·) ?_
    change _ = traceClass odd H (fun s => (j s).1) π (jetClass k H (tensorJets (separate p)))
    rw [traceClass_apply, tensor_separate, traces_monomial, one_smul]
    rfl

/-- **The families for such couplings**, if at most one letter in each product of words has the kind `K`. -/
theorem exists_family_few (hn : n ≤ 1) {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ fewCouplings odd q H P free K n d) : ∃ f : TraceFamily q H (Coeff A R), f.Good odd P free d ∧
      f.sum odd = y ∧ ∀ i, stops (fun s => K ((f.word i).label s)) ≤ n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, t, c, h0, h1, h5, h6, h7, h8, rfl⟩ := hy
    have h9 (w) (hw : w ∈ L) : w.countP (fun j => K j.1) ≤ 1 :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hw)).trans (h8.trans hn)
    obtain ⟨X, m, -, -, h2, h3, h4, h10⟩ := exists_traceWord_stops (odd := odd) K L h0 h1 h9
    refine ⟨.single X t ((-1 : ℂ) ^ m • c), fun _ => ⟨?_, ?_, ?_⟩, ?_, fun _ => h2.trans_le h8⟩
    · change (-1 : ℂ) ^ (X.degree odd + t) = _
      rw [h3, h7]
    · change Coeff.parity A P ((-1 : ℂ) ^ m • c) = (-1 : ℂ) ^ t • (-1 : ℂ) ^ m • c
      rw [map_smul, h6, smul_comm]
    · refine h5.imp (fun h => Submodule.smul_mem _ _ h) fun h s => ?_
      obtain ⟨w, hw, m, hm⟩ := h4 s
      exact h w hw _ hm
    · rw [TraceFamily.sum_single, h10, tmul_smul, smul_tmul']
  | zero => exact ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩, fun i => i.elim,
    by simp [TraceFamily.sum], fun i => i.elim⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, h1, rfl, h2⟩ := hx
    obtain ⟨g', h4, rfl, h5⟩ := hy
    exact ⟨g.add g', h1.add h4, TraceFamily.sum_add g g', Sum.forall.mpr ⟨h2, h5⟩⟩
  | smul z x _ hx =>
    obtain ⟨g, h1, rfl, h2⟩ := hx
    refine ⟨g.map (z • ·), h1.smul z, ?_, h2⟩
    rw [TraceFamily.sum, TraceFamily.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => tmul_smul z _ _

end Few

/-- The kind of a letter on a defect: the restrictions of the fields of the bulk of the kind `K`. -/
def wallKind {ι κ : Type} {r : ℕ} (K : ι → Prop) : Label ι κ r → Prop := Sum.elim (fun c => K c.1) fun _ => False

end HTProof.Uniform
end
