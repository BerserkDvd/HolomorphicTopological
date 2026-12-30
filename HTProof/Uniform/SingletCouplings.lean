module

public import HTProof.Uniform.SingletValues

/-!
# Uniform couplings with fields without indices

Layer F, for statement M8 of `SPEC.md`, section 8. Let `o` be the type of the fields without indices, the singlets. The
uniform couplings with singlets (`singletCouplings`) are the combinations of products of closed words in which every
singlet is a word of its own. Their coefficients do not contain the variable `ν_o`, and for a single singlet without
other words the coefficient has no constant term, because its value would have the factor `1/κ`.

* `mem_singletCouplings_iff`: they are the sums of families of letters with a permutation (`TraceFamily.Singlet`).
* `singletValue_mem`: the values are couplings.
* `atOne_bracket_mem`: the brackets at `ν_o = 1` are again of this form. If a single singlet remains, the graph has a
  handle or a closed index line, or one of the vertices is again a single singlet.
* `singlet_eq_zero_of_values`: a uniform coupling with singlets is zero if its values are zero for all finite sets of
  indices with one index of the type `o` and for all complex `κ ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν R : Type} [Ring R] [Algebra ℂ R]

/-- **The uniform couplings with fields without indices**, of the parity `d`: the combinations of products of closed
words `w ∈ L`, with `L ≠ []`, in which every singlet is a word of its own, with coefficients `c` such that the
parities of the words and of `c` add up to `d`. The coefficient `c` does not contain the variable `ν_o`. If there is
only one word, a singlet, it has no constant term. It is in the ideal of the parameters, or all letters of the words
are free. -/
def singletCouplings (odd : ι → Bool) (q : Types ι A) (o : A) (H : ℕ) (P : Parameters R) (free : ι → Prop) (d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Coeff A R) :=
  Submodule.span ℂ {y | ∃ (L : List (List (Jet ι H))) (t : ℕ) (c : Coeff A R),
    L ≠ [] ∧ (∀ w ∈ L, (letterTypes q H).IsClosed w) ∧ (∀ w ∈ L, (∃ j ∈ w, q.src j.1 = o) → w.length = 1) ∧
    Coeff.atOne o c = c ∧ (∀ j, L = [[j]] → q.src j.1 = o → Coeff.constant c = 0) ∧
    (c ∈ Coeff.ideal A P ∨ ∀ w ∈ L, ∀ j ∈ w, free j.1) ∧ Coeff.parity A P c = (-1 : ℂ) ^ t • c ∧
    (-1 : ℂ) ^ ((L.map (deg (letterOdd odd H))).sum + t) = (-1 : ℂ) ^ d ∧
    y = wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c}

variable {odd : ι → Bool} {q : Types ι A} {o : A} {H : ℕ} {P : Parameters R} {free : ι → Prop} {d : ℕ}

theorem singletCouplings_le : singletCouplings odd q o H P free d ≤ couplings odd q H P free d :=
  Submodule.span_mono fun _ ⟨L, t, c, h0, h1, _, _, _, h2, h3, h4, h5⟩ => ⟨L, t, c, h0, h1, h2, h3, h4, h5⟩

/-- If there is only one word and it contains a singlet, the exponent is one. -/
theorem Alone.exponent_one {k : ℕ} {c : Fin k → A} {π : Perm (Fin k)} (h : Alone o c π) (h1 : cycleCount π = 1)
    {s : Fin k} (hs : c s = o) : exponent o c π = 1 := by
  have h2 := h.le
  have h3 : 0 < singlets o c := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  rw [exponent, h1]
  omega

/-- The words along a permutation which fixes the singlets are uniform couplings with singlets. -/
theorem singlet_traces_mem {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (hi : Alone o (q.src ∘ i) π) (Q : Jets (Fin k) H) {t : ℕ} {c : Coeff A R}
    (h1 : (-1 : ℂ) ^ ((oddPlaces odd i).card + t) = (-1 : ℂ) ^ d) (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c)
    (h3 : c ∈ Coeff.ideal A P ∨ ∀ s, free (i s)) (h4 : Coeff.atOne o c = c)
    (h5 : exponent o (q.src ∘ i) π = 1 → Coeff.constant c = 0) :
    traceClass odd H i π (jetClass k H Q) ⊗ₜ[ℂ] c ∈ singletCouplings odd q o H P free d := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial p z =>
    rw [traceClass_apply, traces_monomial, map_smul, ← smul_tmul']
    refine Submodule.smul_mem _ z ?_
    let j (s : Fin k) : Jet ι H := (i s, fun a => p (s, a))
    obtain ⟨L, n, h6, h7, h8, h9, h10, h11⟩ := closed_words_alone (letterOdd odd H) (letterTypes q H)
      (fun j => q.src j.1 = o) j π h hi
    rw [show traceMonomial i π p = cycleProduct (letterOdd odd H) π fun s => [j s] from rfl, h10, map_smul,
      ← smul_tmul']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, t, c, ?_, h6, h11, h4, fun j' hL hj' => h5 ?_,
      h3.imp id fun h12 w hw j' hj' => ?_, h2, ?_, rfl⟩)
    · rintro rfl
      exact absurd h7.symm (cycleCount_pos hk π).ne'
    · obtain ⟨s, hs⟩ := h9 [j'] (hL ▸ List.mem_singleton.mpr rfl) j' (List.mem_singleton.mpr rfl)
      refine hi.exponent_one (by rw [← h7, hL, List.length_singleton]) (s := s) ?_
      rw [hs] at hj'
      exact hj'
    · obtain ⟨s, rfl⟩ := h9 w hw j' hj'
      exact h12 s
    · rw [h8, ← h1, card_oddPlaces]

/-- **The uniform couplings with singlets are the sums of families** of letters with a permutation which fixes the
singlets. -/
theorem mem_singletCouplings_iff {y : Classes odd H ⊗[ℂ] Coeff A R} : y ∈ singletCouplings odd q o H P free d ↔
    ∃ f : TraceFamily q H (Coeff A R), f.Good odd P free d ∧ f.Singlet o ∧
      (∀ i, Coeff.atOne o (f.coeff i) = f.coeff i) ∧ f.sum odd = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, t, c, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := hy
      obtain ⟨X, n, h8, h9, h10, h11, h12, h13⟩ := exists_traceWord_alone (odd := odd) (fun i => q.src i = o) L h0 h1 h2
      have hX : X.Alone o := h13
      refine ⟨.single X t ((-1 : ℂ) ^ n • c), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨hX, hX.exponent_pos X.pos, fun h14 => ?_⟩, fun _ => ?_, ?_⟩
      · change (-1 : ℂ) ^ (X.degree odd + t) = _
        rw [h9, h7]
      · change Coeff.parity A P ((-1 : ℂ) ^ n • c) = (-1 : ℂ) ^ t • (-1 : ℂ) ^ n • c
        rw [map_smul, h6, smul_comm]
      · refine h5.imp (fun h => Submodule.smul_mem _ _ h) fun h s => ?_
        obtain ⟨w, hw, m, hm⟩ := h10 s
        exact h w hw _ hm
      · -- there is only one letter, a singlet
        obtain ⟨h15, h18, h16⟩ := hX.single X.pos h14
        change Coeff.constant (Coeff.atOne o ((-1 : ℂ) ^ n • c)) = 0
        rw [map_smul, map_smul, h3]
        refine smul_eq_zero_of_right _ ?_
        have h17 : L.length = 1 := h8.symm.trans h18
        obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h17
        rw [h15, List.map_singleton, List.sum_singleton] at h12
        obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp h12.symm
        obtain ⟨w, hw, m, hm⟩ := h10 ⟨0, X.pos⟩
        rw [List.mem_singleton] at hw
        subst hw
        rw [List.mem_singleton] at hm
        refine h4 j rfl ?_
        rw [← hm]
        exact h16 ⟨0, X.pos⟩
      · change Coeff.atOne o ((-1 : ℂ) ^ n • c) = (-1 : ℂ) ^ n • c
        rw [map_smul, h3]
      · rw [TraceFamily.sum_single, h11, tmul_smul, smul_tmul']
    | zero => exact ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, by simp [TraceFamily.sum]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, h1, h2, h3, rfl⟩ := hx
      obtain ⟨g, h4, h5, h6, rfl⟩ := hy
      exact ⟨f.add g, h1.add h4, Sum.forall.mpr ⟨h2, h5⟩, Sum.forall.mpr ⟨h3, h6⟩, TraceFamily.sum_add f g⟩
    | smul z x _ hx =>
      obtain ⟨f, h1, h2, h3, rfl⟩ := hx
      refine ⟨f.map (z • ·), h1.smul z, fun i => ⟨(h2 i).1, (h2 i).2.1, fun h => ?_⟩, fun i => ?_, ?_⟩
      · change Coeff.constant (Coeff.atOne o (z • f.coeff i)) = 0
        rw [map_smul, map_smul, (h2 i).2.2 h, smul_zero]
      · exact (map_smul _ _ _).trans (congrArg (z • ·) (h3 i))
      · rw [TraceFamily.sum, TraceFamily.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => tmul_smul z _ _
  · rintro ⟨f, h1, h2, h3, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨h4, h5, h6⟩ := h1 i
    exact singlet_traces_mem (f.word i).pos (f.word i).closed (h2 i).1 _ h4 h5 h6 (h3 i) fun h => by
      rw [← h3 i]
      exact (h2 i).2.2 h

/-! ## Values -/

section Values

variable {τ : I → A} {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I]

/-- **The parities and the coefficients of the value.** The parameters `P.atLoop ħ hħ` are those of `P` with the loop
parameter `ħ`, which can be any even element. -/
theorem TraceFamily.Good.expand_singlet {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) (N : A → ℕ)
    {κ : R} (hκ : P.parity κ = κ) {ħ : R} (hħ : P.parity ħ = ħ) :
    (f.expandWith e (f.singletCoeff o (P.evenCentral κ hκ) N)).Homogeneous F (P.atLoop ħ hħ) d ∧
      ∀ i, (f.expandWith e (f.singletCoeff o (P.evenCentral κ hκ) N)).coeff i ∈ P.ideal ∨
        ∀ s, ∃ x : Entry q τ, free x.1.1 ∧
          ((f.expandWith e (f.singletCoeff o (P.evenCentral κ hκ) N)).word i).label s = e.name x := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => (hf i.1).2.2.imp (fun h => ?_) fun h s => ⟨_, h s, rfl⟩⟩
  · rw [← (hf i.1).1]
    exact congrArg (fun k => (-1 : ℂ) ^ (k + f.parity i.1)) ((f.word i.1).degree_entry e i.2)
  · refine (singletWeight_parity P hκ _ _).trans ?_
    rw [(hf i.1).2.1, map_smul]
    rfl
  · exact singletWeight_mem P h

/-- The value of a uniform coupling without free letters is a coupling. -/
theorem singletValue_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P (fun _ => False) d)
    (N : A → ℕ) {κ : R} (hκ : P.parity κ = κ) :
    singletValue o F e (P.evenCentral κ hκ) N y ∈ Operator.couplings P.parity F.odd H P.ideal d := by
  obtain ⟨f, hf, rfl⟩ := mem_couplings_iff.mp hy
  obtain ⟨h1, h2⟩ := hf.expand_singlet (o := o) F e N hκ hκ
  rw [f.singletValue_sum]
  refine Family.value_mem (P := P.atLoop κ hκ) h1 fun i => (h2 i).resolve_right fun h => ?_
  obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expandWith e _).word i).pos⟩
  exact hx

end Values

/-! ## The bracket at `ν_o = 1` -/

section Bracket

variable {T n : ℕ} {G : PairingData ι H T} (hs : SingletType q o)

/-- If a letter remains and the graph is connected, the coefficient at `ν_o = 1` has no constant term, if the remaining
letters are a single singlet. The coefficients at the vertices are allowed. -/
theorem constant_matching (x : Fin (n + 1) → TraceWord q H) (p : Matching (owner (lists x)))
    (hx : ∀ v, (x v).Alone o) {c : Fin (n + 1) → Coeff A R} (hc : ∀ v, Allowed o ((x v).exponent o) (c v))
    (hs : SingletType q o) (ho : ∀ e ∈ p.val, q.src (labels (lists x) (ofLex e).1) =
      q.tgt (labels (lists x) (ofLex e).2) ∧ q.tgt (labels (lists x) (ofLex e).1) =
        q.src (labels (lists x) (ofLex e).2)) (hp : (graph p).Connected) (f t : Fin (n + 1) → ℕ)
    (h : exponent o (q.src ∘ labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) = 1) :
    Coeff.constant (Coeff.atOne o (tupleSurface x p R * collect f t c Finset.univ)) = 0 := by
  let σ := nextAll x
  let a := labels (lists x)
  have h1 : 2 * (n + 1) + exponent o (q.src ∘ a ∘ freeLabel p) (newWords p σ) + (4 * genus p σ +
      2 * Fintype.card (OtherLine p σ q o a)) = 2 + 2 * loops (n + 1) p.val.card + ∑ v, (x v).exponent o :=
    exponent_matching p σ hs ho (alone_nextAll hx) (sum_exponent hx) (owner_nextAll x) (owner_surjective x) hp
  rw [h] at h1
  rw [map_mul, map_mul]
  by_cases h2 : ∃ v, (x v).exponent o = 1
  · obtain ⟨v, hv⟩ := h2
    have h3 : Coeff.constant (Coeff.atOne o (collect f t c Finset.univ)) = 0 := by
      rw [collect_map, collect_map]
      exact collect_of_zero f t (Finset.mem_univ v) ((hc v).2 hv)
    rw [h3, mul_zero]
  · push Not at h2
    have h3 : ∑ _v : Fin (n + 1), 2 ≤ ∑ v, (x v).exponent o :=
      Finset.sum_le_sum fun v _ => Nat.lt_of_le_of_ne (hc v).1 (h2 v).symm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    -- the surface has a handle or a closed index line
    have h4 : 0 < genus p σ ∨ 0 < Fintype.card (OtherLine p σ q o a) := by omega
    have h5 : Coeff.constant (Coeff.atOne o (tupleSurface x p R)) = 0 := by
      rw [tupleSurface, surface, Coeff.atOne_tmul, Coeff.constant_tmul]
      refine smul_eq_zero_of_left ?_ _
      rw [map_mul, map_mul, map_pow, map_pow, map_prod, map_prod, MvPolynomial.aeval_X, ite_eq_right (by simp),
        MvPolynomial.aeval_X]
      rcases h4 with h4 | h4
      · rw [zero_pow h4.ne', zero_mul]
      · obtain ⟨⟨c, hc'⟩⟩ := Fintype.card_pos_iff.mp h4
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
        rw [MvPolynomial.aeval_X, ite_eq_right fun h => hc' (Option.some_injective _ h), MvPolynomial.aeval_X]
    rw [h5, zero_mul]

include hs in
/-- **The bracket at `ν_o = 1` is a uniform coupling with singlets** of the opposite parity, if the free letters are not
paired. -/
theorem atOne_bracket_mem (ε : ℂ) (hd : 0 < H + T) (hq : Opposite q G) (hfree : ∀ i j, G.pair i j ≠ 0 → ¬free i)
    (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (h1 : ∀ v, (-1 : ℂ) ^ ((x v).degree G.odd + t v) = (-1 : ℂ) ^ (H + T))
    (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v)
    (h3 : ∀ v, c v ∈ Coeff.ideal A P ∨ ∀ s, free ((x v).label s)) (hx : ∀ v, (x v).Alone o)
    (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) : (Coeff.atOne o).toLinearMap.lTensor _ (bracket G ε x t c) ∈
      singletCouplings G.odd q o H P (fun _ => False) (H + T + 1) := by
  rw [bracket, map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  let a := labels (lists x)
  by_cases h0 : G.output a 1 p (tensorJets (jets (lists x))) = 0
  · rw [bracketTerm, G.output_scale, h0, smul_zero, map_zero, zero_tmul, map_zero]
    exact zero_mem _
  have h0' := h0
  rw [output_shape] at h0'
  have hz := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_smul h0')
  obtain ⟨⟨hp, hL, hk⟩, hcl⟩ := output_ne_zero hq x p h0
  obtain ⟨Q, hQ⟩ : ∃ Q, jetClass (unused p).card H Q = G.output a ε p (tensorJets (jets (lists x))) :=
    Submodule.mkQ_surjective _ _
  rw [bracketTerm, ← hQ, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
  refine singlet_traces_mem (t := ∑ v, t v) (Finset.card_pos.mpr hk) hcl
    (alone_newWords p (nextAll x) (alone_nextAll hx)) Q ?_ ?_ (.inl (Coeff.atOne_mem_ideal P o ?_))
      (Coeff.atOne_atOne o _) fun h => constant_matching x p hx hc hs (fun e he => hq _ _ (hz e he))
        (hL.connected hd (Finset.card_pos.mpr hp)) _ _ h
  · refine G.output_parity a t hd p _ ?_ h0
    rw [JetWord.count_owner]
    exact h1
  · rw [Coeff.parity_atOne, map_mul, parity_surface, reflect_collect _ _ _ _ h2, mul_smul_comm, map_smul]
  · refine Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ ?_)
    obtain ⟨e, he⟩ := hp
    exact ⟨owner (lists x) (ofLex e).1, (h3 _).resolve_right fun h4 => hfree _ _ (hz e he) (h4 _)⟩

include hs in
/-- The sum over the graphs at `ν_o = 1` is a uniform coupling with singlets. -/
theorem TraceFamily.Singlet.eta_mem {f : TraceFamily q H (Coeff A R)} (hf' : f.Singlet o)
    (hf : f.Good G.odd P free (H + T)) (hd : 0 < H + T) (hq : Opposite q G)
    (hfree : ∀ i j, G.pair i j ≠ 0 → ¬free i) (ε : ℂ) (N : ℕ) :
    (Coeff.atOne o).toLinearMap.lTensor _ (f.eta G ε N) ∈
      singletCouplings G.odd q o H P (fun _ => False) (H + T + 1) := by
  rw [TraceFamily.eta, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul, map_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ => atOne_bracket_mem hs ε hd hq hfree _ _ _
    (fun v => (hf (u v)).1) (fun v => (hf (u v)).2.1) (fun v => (hf (u v)).2.2) (fun v => (hf' (u v)).1)
      fun v => (hf' (u v)).2)

end Bracket

/-! ## Faithfulness -/

section Faithful

/-- **Indices for given letters.** For every function `N` with finitely many changes there are finitely many indices,
`N a` of the type `a`, and among them one for each of the given letters. Letters of other types than `o` have different
indices. The letters of the type `o` have the same index, the only one of this type. -/
theorem exists_singletIndices {k : ℕ} (c : Fin k → A) (N : A → ℕ) (h0 : N o = 1)
    (h : ∀ a, a ≠ o → Nat.card {s // c s = a} ≤ N a) (hN : {a | N a ≠ Nat.card {s // c s = a}}.Finite) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → A) (r : Fin k → I),
      (∀ s s', c s ≠ o → r s = r s' → s = s') ∧ (∀ s, τ (r s) = c s) ∧ sizes τ = N := by
  let m (a : A) : ℕ := if a = o then 0 else N a - Nat.card {s // c s = a}
  let B := hN.toFinset
  let I := {s // c s ≠ o} ⊕ Unit ⊕ Σ a : B, Fin (m a)
  let τ : I → A := Sum.elim (fun s => c s.1) (Sum.elim (fun _ => o) fun x => x.1)
  let r (s : Fin k) : I := if hs : c s ≠ o then .inl ⟨s, hs⟩ else .inr (.inl ())
  refine ⟨I, inferInstance, τ, r, fun s s' hs hr => ?_, fun s => ?_, funext fun a => ?_⟩
  · by_cases hs' : c s' ≠ o
    · simp only [r, dite_eq_left hs, dite_eq_left hs'] at hr
      exact congrArg Subtype.val (Sum.inl_injective hr)
    · simp only [r, dite_eq_left hs, dite_eq_right hs'] at hr
      exact absurd hr (by simp)
  · by_cases hs : c s ≠ o
    · simp only [r, dite_eq_left hs]
      rfl
    · simp only [r, dite_eq_right hs]
      exact (not_not.mp hs).symm
  · have h1 : Nat.card {x : Σ a : B, Fin (m a) // (x.1 : A) = a} = m a := by
      by_cases ha : a ∈ B
      · have e : {x : Σ a : B, Fin (m a) // (x.1 : A) = a} ≃ Fin (m a) :=
          (Equiv.subtypeEquivRight fun x => Subtype.ext_iff.symm).trans
            (Equiv.sigmaSubtype (α := B) (β := fun a => Fin (m a)) ⟨a, ha⟩)
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      · have h2 : IsEmpty {x : Σ a : B, Fin (m a) // (x.1 : A) = a} := ⟨fun x => ha (x.2 ▸ x.1.1.2)⟩
        have h3 : N a = Nat.card {s // c s = a} := by
          by_contra h4
          exact ha (hN.mem_toFinset.mpr h4)
        rw [Nat.card_of_isEmpty]
        change 0 = if a = o then 0 else N a - _
        rw [h3, Nat.sub_self, ite_self]
    have h2 : sizes τ a = Nat.card {s : {s // c s ≠ o} // c s.1 = a} + (Nat.card {_u : Unit // o = a} + m a) := by
      rw [sizes, Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
      exact congrArg (_ + ·) (congrArg (_ + ·) h1)
    rw [h2]
    by_cases ha : a = o
    · subst ha
      have h3 : IsEmpty {s : {s // c s ≠ a} // c s.1 = a} := ⟨fun s => s.1.2 s.2⟩
      have h4 : Nat.card {_u : Unit // a = a} = 1 := by simp
      rw [Nat.card_of_isEmpty, h4, h0]
      simp [m]
    · have h3 : IsEmpty {_u : Unit // o = a} := ⟨fun s => ha s.2.symm⟩
      have h4 : Nat.card {s : {s // c s ≠ o} // c s.1 = a} = Nat.card {s // c s = a} :=
        Nat.card_congr ⟨fun s => ⟨s.1.1, s.2⟩, fun s => ⟨⟨s.1, fun h => ha (s.2.symm.trans h)⟩, s.2⟩, fun _ => rfl,
          fun _ => rfl⟩
      have h5 : Nat.card {_u : Unit // o = a} = 0 := Nat.card_of_isEmpty
      rw [h5, h4, zero_add, show m a = N a - _ from ite_eq_right ha]
      exact Nat.add_sub_of_le (h a ha)

/-- The value of a coefficient without `ν_o` is, up to the powers of `κ`, that for the loop parameter `κ²`. -/
theorem singletWeight_number (P : Parameters R) (z : ℂ) {N N' : A → ℕ} (hN : ∀ a, a ≠ o → N a = N' a) {j : ℕ}
    {c : Coeff A R} (hc : Allowed o j c) (h1 : Coeff.atOne o c = c) :
    z ^ 2 • singletWeight (P.evenCentral _ (P.parity.commutes z)) N o j c =
      z ^ j • Coeff.value (P.atNumber (z ^ 2)) N' c := by
  let κ := P.evenCentral _ (P.parity.commutes z)
  have h2 (m : ℕ) (x : R) : (κ : R) ^ m * x = z ^ m • x := by
    change algebraMap ℂ R z ^ m * x = _
    rw [← map_pow, ← Algebra.smul_def]
  -- both values at `ħ² = z⁴` and `ν_a = N_a z²` are homomorphisms
  have h3 : powersAt κ (powersMap N o c) = Coeff.value (P.atNumber (z ^ 2)) N' (Coeff.atOne o c) := by
    refine DFunLike.congr_fun (f := (powersAt κ).comp (powersMap N o))
      (g := (Coeff.value (P.atNumber (z ^ 2)) N').comp (Coeff.atOne o)) (Algebra.TensorProduct.ext ?_ ?_) c
    · refine MvPolynomial.algHom_ext fun v => ?_
      change powersAt κ (powersMap N o (MvPolynomial.X v ⊗ₜ[ℂ] 1)) = Coeff.value _ N' (Coeff.atOne o (_ ⊗ₜ[ℂ] 1))
      rw [powersMap_tmul, Coeff.atOne_tmul, powersAt_tmul, Coeff.value_tmul, powers, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, mul_one, mul_one]
      have h4 : (κ : R) = algebraMap ℂ R z := rfl
      cases v with
      | none =>
        rw [ite_eq_right (by simp), MvPolynomial.aeval_X, Option.elim_none, map_pow, Polynomial.aeval_X]
        change algebraMap ℂ R z ^ 4 = algebraMap ℂ R (z ^ 2) ^ 2
        rw [map_pow, ← pow_mul]
      | some a =>
        rw [Option.elim_some]
        by_cases ha : a = o
        · rw [ite_eq_left ha, ite_eq_left (by rw [ha]), map_one, map_one]
        · rw [ite_eq_right ha, ite_eq_right fun h => ha (Option.some_injective _ h), MvPolynomial.aeval_X, map_mul,
            map_natCast, map_pow, Polynomial.aeval_X, hN a ha]
          change ((N' a : Subalgebra.center ℂ R) : R) * (κ : R) ^ 2 =
            ((N' a : Subalgebra.center ℂ R) : R) * algebraMap ℂ R (z ^ 2)
          rw [h4, map_pow]
    · refine AlgHom.ext fun r => ?_
      change powersAt κ (powersMap N o (1 ⊗ₜ[ℂ] r)) = Coeff.value _ N' (Coeff.atOne o (1 ⊗ₜ[ℂ] r))
      rw [powersMap_tmul, Coeff.atOne_tmul, powersAt_tmul, Coeff.value_tmul]
      simp only [map_one]
  obtain ⟨d, hd⟩ := hc.exists_divided N
  have h4 := congrArg (powersAt κ) hd
  rw [map_mul, map_mul, powersAt_monomial, powersAt_monomial, h2, h2, h3, h1] at h4
  rw [singletWeight_eq hd, h4]

/-- **M5 with singlets, for sums of words.** If the value is zero for all finite sets of indices with one index of the
type `o` and for all complex `κ ≠ 0`, the sum of products of words is zero modulo total derivatives. The entries can
have any names. -/
theorem TraceFamily.singlet_sum_eq_zero {f : TraceFamily q H (Coeff A R)} (hf : f.Singlet o)
    (hf' : ∀ i, Coeff.atOne o (f.coeff i) = f.coeff i) (hs : SingletType q o) (P : Parameters R)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 → ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T)
      (e : Names q τ odd F.odd), ∀ z : ℂ, z ≠ 0 →
        singletValue o F e (P.evenCentral _ (P.parity.commutes z)) (sizes τ) (f.sum odd) = 0) : f.sum odd = 0 := by
  refine f.sum_eq_zero_of_coefficients fun k a π hc => ?_
  -- if the coefficient is not zero, the permutation fixes the singlets
  have h0 {i : f.Index} (h1 : (f.word i).coefficient odd a π ≠ 0) :
      Alone o (q.src ∘ a) π ∧ exponent o (q.src ∘ a) π = (f.word i).exponent o := by
    obtain ⟨ρ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h3 : (f.word i).label = a ∘ ρ ∧ ρ.permCongr (f.word i).next = π := by
      by_contra h3
      exact h2 (ite_eq_right h3)
    have h4 : (q.src ∘ (f.word i).label) ∘ ρ.symm = q.src ∘ a := by
      rw [h3.1]
      exact funext fun s => congrArg (q.src ∘ a) (ρ.apply_symm_apply s)
    refine ⟨fun s hs => ?_, by rw [← h4, ← h3.2, exponent_renumber]⟩
    rw [← h3.2, Equiv.permCongr_apply, (hf i).1 _ ((congrFun h4 s).trans hs), Equiv.apply_symm_apply]
  by_cases h1 : Alone o (q.src ∘ a) π
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [not_not.mp fun h2 => h1 (h0 h2).1, zero_tmul]
  let j := exponent o (q.src ∘ a) π
  refine Coeff.eq_zero_of_values P (fun t => Nat.card {s // (q.src ∘ a) s = t}) _ fun ħ N' hħ h2 h3 => ?_
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ħ two_pos
  have hz : z ≠ 0 := fun h => hħ (by rw [h, zero_pow two_ne_zero])
  -- the numbers of indices, with one index of the type `o`
  let N (t : A) : ℕ := if t = o then 1 else N' t
  have hN (t : A) (ht : t ≠ o) : N t = N' t := ite_eq_right ht
  obtain ⟨I, _, τ, r, hr, hr', hτ⟩ := exists_singletIndices (o := o) (q.src ∘ a) N (ite_eq_left rfl)
    (fun t ht => (h2 t).trans (hN t ht).ge) ((h3.union (Set.finite_singleton o)).subset fun t ht => by
      by_cases ht' : t = o
      · exact .inr ht'
      · exact .inl (by rwa [Set.mem_ofPred_eq, hN t ht'] at ht))
  obtain ⟨ν, T, F, e, hF⟩ := h I τ (by rw [hτ]; exact ite_eq_left rfl)
  let b : Fin k → ν := e.name ∘ entries hc ⟨r, hr'⟩
  have h4 := congrArg ((coefficient b F).rTensor R) (hF z hz)
  rw [map_zero, TraceFamily.sum, map_sum, map_sum] at h4
  have h5 (i : f.Index) : z ^ 2 • (coefficient b F).rTensor R (singletValue o F e
      (P.evenCentral _ (P.parity.commutes z)) (sizes τ) ((f.word i).class' odd ⊗ₜ[ℂ] f.coeff i)) =
        z ^ j • ((f.word i).coefficient odd a π ⊗ₜ[ℂ] Coeff.value (P.atNumber (z ^ 2)) N' (f.coeff i)) := by
    rw [TraceWord.class', singletValue_traceClass F e _ _ (f.word i).closed, traceSum_closed (f.word i).closed,
      map_sum]
    simp only [LinearMap.rTensor_tmul]
    rw [← TensorProduct.sum_tmul]
    have h6 : ∑ p : Typed τ (q.src ∘ (f.word i).label), coefficient b F
        (F.realizeClass (e.name ∘ entries (f.word i).closed p) (jetClass _ _ (tensorJets (f.word i).jet))) =
          (f.word i).coefficient odd a π := by
      refine sum_coefficient_of F e (f.word i) hc ⟨r, hr'⟩ fun ρ hρ h7 t => ?_
      by_cases ht : q.src (a t) = o
      · have h8 : (q.src ∘ (f.word i).label) (ρ.symm t) = o := by
          rw [Function.comp_apply, hρ, Function.comp_apply, Equiv.apply_symm_apply, ht]
        rw [(hf i).1 _ h8, Equiv.apply_symm_apply, h1 t ht]
      · refine (hr (π t) _ (fun h8 => ht ((hs _).mpr ((hc t).trans h8))) (h7 t).symm).symm
    rw [h6]
    by_cases h7 : (f.word i).coefficient odd a π = 0
    · rw [h7, zero_tmul, zero_tmul, smul_zero, smul_zero]
    · rw [← tmul_smul, ← tmul_smul, singletWeight_number P z (N' := N') (fun t ht => by rw [hτ, hN t ht]) (hf i).2
        (hf' i), ← (h0 h7).2]
  have h6 := congrArg (z ^ 2 • ·) h4
  simp only [Finset.smul_sum, h5, smul_zero] at h6
  rw [← Finset.smul_sum] at h6
  have h7 := (smul_eq_zero.mp h6).resolve_left (pow_ne_zero _ hz)
  rw [map_sum]
  simpa only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply] using h7

/-- **M5 with singlets.** A uniform coupling with singlets is zero if its values are zero for all finite sets of indices
with one index of the type `o` and for all complex `κ ≠ 0`. -/
theorem singlet_eq_zero_of_values {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ singletCouplings odd q o H P free d)
    (hs : SingletType q o) (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 → ∃ (ν : Type) (T : ℕ)
      (F : PairingData ν H T) (e : Names q τ odd F.odd), ∀ z : ℂ, z ≠ 0 →
        singletValue o F e (P.evenCentral _ (P.parity.commutes z)) (sizes τ) y = 0) : y = 0 := by
  obtain ⟨f, -, h1, h2, rfl⟩ := mem_singletCouplings_iff.mp hy
  exact f.singlet_sum_eq_zero h1 h2 hs P h

end Faithful

end HTProof.Uniform
end
