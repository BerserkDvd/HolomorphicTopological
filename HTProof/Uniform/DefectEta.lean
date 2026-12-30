module

public import HTProof.Defect.Theory
public import HTProof.Uniform.DefectBracket
public import HTProof.Uniform.Eta

/-!
# The vector field on the coupling of a defect

Layer D, for statement M6 of `SPEC.md`, section 8. For families of products of closed words, `f` in the bulk and `f'`
on the defect, `f.defectEta f'` is the sum over the graphs of section 7. It is the vector field of the theory on the
defect plus the sum over the tight graphs with vertices of both kinds. On uniform couplings `g` of the bulk and `δ` on
the defect it is `defectEta g δ`.

As in D12 the terms of `δ` with only letters of the bulk fields can have arbitrary coefficients (`DefectSpace`). The
number of the vertices of the graphs which contribute is bounded by `TraceFamily.vertexBound`. The bound does not
depend on the set of the indices.

* `defectEta_eq`: the sum over the graphs for every presentation of `g` and `δ` by words.
* `defectEta_ev`: the values for all finite sets of indices and all even `ħ`. By `defectEta_unique` this is the only
  map with these values.
* `defectSolution_iff`: `η_∞(g) = 0` and `η_(Y,∞)(g, δ) = 0` if and only if the values of `g` and `δ` define a theory
  with a defect for all finite sets of indices and all even `ħ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect (width)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι κ C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {R : Type} [Ring R] [Algebra ℂ R]

/-! ## Families of words -/

section Family

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))

/-- **The sum over the tight graphs with vertices of both kinds** and with fewer than `N` vertices. A graph with `n`
vertices has the factor `1/n!`, and the sum runs over all orders of the vertices. In `SPEC.md` the vertices in the bulk
come first, with the factor `1/(a! b!)`. -/
def TraceFamily.mixedEta (N : ℕ) : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → f.Index ⊕ f'.Index,
    ∑ p, defectTerm G A (marked e) ((jointTraces f f').word ∘ e) ((jointTraces f f').parity ∘ e)
      ((jointTraces f f').coeff ∘ e) p

/-- **The vector field on the coupling of the defect** for families of products of words: the vector field of the
theory on the defect plus the sum over the graphs with vertices of both kinds. -/
def TraceFamily.defectEta (N : ℕ) : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R :=
  f'.eta (theory G.odd A r) (loopSign (h+t)) N + (-1 : ℂ) ^ (h+t) • f.mixedEta G A f' N

/-- A number of vertices beyond which no graph contributes. -/
def TraceFamily.vertexBound (P : Parameters R) : ℕ := P.bound * (1 + Finset.univ.sup fun i => (f.word i).len) + 2

variable {G A} {f f'} {τ : I → C} [Fintype I]

/-- A sum over the tuples of words of both kinds in the entries of the matrices, as a sum over the tuples of products of
words without indices and over the indices. -/
theorem sum_jointIndex (P : Parameters R) {n : ℕ} {M : Type*} [AddCommMonoid M]
    (Θ : (Fin n → (f.expand (Names.self (τ := τ) G) P).Index ⊕ (f'.expand (Names.defect (τ := τ) G A) P).Index) → M) :
    ∑ e, Θ e = ∑ u : Fin n → f.Index ⊕ f'.Index,
      ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label),
        Θ fun v => jointIndex G A f f' P ⟨u v, y v⟩ := by
  refine ((Equiv.arrowCongr (Equiv.refl (Fin n)) (jointIndex (τ := τ) G A f f' P)).sum_comp Θ).symm.trans ?_
  exact sum_tuples (S := fun i => Typed τ ((q.sum q').src ∘ ((jointTraces f f').word i).label)) fun e =>
    Θ fun v => jointIndex G A f f' P (e v)

/-- The contribution of a tuple of words in the entries of the matrices, with given coefficients. -/
theorem etaTuple_joint_of (P : Parameters R) (ħ : R) (b : f.Index → R) (b' : f'.Index → R) (hc : 0 < r+s) {n : ℕ}
    (u : Fin (n + 1) → f.Index ⊕ f'.Index)
    (y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label)) :
    Finite.etaTuple (G := G.matrices q τ) (A := A.matrices q' τ) ħ (f.expandWith (Names.self G) b)
      (f'.expandWith (Names.defect G A) b') (masterOrientation h t r s) hc
        (fun v => jointIndex G A f f' P ⟨u v, y v⟩) =
    ∑ p, weightTerm (marked u) (G.matrices q τ) (A.matrices q' τ) (masterOrientation h t r s) ħ
      (fun v => ((jointTraces f f').word (u v)).entry (Names.joint G A) (y v)) ((jointTraces f f').parity ∘ u)
        (fun v => Sum.elim b b' (u v)) p := by
  have h1 (v : Fin (n + 1)) := jointFamily_with (τ := τ) (G := G) (A := A) f f' P b b' ⟨u v, y v⟩
  have h2 : marked (fun v => jointIndex (τ := τ) G A f f' P ⟨u v, y v⟩) = marked u :=
    Finset.filter_congr fun v _ => iff_of_eq (congrArg (· = true) (jointIndex_kind f f' P ⟨u v, y v⟩))
  refine (Finite.etaTuple_weight _ _ _ _ _ _).trans ?_
  have h3 {D D' : Finset (Fin (n + 1))} {W W' : Fin (n + 1) → JetWord (Entry q τ ⊕ Entry q' τ) (h+r)}
    {a a' : Fin (n + 1) → ℕ} {c c' : Fin (n + 1) → R}
      (hD : D = D') (hW : W = W') (ha : a = a') (hc : c = c') : ∑ p, weightTerm D (G.matrices q τ) (A.matrices q' τ)
        (masterOrientation h t r s) ħ W a c p = ∑ p, weightTerm D' (G.matrices q τ) (A.matrices q' τ)
          (masterOrientation h t r s) ħ W' a' c' p := by rw [hD, hW, ha, hc]
  exact h3 h2 (funext fun v => (h1 v).1) (funext fun v => (h1 v).2.1) (funext fun v => (h1 v).2.2)

/-- The contribution of a tuple of words in the entries of the matrices. -/
theorem etaTuple_joint (P : Parameters R) (hc : 0 < r+s) {n : ℕ} (u : Fin (n + 1) → f.Index ⊕ f'.Index)
    (y : ∀ v, Typed τ ((q.sum q').src ∘ ((jointTraces f f').word (u v)).label)) :
    Finite.etaTuple (G := G.matrices q τ) (A := A.matrices q' τ) P.hbar (f.expand (Names.self G) P)
      (f'.expand (Names.defect G A) P) (masterOrientation h t r s) hc (fun v => jointIndex G A f f' P ⟨u v, y v⟩) =
    ∑ p, weightTerm (marked u) (G.matrices q τ) (A.matrices q' τ) (masterOrientation h t r s) P.hbar
      (fun v => ((jointTraces f f').word (u v)).entry (Names.joint G A) (y v)) ((jointTraces f f').parity ∘ u)
        (fun v => P.hbar ^ (((jointTraces f f').word (u v)).words - 1) *
          Coeff.value P (sizes τ) ((jointTraces f f').coeff (u v))) p := by
  refine (etaTuple_joint_of P P.hbar _ _ hc u y).trans ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (fun c => weightTerm _ _ _ _ _ _ _ c p) (funext fun v => ?_)
  rcases u v with i | i <;> rfl

/-- The values of the sum over the graphs with vertices of both kinds. -/
theorem TraceFamily.value_mixedEta (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R) (hc : 0 < r+s) (N : ℕ) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (f.mixedEta G A f' N) =
      ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e, Finite.etaTuple (n := k + 1)
        (G := G.matrices q τ) (A := A.matrices q' τ) P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P)
          (masterOrientation h t r s) hc e := by
  rw [TraceFamily.mixedEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, sum_jointIndex]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ => ?_)
  refine Eq.trans (map_sum _ _ _) (Eq.trans ?_ (Finset.sum_congr rfl fun y _ => etaTuple_joint P hc u y).symm)
  exact Eq.trans (Finset.sum_congr rfl fun p _ => (value_defectTerm hq hq' P (marked u) ((jointTraces f f').word ∘ u)
    ((jointTraces f f').parity ∘ u) ((jointTraces f f').coeff ∘ u) p).symm) Finset.sum_comm

/-- **The values of the vector field** for families of products of words. -/
theorem TraceFamily.value_defectEta (hq : Opposite q G) (hq' : Opposite q' A) (P : Parameters R) (hd : 0 < h+t)
    (hc : 0 < r+s) (N : ℕ) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (f.defectEta G A f' N) =
      Finite.eta (G := G.matrices q τ) (A := A.matrices q' τ) P.hbar (f.expand (Names.self G) P)
        (f'.expand (Names.defect G A) P) hd hc N := by
  rw [TraceFamily.defectEta, map_add, map_smul, TraceFamily.value_mixedEta hq hq' P hc,
    f'.value_eta (loopSign (h+t)) (Names.defect G A) (Names.defect_respects G A) (opposite_theory hq') P hd N]
  rfl

/-! ### Parities and coefficients -/

variable {P : Parameters R}

omit [Fintype I] in
/-- The words of a polynomial with a coefficient are uniform couplings on the defect. -/
theorem traceOperator_mem {k m d : ℕ} (hk : 0 < k) {a : Fin k → ι ⊕ κ} {π : Equiv.Perm (Fin k)}
    (hπ : (q.sum q').Closed a π) (Q : Graph.Defect.Momenta k h r) {c : Coeff C R} (hc : c ∈ Coeff.ideal C P)
    (h1 : Coeff.parity C P c = (-1 : ℂ) ^ m • c)
    (h2 : (-1 : ℂ) ^ ((oddPlaces (Sum.elim G.odd A.odd) a).card + m) = (-1 : ℂ) ^ d) :
    traceOperator A a π hk G.odd Q ⊗ₜ[ℂ] c ∈
      couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun _ => False) d := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial e z =>
    rw [show MvPolynomial.monomial e z = z • (MvPolynomial.monomial e (1 : ℂ) : Graph.Defect.Momenta k h r) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, ← smul_tmul', traceOperator_monomial]
    refine Submodule.smul_mem _ z ?_
    split_ifs
    · refine traces_mem hk (fun s => (project_types _).2.trans ((hπ s).trans
        (project_types ((packed a hk e).label (π s))).1.symm)) _ ?_ h1 (.inl hc)
      rw [← h2]
      refine congrArg (fun n => (-1 : ℂ) ^ (Finset.card n + m)) (Finset.filter_congr fun s _ => ?_)
      change (theory G.odd A r).odd (project (a s, _)) = true ↔ _
      rcases a s with i | i <;> rfl
    · rw [zero_tmul]
      exact zero_mem _

omit [Fintype I] in
/-- The contribution of a matching is a uniform coupling on the defect of the parity `h + t + 1`. -/
theorem defectTerm_mem (hq : Opposite q G) (hq' : Opposite q' A) (hd : 0 < h+t) {n : ℕ} (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (h1 : Profile (degree (Sum.elim G.odd A.odd) ∘ lists x) u (width D h t r s))
    (h2 : ∀ v, Coeff.parity C P (c v) = (-1 : ℂ) ^ u v • c v) (h3 : Dᶜ.Nonempty → ∃ v, c v ∈ Coeff.ideal C P)
    (p : Matching (owner (lists x))) : defectTerm G A D x u c p ∈
      couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun _ => False) (h+t+1) := by
  unfold defectTerm
  dsimp only
  split_ifs with hp
  swap
  · exact zero_mem _
  let a := labels (lists x)
  let w := owner (lists x)
  by_cases hw : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (Pairing.Defect.Intrinsic.pair G A D w a) p = 0
  · rw [hw, mul_zero, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ (traceOperator_mem (m := ∑ v, u v) hp.2.1 ?_ _ ?_ ?_ ?_)
  · have h4 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)
    exact closed_newWords (closed_nextAll x) fun e he => opposite_jointPair hq hq' _ _ _
      (by rw [← pair_eq D w a (p.prop.ordered e he).ne]; exact h4 e he)
  · exact Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ (h3 hp.2.2.2.1))
  · rw [map_mul, parity_surface, reflect_collect _ _ _ _ h2, mul_smul_comm]
  · refine output_parity G A D a p hw hd hp.2.2.1 hp.2.2.2.2.1 u ?_
    rw [JetWord.count_owner]
    exact h1

omit [Fintype I] in
/-- The parities and the coefficients for a tuple of words of both kinds. If there is a word of the bulk, one of the
coefficients is in the ideal of the parameters. -/
theorem TraceFamily.Good.joint (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) {n : ℕ}
    (e : Fin (n + 1) → f.Index ⊕ f'.Index) :
    Profile (degree (Sum.elim G.odd A.odd) ∘ lists ((jointTraces f f').word ∘ e)) ((jointTraces f f').parity ∘ e)
        (width (marked e) h t r s) ∧
      (∀ v, Coeff.parity C P ((jointTraces f f').coeff (e v)) =
        (-1 : ℂ) ^ (jointTraces f f').parity (e v) • (jointTraces f f').coeff (e v)) ∧
        ((marked e)ᶜ.Nonempty → ∃ v, (jointTraces f f').coeff (e v) ∈ Coeff.ideal C P) := by
  refine ⟨?_, fun v => ?_, fun hu => ?_⟩
  · have h1 := words_profile (G := G) (A := A) (b := fun i => (f.word i).toJetWord) (u := f.parity)
      (y := fun i => (f'.word i).toJetWord) (v := f'.parity) (fun i => (hf i).1) (fun i => (hf' i).1) e
    have h2 (i) : ((jointTraces f f').word i).toJetWord = Sum.elim (bulkWord κ ∘ fun i => (f.word i).toJetWord)
        (defectWord ∘ fun i => (f'.word i).toJetWord) i := by rcases i with i | i <;> rfl
    exact fun v => (congrArg (fun W => (-1 : ℂ) ^ (degree _ W + Sum.elim f.parity f'.parity (e v))) (h2 (e v))).trans
      (h1 v)
  · change Coeff.parity C P (Sum.elim f.coeff f'.coeff (e v)) =
      (-1 : ℂ) ^ (Sum.elim f.parity f'.parity (e v)) • Sum.elim f.coeff f'.coeff (e v)
    rcases e v with i | i
    exacts [(hf i).2.1, (hf' i).2.1]
  · obtain ⟨v, hv⟩ := hu
    refine ⟨v, ?_⟩
    change Sum.elim f.coeff f'.coeff (e v) ∈ _
    have h2 : (e v).isRight = false := by simpa [Defect.marked] using hv
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.mp (Sum.isRight_eq_false.mp h2)
    rw [hi]
    exact (hf i).2.2.resolve_right fun h => h ⟨0, (f.word i).pos⟩

omit [Fintype I] in
/-- **The vector field is a uniform coupling on the defect** of the opposite parity, with coefficients in the ideal. -/
theorem TraceFamily.Good.defectEta_mem (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (hq : Opposite q G) (hq' : Opposite q' A)
    (hd : 0 < h+t) (N : ℕ) : f.defectEta G A f' N ∈
      couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun _ => False) (h+t+1) := by
  refine add_mem (hf'.eta_mem (loopSign (h+t)) hd (opposite_theory hq') (fun i j hij hi => hij ?_) N)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)))
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp hi
    rcases j with j | j <;> rfl
  · obtain ⟨h1, h2, h3⟩ := hf.joint hf' e
    exact Submodule.sum_mem _ fun p _ => defectTerm_mem hq hq' hd _ _ _ _ h1 h2 h3 p

end Family

/-! ## Uniform couplings on the defect -/

variable (q q') in
/-- **The uniform couplings on the defect.** They have the parity `h + t`. The coefficients of the products of words
are in the polynomials in `ħ²` and the `ν_a` over the ideal of the parameters. The products of words with only letters
of the bulk fields can have arbitrary coefficients, as in D12. -/
abbrev DefectSpace (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (P : Parameters R) :=
  ↥(couplings (theory G.odd A r).odd (defectTypes q q' r) h P (fun l => l.isLeft = true) (h+t))

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

namespace DefectSpace

/-- A uniform coupling on the defect is the sum of a family of products of closed words. -/
theorem exists_family (δ : DefectSpace q q' G A P) : ∃ f : TraceFamily (defectTypes q q' r) h (Coeff C R),
    f.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t) ∧ f.sum (theory G.odd A r).odd = δ.val :=
  mem_couplings_iff.mp δ.2

end DefectSpace

/-- The words in the entries of the matrices for a presentation of a uniform coupling on the defect are a presentation
of its value. -/
theorem TraceFamily.Good.presents {f : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf : f.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (τ : I → C) [Fintype I] :
    Presents (G.matrices q τ) (A.matrices q' τ) P (f.expand (Names.defect G A) P)
      (value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P
        (f.sum (theory G.odd A r).odd)) := by
  obtain ⟨h1, h2⟩ := hf.expand (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
  refine ⟨h1, fun i => (h2 i).imp_right fun h3 s => ?_, (f.value_sum _ _ P).symm⟩
  obtain ⟨⟨⟨l, p, p'⟩, h4⟩, h5, h6⟩ := h3 s
  rw [h6]
  obtain ⟨j, rfl⟩ := Sum.isLeft_iff.mp h5
  rfl

/-- **The value of a uniform coupling on the defect** for the finite set `I` of indices with the types `τ` and an even
`ħ`. It is a coupling on the defect of the theory of the matrix entries, whose coefficients need not be nilpotent for
terms with only letters of the bulk fields. -/
def DefectSpace.ev (δ : DefectSpace q q' G A P) (τ : I → C) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atLoop ħ he) :=
  ⟨value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) (P.atLoop ħ he) δ.val, by
    obtain ⟨f, hf, hf'⟩ := δ.exists_family
    exact ⟨_, hf' ▸ TraceFamily.Good.presents (P := P.atLoop ħ he) hf τ⟩⟩

/-- The value for a complex loop parameter. -/
abbrev DefectSpace.evNumber (δ : DefectSpace q q' G A P) (τ : I → C) [Fintype I] (ħ : ℂ) :
    FiniteCoupling (G.matrices q τ) (A.matrices q' τ) (P.atNumber ħ) :=
  δ.ev τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)

/-- The value of an interaction on the defect with coefficients in the ideal. -/
def Space.evDefect {d : ℕ} (z : Space (defectTypes q q' r) (theory G.odd A r) P d) (τ : I → C) [Fintype I] (ħ : R)
    (he : P.parity ħ = ħ) : (theory (G.matrices q τ).odd (A.matrices q' τ) r).SpaceAt (P.atLoop ħ he) d :=
  ⟨value _ (Names.defect G A) (P.atLoop ħ he) z.val, value_mem (P := P.atLoop ħ he) _ (Names.defect G A) z.2⟩

/-- **M5 on the defect: the values determine a uniform coupling.** -/
theorem DefectSpace.ext_ev {δ δ' : DefectSpace q q' G A P} (h : ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ), ħ ≠ 0 →
    δ.evNumber τ ħ = δ'.evNumber τ ħ) : δ = δ' := by
  refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_values (sub_mem δ.2 δ'.2) fun I _ τ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ ħ h0)

/-- The values determine an interaction on the defect with coefficients in the ideal. -/
theorem Space.ext_evDefect {d : ℕ} {z z' : Space (defectTypes q q' r) (theory G.odd A r) P d}
    (h : ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ), ħ ≠ 0 → z.evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ) =
      z'.evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)) : z = z' := by
  refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_values (sub_mem z.2 z'.2) fun I _ τ =>
    ⟨_, t, theory (G.matrices q τ).odd (A.matrices q' τ) r, Names.defect G A, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ ħ h0)

/-! ## The vector field -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

section Values

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (τ : I → C) [Fintype I]
include hf

/-- The words in the entries of the matrices for a presentation of a uniform coupling of the bulk. -/
theorem TraceFamily.Good.small_expand : (f.expand (Names.self (τ := τ) G) P).Small P := fun i => by
  obtain ⟨-, h2⟩ := hf.expand (G.matrices q τ) (Names.self G)
  refine (h2 i).resolve_right fun h => ?_
  obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand (Names.self G) P).word i).pos⟩
  exact hx

omit hf in
/-- The bound for the number of vertices does not depend on the set of the indices. -/
theorem TraceFamily.vertexBound_expand (e : Names q τ G.odd (G.matrices q τ).odd) :
    Finite.vertexBound P (f.expand e P) ≤ f.vertexBound P := by
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ 1)) 2
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => (f.word i).len) (Finset.mem_univ i.1)

include hA hq hq' hf' in
/-- The values of the sums over the graphs for presentations by words. -/
theorem TraceFamily.Good.defectEta_value {N : ℕ} (hN : f.vertexBound P ≤ N)
    (g : (G.matrices q τ).SpaceAt P (h+r+(t+s))) (hg : g.val = value (G.matrices q τ) (Names.self G) P (f.sum G.odd))
    (δ : FiniteCoupling (G.matrices q τ) (A.matrices q' τ) P) (hδ : δ.val =
      value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (f'.sum (theory G.odd A r).odd)) :
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (f.defectEta G A f' N) =
      (FiniteCoupling.eta hd hc g δ).val := by
  have h1 := (hf.expand (G.matrices q τ) (Names.self G)).1
  rw [TraceFamily.value_defectEta hq hq' P hd hc]
  exact (FiniteCoupling.eta_eq (matrices_compatible q' τ hA) hd hc
    (Family.presentation h1 (hf.small_expand τ) (g := g) ((f.value_sum _ _ P).symm.trans hg.symm))
      (hδ ▸ hf'.presents τ) ((f.vertexBound_expand τ (Names.self G)).trans hN)).symm

end Values

include hd hc hA hq hq' in
theorem defectEta_exists (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    ∃ z : Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1), ∀ (f : TraceFamily q (h+r) (Coeff C R))
      (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)), f.Good G.odd P (fun _ => False) (h+r+(t+s)) →
        f.sum G.odd = g.val → f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t) →
          f'.sum (theory G.odd A r).odd = δ.val → ∀ N, f.vertexBound P ≤ N → z.val = f.defectEta G A f' N := by
  obtain ⟨f₀, h₀, hg₀⟩ := g.exists_family
  obtain ⟨f₁, h₁, hδ₁⟩ := δ.exists_family
  refine ⟨⟨f₀.defectEta G A f₁ (f₀.vertexBound P), h₀.defectEta_mem h₁ hq hq' hd _⟩, fun f f' hf hg hf' hδ N hN => ?_⟩
  refine congrArg Subtype.val (Space.ext_evDefect (z' := ⟨f.defectEta G A f' N, hf.defectEta_mem hf' hq hq' hd N⟩)
    fun I _ τ ħ _ => Subtype.ext ?_)
  -- both sides have the values of the vector field of the theory of the matrix entries
  exact (TraceFamily.Good.defectEta_value (P := P.atNumber ħ) hd hc hA hq hq' h₀ h₁ τ le_rfl (g.evNumber τ ħ)
    (congrArg _ hg₀.symm) (δ.evNumber τ ħ) (congrArg _ hδ₁.symm)).trans
      (TraceFamily.Good.defectEta_value (P := P.atNumber ħ) hd hc hA hq hq' hf hf' τ hN (g.evNumber τ ħ)
        (congrArg _ hg.symm) (δ.evNumber τ ħ) (congrArg _ hδ.symm)).symm

/-- **The vector field `η_(Y,∞)`** on the uniform couplings of the defect. -/
def defectEta (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1) := (defectEta_exists hd hc hA hq hq' g δ).choose

/-- **M6: the sum over the graphs.** For every presentation of `g` and `δ` by products of closed words with
coefficients the vector field on the coupling of the defect is the sum over the graphs of section 7, with the new
words of M1 and with the weight of the surface in the place of the powers of `ħ`, see `TraceFamily.defectEta` and
`defectTerm`. -/
theorem defectEta_eq (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    (defectEta hd hc hA hq hq' g δ).val = f.defectEta G A f' N :=
  (defectEta_exists hd hc hA hq hq' g δ).choose_spec f f' hf hg hf' hδ N hN

/-- **M6: the values.** For every finite set `I` of indices and every even `ħ` the value of `η_(Y,∞)(g, δ)` is the
vector field on the coupling of the defect for the values of `g` and `δ` in the theory of the matrix entries. -/
theorem defectEta_ev (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) (τ : I → C) [Fintype I] (ħ : R)
    (he : P.parity ħ = ħ) : (defectEta hd hc hA hq hq' g δ).evDefect τ ħ he =
      Defect.defectEta (G.matrices q τ) (A.matrices q' τ) hd hc (P.atLoop ħ he) (g.ev τ ħ he) (δ.ev τ ħ he) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  refine Subtype.ext ?_
  change value _ _ _ (defectEta hd hc hA hq hq' g δ).val = _
  rw [defectEta_eq hd hc hA hq hq' g δ hf hg hf' hδ le_rfl]
  exact TraceFamily.Good.defectEta_value (P := P.atLoop ħ he) hd hc hA hq hq' hf hf' τ le_rfl (g.ev τ ħ he)
    (congrArg _ hg.symm) (δ.ev τ ħ he) (congrArg _ hδ.symm)

/-- **M6: uniqueness.** There is only one map with these values. It is enough to know them for complex `ħ ≠ 0`. -/
theorem defectEta_unique (η : Space q G P (h+r+(t+s)) → DefectSpace q q' G A P →
      Space (defectTypes q q' r) (theory G.odd A r) P (h+t+1))
    (hη : ∀ g δ (I : Type) [Fintype I] (τ : I → C) (ħ : ℂ), ħ ≠ 0 →
      (η g δ).evDefect τ (algebraMap ℂ R ħ) (P.parity.commutes ħ) = Defect.defectEta (G.matrices q τ) (A.matrices q' τ)
        hd hc (P.atNumber ħ) (g.evNumber τ ħ) (δ.evNumber τ ħ)) : η = defectEta hd hc hA hq hq' :=
  funext fun g => funext fun δ => Space.ext_evDefect fun I _ τ ħ h0 =>
    (hη g δ I τ ħ h0).trans (defectEta_ev hd hc hA hq hq' g δ τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm

variable (hG : G.fields.Compatible)

/-- **M6: theories with a defect for all sizes.** Both vector fields are zero at `(g, δ)` if and only if the values of
`g` and `δ` are a solution, that is, define a theory with a defect, for all finite sets of indices and all even `ħ`.
-/
theorem defectSolution_iff (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    eta (Defect.dim_pos hc) hG hq g = 0 ∧ defectEta hd hc hA hq hq' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C) (ħ : R) (he : P.parity ħ = ħ),
        Defect.Solution (G.matrices q τ) (A.matrices q' τ) hd hc (matrices_compatible q τ hG) (P.atLoop ħ he)
          (g.ev τ ħ he) (δ.ev τ ħ he) := by
  constructor
  · rintro ⟨h1, h2⟩ I _ τ ħ he
    refine ⟨((solution_iff _ hG hq g).mp h1 I τ ħ he).zero, (defectEta_ev hd hc hA hq hq' g δ τ ħ he).symm.trans ?_⟩
    rw [h2]
    exact Subtype.ext (map_zero _)
  · intro h1
    refine ⟨(solution_iff _ hG hq g).mpr fun I _ τ ħ he => Bulk.solve _ _ _ _ _ (h1 I τ ħ he).bulk, ?_⟩
    refine Space.ext_evDefect fun I _ τ ħ _ => ?_
    refine (defectEta_ev hd hc hA hq hq' g δ τ _ (P.parity.commutes ħ)).trans
      ((h1 I τ _ (P.parity.commutes ħ)).defect.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

end HTProof.Uniform
end
