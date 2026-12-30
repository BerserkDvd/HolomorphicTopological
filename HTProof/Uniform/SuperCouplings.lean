module

public import HTProof.Uniform.Eta
public import HTProof.Uniform.Supermatrices

/-!
# Uniform couplings of supermatrices

Layer F, for statement M7 of `SPEC.md`, section 8. The map `S` of `Supermatrices.lean` on interactions, together with
the homomorphism `superCoeff` of the coefficients, maps uniform couplings of a theory `G` to uniform couplings of the
theory of the blocks (`Space.super`). A sum of products of closed words with coefficients goes to the sum of the
products of words in the blocks, over all types of the indices (`TraceFamily.super`, `sum_super`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Strings.Lines (Typed)
open scoped Classical

variable {ι ν A B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {q : Types ι A} {H T : ℕ}

/-! ## The coefficients -/

section Coefficients

variable (r : B → A) (ϖ : B → Bool)

/-- **The map of the variables.** `ħ²` stays the same, and `ν_a` goes to the sum of the `(-1)^(ϖ β) ν_β` over the types
`β` with `r β = a`. -/
def superVariables : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option B) ℂ :=
  MvPolynomial.aeval fun v => v.elim (MvPolynomial.X none) fun a =>
    ∑ β with r β = a, paritySign (parityBit (ϖ β)) • MvPolynomial.X (some β)

variable (R) in
/-- **The map `S` of `SPEC.md` on the coefficients.** -/
def superCoeff : Coeff A R →ₐ[ℂ] Coeff B R := Algebra.TensorProduct.map (superVariables r ϖ) (AlgHom.id ℂ R)

theorem superCoeff_tmul (f : MvPolynomial (Option A) ℂ) (c : R) :
    superCoeff R r ϖ (f ⊗ₜ c) = superVariables r ϖ f ⊗ₜ c := Algebra.TensorProduct.map_tmul _ _ _ _

theorem superCoeff_genus : superCoeff R r ϖ Coeff.genus = Coeff.genus := by
  rw [Coeff.genus, superCoeff_tmul, superVariables, MvPolynomial.aeval_X]
  rfl

/-- **The variable of a closed index line**: `ν_a` goes to the sum of the `(-1)^(ϖ β) ν_β` with `r β = a`. -/
theorem superCoeff_empty (a : A) : superCoeff R r ϖ (Coeff.empty a) =
    ∑ β with r β = a, paritySign (parityBit (ϖ β)) • Coeff.empty β := by
  rw [Coeff.empty, superCoeff_tmul, superVariables, MvPolynomial.aeval_X, Option.elim_some, sum_tmul]
  exact Finset.sum_congr rfl fun β _ => smul_tmul' _ _ _

variable {r ϖ} (P : Parameters R)

theorem superCoeff_parity (c : Coeff A R) :
    Coeff.parity B P (superCoeff R r ϖ c) = superCoeff R r ϖ (Coeff.parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add c c' h h' => simp only [map_add, h, h']
  | tmul f x => rw [superCoeff_tmul, Coeff.parity_tmul, Coeff.parity_tmul, superCoeff_tmul]

theorem superCoeff_mem {c : Coeff A R} (hc : c ∈ Coeff.ideal A P) : superCoeff R r ϖ c ∈ Coeff.ideal B P := by
  obtain ⟨c, rfl⟩ := hc
  induction c using TensorProduct.inductionOn with
  | add c c' h h' => rw [map_add, map_add]; exact add_mem h h'
  | tmul f x =>
    rw [LinearMap.lTensor_tmul, superCoeff_tmul]
    exact Coeff.tmul_mem_ideal P _ x.2

end Coefficients

/-! ## Families of words -/

variable {r : B → A} {ϖ : B → Bool} {odd : ι → Bool} {o : ν → Bool} {q' : Types ν B}
  (e : SuperNames q r ϖ odd o q')

/-- The product of words in the blocks for given types of the indices. -/
def TraceWord.super (X : TraceWord q H) (p : Typed r (q.src ∘ X.label)) : TraceWord q' H where
  toJetWord := ⟨X.len, X.pos, e.name ∘ entries X.closed p, X.jet⟩
  next := X.next
  closed := e.closed X.label X.next ⟨p.1, fun s => ⟨p.2 s, (p.2 (X.next s)).trans (X.closed s).symm⟩⟩

omit [Fintype B] in
/-- The number of the odd letters in `ℤ/2`. -/
theorem cast_degree {ι : Type} (odd : ι → Bool) (X : JetWord ι H) :
    ((X.degree odd : ℕ) : ZMod 2) = ∑ s, parityBit (odd (X.label s)) := by
  rw [JetWord.degree, oddPlaces, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ => by cases odd (X.label s) <;> rfl

omit [Fintype B] in
/-- **The parity of a product of words** and that of the words in its blocks are the same. -/
theorem TraceWord.super_degree (X : TraceWord q H) (p : Typed r (q.src ∘ X.label)) :
    (((X.super e p).degree o : ℕ) : ZMod 2) = ((X.degree odd : ℕ) : ZMod 2) := by
  rw [cast_degree, cast_degree]
  have h (s : Fin X.len) : parityBit (o ((X.super e p).label s)) =
      parityBit (ϖ (p.1 s)) + (parityBit (ϖ (p.1 (X.next s))) + parityBit (odd (X.label s))) := by
    change parityBit (o (e.name _)) = _
    rw [e.odd_eq, blockOdd_bit]
    rfl
  refine Eq.trans (b := ∑ s : Fin X.len, (parityBit (ϖ (p.1 s)) + (parityBit (ϖ (p.1 (X.next s))) +
    parityBit (odd (X.label s))))) (Finset.sum_congr rfl fun s _ => h s) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_next (fun s => parityBit (ϖ (p.1 s))) X.next, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

variable (R) in
/-- **The map `S`** on the interactions with coefficients. -/
def superMap : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] Classes o H ⊗[ℂ] Coeff B R :=
  TensorProduct.map (superClass H e) (superCoeff R r ϖ).toLinearMap

/-- **`S` maps a product of closed words to the product of the supertraces**, and `ν_a` to the sum of the
`(-1)^(ϖ β) ν_β`. -/
theorem superMap_words (L : List (List (Jet ι H))) (h0 : L ≠ []) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w)
    (c : Coeff A R) : superMap R e (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) =
      wordClass o H (supertraces e L) ⊗ₜ[ℂ] superCoeff R r ϖ c := by
  rw [superMap, TensorProduct.map_tmul, superClass_words e L h0 hL]
  rfl

/-- **The family of the products of words in the blocks**: for every product of words all types of the indices. -/
def TraceFamily.super (f : TraceFamily q H (Coeff A R)) : TraceFamily q' H (Coeff B R) where
  Index := Σ i, Typed r (q.src ∘ (f.word i).label)
  finite := inferInstance
  word x := (f.word x.1).super e x.2
  parity x := f.parity x.1
  coeff x := traceSign ϖ odd (f.word x.1).next (entries (f.word x.1).closed x.2) • superCoeff R r ϖ (f.coeff x.1)

/-- The interaction of the family in the blocks is the image of the interaction under `S`. -/
theorem TraceFamily.sum_super (f : TraceFamily q H (Coeff A R)) : (f.super e).sum o = superMap R e (f.sum odd) := by
  rw [TraceFamily.sum, TraceFamily.sum, map_sum]
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [superMap, TensorProduct.map_tmul, TraceWord.class', superClass_trace e (f.word i).pos (f.word i).closed,
    traceSum_closed (f.word i).closed, sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (tmul_smul _ _ _).trans (smul_tmul' _ _ _).symm

variable {P : Parameters R} {free : ι → Prop} {free' : ν → Prop} {d : ℕ}
  (hfree : ∀ x : Entry q r, free x.1.1 → free' (e.name x))
include hfree

/-- The parities and the coefficients of the family in the blocks. -/
theorem TraceFamily.Good.super {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) :
    (f.super e).Good o P free' d := fun x => by
  obtain ⟨h1, h2, h3⟩ := hf x.1
  refine ⟨?_, ?_, h3.imp (fun h => ?_) fun h s => hfree _ (h s)⟩
  · rw [← h1, pow_add, pow_add, ← paritySign_cast, ← paritySign_cast (JetWord.degree odd _)]
    exact congrArg (fun z => paritySign z * _) ((f.word x.1).super_degree e x.2)
  · change Coeff.parity B P (_ • _) = (-1 : ℂ) ^ f.parity x.1 • _ • _
    rw [map_smul, superCoeff_parity, h2, map_smul, smul_comm]
  · exact Submodule.smul_mem _ _ (superCoeff_mem P h)

/-- **`S` maps uniform couplings to uniform couplings** of the same parity. -/
theorem superMap_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P free d) :
    superMap R e y ∈ couplings o q' H P free' d := by
  obtain ⟨f, hf, rfl⟩ := mem_couplings_iff.mp hy
  exact mem_couplings_iff.mpr ⟨f.super e, hf.super e hfree, f.sum_super e⟩

omit hfree in
variable (r ϖ) in
/-- **The uniform coupling `S(g)`** of the theory of the blocks, for a uniform coupling `g`. -/
def Space.super {G : PairingData ι H T} (g : Space q G P d) :
    Space (superTypes q r) (G.supermatrices q r ϖ) P d :=
  ⟨superMap R (SuperNames.self ϖ G) g.val, superMap_mem _ (fun _ h => h) g.2⟩

end HTProof.Uniform
end
