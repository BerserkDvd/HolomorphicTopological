module

public import HTProof.Fields.LetterAlgebra
public import HTProof.Fields.Solutions.LetterMap
public import HTProof.Fields.Wall.StepPresentations
public import HTProof.Fields.WordSums

/-!
# Local operators and maps of the letters

Layer F, for statement D21 of `SPEC.md`. A map of the letters (`LetterMap`) gives a
homomorphism `LetterMap.alg` of the algebras of local operators.

* It maps words to multiples of words (`LetterMap.alg_product`, `LetterMap.alg_wordSpan`), and
  polynomials in given letters to polynomials in the images of these letters
  (`LetterMap.alg_mem_letterAlgebra`).
* For an injective map of the letters it commutes with the variational derivatives, up to the
  factors of the map (`LetterMap.partialJet_alg`, `LetterMap.euler_alg`).
* An injective map of the letters with the factors one gives an injective map of the local operators
  and of the interactions (`LetterMap.alg_injective`, `LetterMap.onIn_injective`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord TensorProduct Koszul Operator.PairingData
open scoped Classical

/-! ### Polynomials in given letters -/

/-- Words with labels in a set are polynomials in the jets of these fields. This is the converse of
`adjoin_wordSpan`. -/
theorem Operator.wordSpan_adjoin {ν : Type} {o : ν → Bool} {H : ℕ} {S : Set ν}
    {C : (n : ℕ) → (Fin n → ν) → Prop} (h : ∀ n a, C n a → ∀ i, a i ∈ S) {x : Alg o H}
    (hx : x ∈ wordSpan o C) : x ∈ letterAlgebra o H S := by
  have key {n : ℕ} (a : Fin n → ν) (p : Fin n → Fin H → ℕ) (ha : ∀ i, a i ∈ S) :
      product o a p ∈ letterAlgebra o H S := by
    induction n with
    | zero => exact one_mem _
    | succ n ih =>
      exact mul_mem (Algebra.subset_adjoin ⟨_, ha 0, _, rfl⟩) (ih _ _ fun i => ha i.succ)
  refine (Submodule.span_le.mpr ?_ : _ ≤ (letterAlgebra o H S).toSubmodule) hx
  rintro _ ⟨n, a, p, ha, rfl⟩
  exact key a p (h n a ha)

/-- A map of the letters which maps letters from `S` to letters from `S'` maps polynomials in
letters from `S` to polynomials in letters from `S'`. -/
theorem LetterMap.alg_mem_letterAlgebra {ν μ : Type} {H : ℕ} {o : ν → Bool} {o' : μ → Bool}
    {L : LetterMap o o'} {S : Set ν} {S' : Set μ} (h : ∀ c ∈ S, L.label c ∈ S') {x : Alg o H}
    (hx : x ∈ letterAlgebra o H S) : L.alg x ∈ letterAlgebra o' H S' := by
  refine (Algebra.adjoin_le ?_ : _ ≤ (letterAlgebra o' H S').comap L.alg) hx
  rintro _ ⟨c, hc, p, rfl⟩
  change L.alg (jet o c p) ∈ letterAlgebra o' H S'
  rw [L.alg_jet]
  refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
  exact ⟨_, h c hc, p, rfl⟩

/-- The image of a polynomial under a map of the letters is a polynomial in the images of the
letters. -/
theorem LetterMap.alg_mem {ν μ : Type} {H : ℕ} {o : ν → Bool} {o' : μ → Bool} (L : LetterMap o o')
    {S : Set μ} (h : ∀ i, L.label i ∈ S) (x : Alg o H) : L.alg x ∈ letterAlgebra o' H S :=
  LetterMap.alg_mem_letterAlgebra (L := L) (S := Set.univ) (S' := S) (fun i _ => h i)
    ((letterAlgebra_univ o H).ge trivial)

/-- The image of a product with a letter in front. -/
theorem LetterMap.alg_jet_mul {ν μ : Type} {H : ℕ} {o : ν → Bool} {o' : μ → Bool}
    (L : LetterMap o o') (i : ν) (p : Fin H → ℕ) (x : Alg o H) :
    L.alg (jet o i p * x) = L.scale i • (jet o' (L.label i) p * L.alg x) := by
  rw [map_mul, LetterMap.alg_jet, smul_mul_assoc]

/-- Two maps which preserve the pairings one after the other. -/
theorem LetterMap.Preserves.comp {ν μ ω : Type} {H T : ℕ} {F : PairingData ν H T}
    {F' : PairingData μ H T} {F'' : PairingData ω H T} {L' : LetterMap F'.odd F''.odd}
    {L : LetterMap F.odd F'.odd} (h' : L'.Preserves F' F'') (h : L.Preserves F F') :
    (L'.comp L).Preserves F F'' := fun i j => by
  change L.scale i * L'.scale (L.label i) * (L.scale j * L'.scale (L.label j)) *
    F''.pair (L'.label (L.label i)) (L'.label (L.label j)) = _
  rw [← h i j, ← h']
  ring

/-! ### Words and derivatives -/

namespace LetterMap

variable {ν μ : Type} {o : ν → Bool} {o' : μ → Bool} {H : ℕ} (L : LetterMap o o')

/-- The image of a product of letters. -/
theorem alg_product {n : ℕ} (a : Fin n → ν) (p : Fin n → Fin H → ℕ) :
    L.alg (product o a p) = (∏ j, L.scale (a j)) • product o' (L.label ∘ a) p := by
  induction n with
  | zero => rw [Fin.prod_univ_zero, one_smul]; exact map_one _
  | succ n ih =>
    rw [product_succ, map_mul, alg_jet, ih, smul_mul_smul_comm, Fin.prod_univ_succ]
    rfl

/-- The image of a sum of words is a sum of words with the new letters. -/
theorem alg_wordSpan {C : (n : ℕ) → (Fin n → ν) → Prop} {C' : (n : ℕ) → (Fin n → μ) → Prop}
    (h : ∀ n a, C n a → C' n (L.label ∘ a)) {x : Alg o H} (hx : x ∈ wordSpan o C) :
    L.alg x ∈ wordSpan o' C' := by
  refine (Submodule.span_le.mpr ?_ : _ ≤ (wordSpan o' C').comap L.alg.toLinearMap) hx
  rintro _ ⟨n, a, p, ha, rfl⟩
  change L.alg (product o a p) ∈ wordSpan o' C'
  rw [alg_product]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, _, p, h n a ha, rfl⟩)

/-- The homomorphism commutes with the powers of the parity involution. -/
theorem twist_alg (k : ℕ) (x : Alg o H) : twist o' k (L.alg x) = L.alg (twist o k x) := by
  induction k with
  | zero => rw [twist_zero, twist_zero]
  | succ k ih => rw [twist_succ, twist_succ, ih, reflect_alg]

variable {L} in
/-- The left derivative in a jet of the image of a letter, for an injective map of the letters. -/
theorem partialJet_alg (hi : Function.Injective L.label) (e : ν) (p : Fin H → ℕ) (x : Alg o H) :
    Operator.partialJet o' (L.label e) p (L.alg x) =
      L.scale e • L.alg (Operator.partialJet o e p x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, partialJet_scalar, partialJet_scalar, map_zero, smul_zero]
  | j i q =>
    rw [alg_jet, map_smul, partialJet_jet, partialJet_jet]
    by_cases h : i = e ∧ q = p
    · rw [ite_eq_left h, ite_eq_left ⟨congrArg _ h.1, h.2⟩, map_one, h.1]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨hi h'.1, h'.2⟩, map_zero, smul_zero, smul_zero]
  | mul x y hx hy =>
    rw [map_mul, partialJet_mul, hx, hy, L.odd_eq, twist_alg, partialJet_mul, map_add, map_mul,
      map_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

variable {L} in
/-- **The variational derivative in the image of a letter**, for an injective map of the letters. -/
theorem euler_alg (hi : Function.Injective L.label) (e : ν) (x : Alg o H) :
    Operator.euler o' (L.label e) (L.alg x) = L.scale e • L.alg (Operator.euler o e x) := by
  have h := euler_finite o e x
  rw [Operator.euler_apply, Operator.euler_apply, map_finsum L.alg h, smul_finsum' _ (h.subset
    fun p hp h0 => hp ((congrArg L.alg h0).trans (map_zero _)))]
  refine finsum_congr fun p => ?_
  rw [partialJet_alg hi, map_smul, map_smul, alg_iterD, smul_comm]

/-- The image of the sum of two couplings. -/
theorem space_add {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {T d : ℕ}
    {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)
    (g g' : F.SpaceAt P d) : L.space (g + g') = L.space g + L.space g' :=
  Subtype.ext (map_add _ _ _)

/-- The image of the coupling with the density `x` has the density `L x`. -/
theorem space_coupling {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {T : ℕ}
    {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd) {x : Alg F.odd H}
    (hx : Homogeneous F.odd (H+T) x) {k : R} (hk : k ∈ P.ideal) (hk' : P.parity k = k) :
    L.space (F.coupling P hx hk hk') = F'.coupling P (L.alg_homogeneous hx) hk hk' :=
  Subtype.ext (congrArg (· ⊗ₜ[ℂ] k) (L.onIn_class x))

/-- The map of the couplings preserves finite sums. -/
theorem space_sum {R I : Type} [Ring R] [Algebra ℂ R] [Fintype I] {P : Parameters R} {T n : ℕ}
    {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)
    (g : I → F.SpaceAt P n) : L.space (F := F) (F' := F') (∑ i, g i) =
      ∑ i, L.space (F := F) (F' := F') (g i) :=
  map_sum (⟨⟨L.space (F := F) (F' := F'), Subtype.ext (map_zero _)⟩, L.space_add⟩ :
    F.SpaceAt P n →+ F'.SpaceAt P n) g Finset.univ

/-- The image of a sum of small words is a sum of small words with the new letters. -/
theorem space_smallSpan {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {T d : ℕ}
    {F : PairingData ν H T} {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd)
    {W : Set (JetWord ν H)} {W' : Set (JetWord μ H)} (h : ∀ w ∈ W, L.word w ∈ W')
    {g : F.SpaceAt P d} (hg : g.val ∈ smallSpan F P W) :
    (L.space g).val ∈ smallSpan F' P W' := by
  refine (Submodule.span_le.mpr ?_ : _ ≤ (smallSpan F' P W').comap
    ((L.onIn (F := F) (F' := F')).rTensor R)) hg
  rintro _ ⟨w, hw, r, hr, rfl⟩
  change L.onIn (F.wordClass w) ⊗ₜ[ℂ] r ∈ smallSpan F' P W'
  rw [L.onIn_word, ← smul_tmul']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h w hw, r, hr, rfl⟩)

end LetterMap

/-! ### Injective maps -/

/-- The homomorphism of the algebras of local operators for a map of the letters with the factors
one. -/
theorem LetterMap.alg_eq_mapLetters {ν μ : Type} {H : ℕ} {o : ν → Bool} {o' : μ → Bool}
    (L : LetterMap o o') (h1 : ∀ i, L.scale i = 1) (x : Alg o H) :
    L.alg x = mapLetters L.odd_eq x := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [alg_jet, mapLetters_jet, h1, one_smul]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **An injective map of the letters** with the factors one gives an injective map of the local
operators. -/
theorem LetterMap.alg_injective {ν μ : Type} {H : ℕ} {o : ν → Bool} {o' : μ → Bool}
    (L : LetterMap o o') (hi : Function.Injective L.label) (h1 : ∀ i, L.scale i = 1) :
    Function.Injective (L.alg (H := H)) := fun x y h => mapLetters_injective L.odd_eq hi
  ((L.alg_eq_mapLetters h1 x).symm.trans (h.trans (L.alg_eq_mapLetters h1 y)))

/-- **An injective map of the letters** with the factors one gives an injective map of the
interactions. -/
theorem LetterMap.onIn_injective {ν μ : Type} {H T : ℕ} {F : PairingData ν H T}
    {F' : PairingData μ H T} (L : LetterMap F.odd F'.odd) (hi : Function.Injective L.label)
    (h1 : ∀ i, L.scale i = 1) : Function.Injective (L.onIn (F := F) (F' := F')) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨x, rfl⟩ := (totalsOp F.odd H).mkQ_surjective x
  rw [show (totalsOp F.odd H).mkQ x = F.localClass x.val from
    congrArg (totalsOp F.odd H).mkQ (remove_positive F.odd x).symm] at hx ⊢
  rw [onIn_class, L.alg_eq_mapLetters h1] at hx
  exact (mapLetters_class L.odd_eq hi).mp hx

/-- Equal densities give equal couplings. -/
theorem Operator.PairingData.coupling_congr {ν R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
    (F : PairingData ν H T) (P : Parameters R) {x y : Alg F.odd H} (h : x = y)
    (hx : Homogeneous F.odd (H+T) x) (hy : Homogeneous F.odd (H+T) y) {k : R} (hk : k ∈ P.ideal)
    (hk' : P.parity k = k) : F.coupling P hx hk hk' = F.coupling P hy hk hk' := by
  subst h
  rfl

end HTProof.Pairing
end
