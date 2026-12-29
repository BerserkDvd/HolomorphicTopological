module

public import HTProof.Analysis.ListPolynomials
public import HTProof.Fields.Wall.FirstSource
public import HTProof.Fields.Wall.FreeLetters
public import HTProof.Fields.Wall.TupleValues

/-!
# The sum over the number of sources

Layer F, for statement D13 of `SPEC.md`. In the theory with the pair of fields `e` and `f` a source
is the letter `f`, without derivatives, at a vertex of its own on the wall. Let `K` be a list of
letters without `f`, in which `none` is the label of `e`, and put `c` sources in front of it
(`sourcesFirst`). The sum over the matchings of these letters is `sourcesSum`, where every source
has the coefficient `(-1)^(h+t) j`.

* A source is paired with a letter `e`, and it gives a leaf at the vertex of this letter. So the sum
  for `c+1` sources is a sum over the letters `e` of the sums for `c` sources without this letter
  (`sourcesSum_succ`).
* Without sources the letters `e` are evaluated on the test function `E` (`sourcesSum_zero`).
* So the sum for `c` sources is `c!` times the sum over the matchings of the other letters, in which
  `c` of the letters `e` give a leaf and the others are evaluated on `E` (`sourcesSum_eq`).
* In the sum over all `c`, with the factors `1/c!`, every letter `P(∂) e` gives the sum of its value
  on `E` and of `P(0) j` times a leaf (`sum_allSources`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Subword MvPolynomial Graph
open scoped Classical

variable {ι κ σ J R M : Type} [LinearOrder σ] {H h t n : ℕ} [AddCommGroup M]

/-! ### Sources in front -/

section Lists

/-- The word `K` with `c` sources in front of it. Each source is at its own vertex. -/
def sourcesFirst : (c : ℕ) → List (Placed (n+1) ((ι ⊕ Bool) ⊕ κ) H) →
    List (Placed (n+c+1) ((ι ⊕ Bool) ⊕ κ) H)
  | 0, K => K
  | c+1, K => ⟨0, sourceLabel ι κ, 1⟩ :: (sourcesFirst c K).map Placed.next

/-- The letter `x` after the vertices of `c` sources. -/
def _root_.HTProof.Pairing.Placed.shift {ν : Type} (x : Placed (n+1) ν H) (c : ℕ) :
    Placed (n+c+1) ν H := ⟨sourceVertex x.vertex c, x.label, x.jet⟩

theorem mem_sourcesFirst {c : ℕ} {K : List (Placed (n+1) ((ι ⊕ Bool) ⊕ κ) H)}
    {x : Placed (n+c+1) ((ι ⊕ Bool) ⊕ κ) H} (hx : x ∈ sourcesFirst c K) :
    x.label = sourceLabel ι κ ∨ ∃ y ∈ K, x = y.shift c := by
  induction c with
  | zero => exact .inr ⟨x, hx, rfl⟩
  | succ c ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases ih hy with h | ⟨z, hz, rfl⟩
      exacts [.inl h, .inr ⟨z, hz, rfl⟩]

/-- A sum over the letters of the word with sources, if the sources do not contribute. -/
theorem removalSum_sourcesFirst {c : ℕ} {f : Placed (n+c+1) ((ι ⊕ Bool) ⊕ κ) H →
      List (Placed (n+c+1) ((ι ⊕ Bool) ⊕ κ) H) → M}
    (h0 : ∀ x K, x.label = sourceLabel ι κ → f x K = 0)
    (K : List (Placed (n+1) ((ι ⊕ Bool) ⊕ κ) H)) : removalSum f (sourcesFirst c K) =
      removalSum (fun x K' => f (x.shift c) (sourcesFirst c K')) K := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [sourcesFirst, removalSum, h0 _ _ rfl, zero_add, removalSum_map]
    exact ih (f := fun x K' => f x.next (⟨0, sourceLabel ι κ, 1⟩ :: K'.map Placed.next))
      fun x K hx => h0 _ _ hx

/-- The letters `e` of a word: their vertices and their derivatives. -/
def newLetters {ν : Type} (K : List (Placed n (Option ν) H)) :
    List (Fin n × MvPolynomial (Fin H) ℂ) :=
  K.filterMap fun x => x.label.elim (some (x.vertex, x.jet)) fun _ => none

/-- A sum over the letters `e` which are taken away does not change the other letters. -/
theorem removalSum_new [Module ℂ M] {ν : Type} (w : Placed n (Option ν) H → ℂ)
    (hw : ∀ x a, x.label = some a → w x = 0) {f : Placed n (Option ν) H →
      List (Placed n (Option ν) H) → M} {g : Fin n × MvPolynomial (Fin H) ℂ →
        List (Fin n × MvPolynomial (Fin H) ℂ) → List (Placed n ν H) → M}
    (hf : ∀ x K, f x K = g (x.vertex, x.jet) (newLetters K) (oldLetters K))
    (K : List (Placed n (Option ν) H)) : removalSum (fun x K' => w x • f x K') K =
      removalSum (fun p N => w ⟨p.1, none, p.2⟩ • g p N (oldLetters K)) (newLetters K) := by
  induction K generalizing f g with
  | nil => rfl
  | cons x K ih =>
    obtain ⟨v, _ | a, P⟩ := x
    · refine congrArg₂ (· + ·) (congrArg _ (hf _ _)) ?_
      exact ih (f := fun x K' => f x (⟨v, none, P⟩ :: K')) (g := fun p N O => g p ((v, P) :: N) O)
        fun x K => hf x _
    · refine (congrArg₂ (· + ·) (smul_eq_zero_of_left (hw _ a rfl) _) ?_).trans (zero_add _)
      exact ih (f := fun x K' => f x (⟨v, some a, P⟩ :: K'))
        (g := fun p N O => g p N (⟨v, a, P⟩ :: O)) fun x K => hf x _

end Lists

/-! ### The contractions in the theory with more fields -/

section Contractions

variable (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)

theorem mixedContraction_tail (D : Finset (Fin n)) :
    (mixedContraction G A (leafMarks D)).tail = mixedContraction G A D := by
  simp only [Contraction.tail, mixedContraction, mem_leafMarks]

/-- A source is paired with the letters `e` only. -/
theorem source_pairing (D : Finset (Fin n)) (v v' : Fin n) (a : Option (ι ⊕ κ)) :
    (mixedContraction G.withStep A D).coeff v (sourceLabel ι κ) v' (bigLabel a) =
      a.elim 1 fun _ => 0 := by
  rcases a with _ | a | a <;> rfl

theorem source_source (D : Finset (Fin n)) (v v' : Fin n) :
    (mixedContraction G.withStep A D).coeff v (sourceLabel ι κ) v' (sourceLabel ι κ) = 0 := rfl

/-- The theory with one more pair of fields enlarges the given theory by the letter `e`. -/
theorem withStep_enlarges (D : Finset (Fin n)) :
    Enlarges (Sum.elim G.withStep.odd A.odd) (mixedContraction G.withStep A D)
      (Sum.elim G.odd A.odd) (mixedContraction G A D) oldLabel (newLabel ι κ) where
  ne := by rintro (a | a) <;> simp [oldLabel, newLabel]
  odd_old := by rintro (a | a) <;> rfl
  odd_new := rfl
  coeff_old := by rintro v (a | a) v' (a' | a') <;> rfl
  onWall_old := by rintro v (a | a) v' (a' | a') <;> rfl
  coeff_new := by rintro v v' (_ | a | a) <;> exact ⟨rfl, rfl⟩

end Contractions

/-! ### The sum over the letters which are joined to sources -/

section Sums

variable [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {G : PairingData ι (h+0) (t+1)}
  {A : PairingData κ h t} {L : ℝ} (F : LeafFunctional h t L) {D : Finset (Fin (n+1))}
  (hu : Dᶜ.Nonempty) (φ : TestField (Sum.elim G.odd A.odd) (h+0) (t+1) σ J)
  (Φ : TestField (Sum.elim G.withStep.odd A.odd) (h+0) (t+1) σ (Option J)) (j : ℂ) (ℏ b : R)

/-- **The sum over the matchings** of the old letters `O`, for a function in the algebra of the
functions of the letters. -/
def functionSum (O : List (Placed (n+1) (ι ⊕ κ) (h+0))) :
    leafAlgebra L (n+1) h t →ₗ[ℂ] Response σ R where
  toFun Z := listSum φ (mixedContraction G A D) (F.graphFunction D Z.val) (fun _ => True) ℏ b O
  map_add' Z Y := by
    refine (listSum_sum φ _ _ ℏ b Finset.univ (fun _ : Bool => 1)
      (W := fun i => F.graphFunction D (if i then Z else Y).val) (fun m s r E q b hb => ?_) O).trans
        ((Fintype.sum_bool _).trans (congrArg₂ (· + ·) (one_smul ..) (one_smul ..)))
    refine Eq.trans (congrArg (fun Z => F.graphFunction D Z m s r E q b) ?_)
      (F.graphFunction_sum hu _ _ (fun i => Subtype.property _) m s r E q hb)
    rw [Fintype.sum_bool, one_smul, one_smul]
    rfl
  map_smul' c Z := by
    refine (listSum_sum φ _ _ ℏ b Finset.univ (fun _ : Unit => c)
      (W := fun _ => F.graphFunction D Z.val) (fun m s r E q b hb => ?_) O).trans
        (Fintype.sum_unique _)
    refine Eq.trans (congrArg (fun Z => F.graphFunction D Z m s r E q b) ?_)
      (F.graphFunction_sum hu _ _ (fun i => Subtype.property _) m s r E q hb)
    rw [Fintype.sum_unique]
    rfl

/-- **The sum over the matchings of the word `K` with `c` sources**, where the vertex `v` has `k v`
further leaves. Only the matchings with a free letter which is not a letter `e` are counted. -/
def sourcesSum (D : Finset (Fin (n+1))) (c : ℕ) (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0)))
    (k : ℕ → ℕ) : Response σ R :=
  listSum Φ (mixedContraction G.withStep A (sourceMarks D c)) (F.sourceFunction D c k)
    (· ≠ newLabel ι κ) ℏ ((leafSign h t * j)^c • b) (sourcesFirst c (K.map (Placed.map bigLabel)))

variable (hF : ∀ i, Φ.fn (sourceLabel ι κ) i = 0)

include hu hF in
/-- **The recursion for the number of sources.** The first source is joined to a letter `e`. -/
theorem sourcesSum_succ (c : ℕ) (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0))) (k : ℕ → ℕ) :
    sourcesSum F Φ j ℏ b D (c+1) K k = removalSum (fun x K' =>
      (x.label.elim (constantCoeff x.jet * j) fun _ => 0) •
        sourcesSum F Φ j ℏ b D c K' (moreLeaves k x.vertex)) K := by
  refine (listSum_first (C := mixedContraction G.withStep A (sourceMarks D (c+1)))
    (s := sourceLabel ι κ) (z := leafSign h t) (fun v a h => Bool.false_ne_true h.2.1) _ ℏ _
      (F.sourceFunction_linear hu (c+1) k) hF (V := fun x =>
        F.sourceFunction D c (moreLeaves k (x.vertex.val - c))) fun x hx hx' => ?_).trans ?_
  · rcases mem_sourcesFirst hx with h2 | ⟨y, hy, rfl⟩
    · exact (hx' (by rw [h2]; rfl)).elim
    · obtain ⟨⟨v, a, P⟩, -, rfl⟩ := List.mem_map.mp hy
      dsimp only [Placed.shift, sourceVertex, Placed.map] at hx' ⊢
      rw [source_pairing] at hx'
      rw [Nat.add_sub_cancel]
      rcases a with _ | a
      · exact ⟨rfl, F.sourceFunction_leaf hu c k v⟩
      · exact (hx' rfl).elim
  · rw [removalSum_sourcesFirst fun x K hx => by rw [hx, source_source, zero_mul, zero_smul],
      removalSum_map]
    refine removalSum_congr fun x _ K' => ?_
    dsimp only [Placed.shift, sourceVertex, Placed.map]
    rw [source_pairing, sourcesSum, listSum_smul, listSum_smul, sourceMarks, mixedContraction_tail,
      smul_smul, smul_smul, Nat.add_sub_cancel]
    refine congrArg (· • listSum _ _ _ _ _ _ _) ?_
    have h2 : leafSign h t * leafSign h t = 1 := by
      rw [leafSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rcases x.label with _ | a
    · rw [Option.elim_none, Option.elim_none, pow_succ]
      linear_combination (constantCoeff x.jet * j * (leafSign h t * j)^c) * h2
    · rw [Option.elim_some, Option.elim_some, zero_mul, zero_mul, zero_mul]

variable {E : Space (h+0) (t+1) → ℂ} (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E)
  {φ Φ} (hΦ : Φ.Extends φ oldLabel (newLabel ι κ) E)

/-- The product of the functions `P(∂) E` in terms of the letters `e`. -/
theorem newWeight_eq (L : ℝ) (E : Space (h+0) (t+1) → ℂ) {ν : Type}
    (K : List (Placed n (Option ν) (h+0))) (z : Fin n → Space (h+0) (t+1)) :
    newWeight E K z = (letterProduct L 0 E (newLetters K) z).fst := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    obtain ⟨v, _ | a, P⟩ := x
    · refine congrArg₂ (· * ·) ?_ ih
      exact ((vertexFunction_fst v (letterSloped L 0 E P) z).trans
        (congrFun (letterWeight_smooth L E P) (z v))).symm
    · exact (one_mul _).trans ih

include hΦ in
/-- **Without sources** the letters `e` are evaluated on `E`. -/
theorem sourcesSum_zero (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0))) (k : ℕ → ℕ) :
    sourcesSum F Φ j ℏ b D 0 K k = functionSum F hu φ ℏ b (oldLetters K)
      (leaves L k * ((newLetters K).map (smoothLetter L hE hE')).prod) := by
  have h0 : sourcesSum F Φ j ℏ b D 0 K k = listSum Φ (mixedContraction G.withStep A D)
      (F.graphFunction D (leavesAt L k)) (· ≠ newLabel ι κ) ℏ b
        (K.map (Placed.map fun a => a.elim (newLabel ι κ) oldLabel)) := by
    rw [sourcesSum, pow_zero, one_smul]
    rfl
  rw [h0, listSum_free (withStep_enlarges G A D) hΦ (F.graphFunction_linear hu (leavesAt_mem L k))]
  refine listSum_congr _ _ _ _ _ (fun m s r E' q a ha => ?_) _
  have h1 : (leaves L k * ((newLetters K).map (smoothLetter L hE hE')).prod :
      leafAlgebra L (n+1) h t).val = leavesAt L k * letterProduct L 0 E (newLetters K) := by
    rw [← letterProduct_zero L hE hE']
    rfl
  rw [h1, F.graphFunction_smooth _ (letterProduct_smooth L hE hE' _) m s r E' q ha]
  simp only [newWeight_eq L]

include hF hΦ in
/-- **The sum for `c` sources** is `c!` times the sum over the matchings of the old letters, with
the functions of the letters if `c` of the letters `e` are on leaves. -/
theorem sourcesSum_eq (c : ℕ) (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0))) (k : ℕ → ℕ) :
    sourcesSum F Φ j ℏ b D c K k = (c.factorial : ℂ) • functionSum F hu φ ℏ b (oldLetters K)
      (leaves L k * (leafPolynomial L j hE hE' (newLetters K)).coeff c) := by
  induction c generalizing K k with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_smul, leafPolynomial, listPolynomial_zero,
      sourcesSum_zero F hu j ℏ b hE hE' hΦ]
  | succ c ih =>
    rw [sourcesSum_succ F hu Φ j ℏ b hF, Nat.factorial_succ, mul_comm, Nat.cast_mul, mul_smul,
      Nat.cast_succ, ← map_smul, leafPolynomial_succ, map_sum, Finset.smul_sum]
    simp only [ih]
    refine (removalSum_new (fun x => x.label.elim (constantCoeff x.jet * j) fun _ => 0)
      (fun x a hx => by rw [hx]; rfl) (g := fun p N O => (c.factorial : ℂ) •
        functionSum F hu φ ℏ b O (leaves L (moreLeaves k p.1) *
          (leafPolynomial L j hE hE' N).coeff c))
          (fun x K => rfl) K).trans ?_
    rw [← removalSum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_comm]
    rfl

include hu hE hE' hΦ in
/-- **Without sources** the sum has the functions of the letters without a jump. -/
theorem sum_noSources (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0))) :
    sourcesSum F Φ j ℏ b D 0 K 0 = listSum φ (mixedContraction G A D)
      (F.graphFunction D (letterProduct L 0 E (newLetters K))) (fun _ => True) ℏ b
        (oldLetters K) := by
  rw [sourcesSum_zero F hu j ℏ b hE hE' hΦ, leaves_zero, one_mul, ← letterProduct_zero L hE hE']
  rfl

include hu hE hE' hF hΦ in
/-- **The sum over the number of sources** is one sum over the matchings of the old letters, with
the functions `letterSloped L j E P` of the letters `P(∂) e`. -/
theorem sum_allSources (K : List (Placed (n+1) (Option (ι ⊕ κ)) (h+0))) {C : ℕ}
    (hC : (newLetters K).length ≤ C) :
    ∑ c ∈ Finset.range (C+1), (c.factorial : ℂ)⁻¹ • sourcesSum F Φ j ℏ b D c K 0 =
      listSum φ (mixedContraction G A D) (F.graphFunction D (letterProduct L j E (newLetters K)))
        (fun _ => True) ℏ b (oldLetters K) := by
  simp only [sourcesSum_eq F hu j ℏ b hF hE hE' hΦ, smul_smul, leaves_zero, one_mul]
  rw [Finset.sum_congr rfl fun c _ => by rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero c)), one_smul], ← map_sum, leafPolynomial, listPolynomial_sum _ _ _ hC,
    ← letterProduct_eq L j hE hE']
  rfl

end Sums

end HTProof.Pairing.Defect.Intrinsic.Wall
end
