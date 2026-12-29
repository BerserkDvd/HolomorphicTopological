module

public import HTProof.Fields.Cotangent
public import HTProof.Fields.Solutions.LetterMapAlgebra
public import HTProof.Fields.SpectatorDensities
public import HTProof.Fields.WordSums

/-!
# Background fields with their source on a defect

Layer F, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the
defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`.

A term of the bulk action can depend on the position: an operator `O` of the bulk is multiplied by a
given form `e`. Let `e` be a solution of the free field equation with a source on the defect. We
describe it by a larger theory. To the free theory `G` of the bulk one adds a field `e` and its
conjugate `f`. The density of the bulk gets the term `e O`, and the coupling of the defect gets the
source `f`. In a graph the field `e` is contracted with a source `f`, and so it is replaced by the
propagator, integrated over the defect (`Universal/NormalPropagator.lean`, `SourcedAction.lean`).

If the BRST variation of `O` is a total derivative along the defect, one needs a pair `(e_I, f_I)`
and an operator `O_I` for every set `I` of holomorphic directions along the defect, with `O_∅ = O`.
There can be several backgrounds, which are numbered by a finite set `M`.

* `sourced M G` is the free theory `G` together with the pairs `(e_(m,I), f_(m,I))` for `m` in `M`.
  The field `f_(m,I)` has the parity of `p + |I|`, and `e_(m,I)` is its momentum.
* `sourcedDensity G F O` is the density

    `F + ∑_(m,I) e_(m,I) (O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j))`,

  where the second sum is over the holomorphic directions `j` along the defect which are not in `I`,
  with the signs `insertSign I j`. It has the parity of `d` (`sourcedDensity_homogeneous`).

**Sources.** For ordinary gauge theories and defects of any even real dimension two such fields are
in equation (4.10) of Izquierdo–Townsend (hep-th/9307050): a field strength with a source on the
defect, and a dual potential. If the field strength is eliminated, the variation of the potential
cancels the anomaly (equations (4.11) to (4.14)). With the coupling of the potential in the action
of the defect (equation (4.15)) Izquierdo–Townsend call this a version of the Green–Schwarz
mechanism, an alternative to the inflow. For chiral fermions on a curve in twistor space such a
mechanism is in Berkovits–Witten (hep-th/0406051, section 7.2).

**The letters.** Let `b` be a type of fields of the bulk, for example the momenta. Let the words of
`F` have at most one letter of type `b`, and let every pairing of one of their letters contain a
letter of type `b` (`AttachedLetters`). Let the operators `O_(m,I)` have no letters of type `b`, and
let their letters be paired only with letters of type `b` (`SpectatorLetters`). Then the words of
`sourcedDensity G F O` can be joined only once, by a letter of type `b` or by a background
(`sourcedDensity_attached`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData
open scoped Classical

/-- The sign `(-1)^n` depends only on the parity of `n`. -/
theorem neg_one_pow_bodd (n : ℕ) : (-1 : ℂ) ^ n.bodd.toNat = (-1) ^ n := by
  rw [← Nat.mod_two_of_bodd, ← neg_one_pow_eq_pow_mod_two]

/-! ### The theory with backgrounds -/

variable {ι ι' κ M R : Type} {H T h t r s : ℕ}

/-- **Two free theories side by side.** The fields of one are not paired with those of the
other. -/
abbrev Operator.PairingData.sum (G : PairingData ι H T) (G' : PairingData ι' H T) :
    PairingData (ι ⊕ ι') H T where
  odd := Sum.elim G.odd G'.odd
  pair
    | .inl i, .inl j => G.pair i j
    | .inr i, .inr j => G'.pair i j
    | _, _ => 0
  parity := by
    rintro (i | i) (j | j) hn
    · exact G.parity i j hn
    · exact absurd rfl hn
    · exact absurd rfl hn
    · exact G'.parity i j hn

/-- The propagator of two free theories side by side is graded symmetric. -/
theorem Operator.PairingData.sum_compatible {G : PairingData ι H T} {G' : PairingData ι' H T}
    (hG : G.fields.Compatible) (hG' : G'.fields.Compatible) : (G.sum G').fields.Compatible := by
  rintro (i | i) (j | j)
  · exact hG i j
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · exact hG' i j

namespace Defect.Intrinsic

variable (M) in
/-- The parity of the source `f_(m,I)`: that of `p + |I|`, where `p` is the dimension of the
defect. -/
def sourceOdd (h t : ℕ) (i : M × Finset (Fin h)) : Bool := (h + t + i.2.card).bodd

variable (M) in
/-- **The background fields** of a defect `ℂ^h × ℝ^t`: the fields `f_(m,I)`, with the labels
`.inl (m, I)`, for `m` in the set `M` of backgrounds and the sets `I` of holomorphic directions
along the defect, and their momenta `e_(m,I)`, with the labels `.inr (m, I)`. -/
abbrev backgroundPairs (h t r s : ℕ) :
    PairingData ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h))) (h+r) (t+s) :=
  cotangent (h+r) (t+s) (sourceOdd M h t)

variable (M) in
/-- **The free theory with backgrounds which have their source on the defect.** -/
abbrev sourced (G : PairingData ι (h+r) (t+s)) :
    PairingData (ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) (h+r) (t+s) :=
  G.sum (backgroundPairs M h t r s)

/-- The sign `(-1)^n`, where `n` is the number of elements of `I` below `j`. -/
def insertSign (I : Finset (Fin h)) (j : Fin h) : ℂ := (-1) ^ (I.filter (· < j)).card

section Signs

variable {I : Finset (Fin h)} {j k : Fin h}

/-- The sign for `k` changes if a direction below `k` is inserted. -/
theorem insertSign_insert (hj : j ∉ I) (k : Fin h) :
    insertSign (insert j I) k = if j < k then -insertSign I k else insertSign I k := by
  rw [insertSign, insertSign, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun h' => hj (Finset.mem_filter.mp h').1, pow_succ,
      mul_neg_one]
  · rfl

/-- The signs for two directions which are inserted in the two orders are opposite. -/
theorem insertSign_swap (hj : j ∉ I) (hk : k ∉ I) (hjk : j ≠ k) :
    insertSign I j * insertSign (insert j I) k = -(insertSign I k * insertSign (insert k I) j) := by
  rw [insertSign_insert hj, insertSign_insert hk]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    ring

/-- With these signs a sum over two directions `j ≠ k` which are not in `I` vanishes, if the
summands are symmetric. -/
theorem sum_insertSign {E : Type*} [AddCommGroup E] [Module ℂ E] (I : Finset (Fin h))
    (y : Fin h → Fin h → E) (hy : ∀ j k, y j k = y k j) :
    ∑ j ∈ Iᶜ, insertSign I j • ∑ k ∈ (insert j I)ᶜ, insertSign (insert j I) k • y j k = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  have h1 (x : (_ : Fin h) × Fin h) (hx : x ∈ Iᶜ.sigma fun j => (insert j I)ᶜ) :
      x.1 ∉ I ∧ x.2 ∉ I ∧ x.1 ≠ x.2 := by
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hx
    exact ⟨hx.1, hx.2.2, Ne.symm hx.2.1⟩
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_)
    (fun x hx _ h => (h1 x hx).2.2 (congrArg Sigma.fst h).symm) (fun x hx => ?_) fun _ _ => rfl
  · obtain ⟨h2, h3, h4⟩ := h1 x hx
    rw [insertSign_swap h2 h3 h4, hy x.2, neg_smul, neg_add_cancel]
  · obtain ⟨h2, h3, h4⟩ := h1 x hx
    simp [h2, h3, h4]

end Signs

variable (G : PairingData ι (h+r) (t+s))

/-- The source `f_(m,I)`, without derivatives. -/
def sourceField (m : M) (I : Finset (Fin h)) : Alg (sourced M G).odd (h+r) :=
  jet _ (.inr (.inl (m, I))) 0

/-- The background `e_(m,I)`, without derivatives. -/
def backgroundField (m : M) (I : Finset (Fin h)) : Alg (sourced M G).odd (h+r) :=
  jet _ (.inr (.inr (m, I))) 0

variable (M) in
/-- The operators of `G` as operators of the larger theory. -/
abbrev intoSourced : LetterMap G.odd (sourced M G).odd := ⟨.inl, fun _ => 1, fun _ => rfl⟩

/-- The variation `O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j)` of the source `f_(m,I)`. The sum is over the
holomorphic directions `j` along the defect which are not in `I`. -/
def sourceVariation (O : M → Finset (Fin h) → Alg G.odd (h+r)) (m : M) (I : Finset (Fin h)) :
    Alg (sourced M G).odd (h+r) :=
  (intoSourced M G).alg (O m I) - ∑ j ∈ Iᶜ, insertSign I j •
    (derivatives _ (h+r)).D (Fin.castAdd r j) (sourceField G m (insert j I))

/-- **The density with backgrounds**, `F + ∑_(m,I) e_(m,I) (O_(m,I) - ∑_j ± ∂_j f_(m, I ∪ j))`. -/
def sourcedDensity [Fintype M] (F : Alg G.odd (h+r)) (O : M → Finset (Fin h) → Alg G.odd (h+r)) :
    Alg (sourced M G).odd (h+r) :=
  (intoSourced M G).alg F + ∑ m, ∑ I, backgroundField G m I * sourceVariation G O m I

variable (M) in
/-- The fields of `G` and of the defect as fields of the larger theory. -/
def intoSourcedMap (A : PairingData κ h t) : FieldMap G A (sourced M G) A where
  bulk := intoSourced M G
  defect := ⟨.inr, fun _ => 1, fun _ => rfl⟩

/-- The inclusion in the larger theory preserves the pairings. -/
theorem intoSourcedMap_preserves (A : PairingData κ h t) : (intoSourcedMap M G A).Preserves where
  pair := by
    rintro (i | i) (j | j) <;> simp [intoSourcedMap, FieldMap.joint, jointPairing]
  kind _ _ _ := ⟨rfl, rfl⟩

/-- The source `∂^n f_(m,∅)` on the defect, where `n` is the order of the normal derivatives. -/
def sourceLetter (A : PairingData κ h t) (m : M) (n : Fin r → ℕ) :
    Alg (theory (sourced M G).odd A r).odd h := jet _ (.inl (.inr (.inl (m, ∅)), n)) 0

variable {G} {A : PairingData κ h t} {b : ι → Prop} {F : Alg G.odd (h+r)}
  {O : M → Finset (Fin h) → Alg G.odd (h+r)}

/-- The propagator of the larger theory is graded symmetric. -/
theorem sourced_compatible (hG : G.fields.Compatible) : (sourced M G).fields.Compatible :=
  sum_compatible hG (cotangent_compatible _ _ _)

/-- The inclusion in the larger theory does not rescale the letters on the defect. -/
theorem intoSourcedMap_scale (c : Label ι κ r) : (intoSourcedMap M G A).letters.scale c = 1 := by
  rcases c with c | c <;> rfl

/-- The inclusion in the larger theory is injective on the interactions on the defect. -/
theorem intoSourcedMap_injective : Function.Injective (intoSourcedMap M G A).onIn :=
  LetterMap.onIn_injective _ ((Sum.inl_injective.prodMap Function.injective_id).sumMap
    Function.injective_id) intoSourcedMap_scale

/-! ### The parity -/

variable (G) in
/-- The background `e_(m,I)` has the parity of `p + |I| + d - 1`, where `d` is the dimension of the
bulk. -/
theorem backgroundField_homogeneous (m : M) (I : Finset (Fin h)) :
    Homogeneous (sourced M G).odd (h+t+I.card+(h+r+(t+s)-1)) (backgroundField G m I) := by
  refine (homogeneous_jet (sourced M G).odd (.inr (.inr (m, I))) 0).congr ?_
  change (-1 : ℂ) ^ ((h+t+I.card).bodd ^^ decide (Odd (h+r+(t+s)-1))).toNat = _
  rw [pow_add, ← neg_one_pow_bodd (h+t+I.card)]
  by_cases hd : Odd (h+r+(t+s)-1)
  · rw [hd.neg_one_pow, decide_eq_true hd]
    cases (h+t+I.card).bodd <;> norm_num
  · rw [(Nat.not_odd_iff_even.mp hd).neg_one_pow, decide_eq_false hd, Bool.xor_false, mul_one]

/-- The variation of the source `f_(m,I)` has the parity of `p + |I| + 1`. -/
theorem sourceVariation_homogeneous {m : M} {I : Finset (Fin h)}
    (hO : Homogeneous G.odd (h+t+1+I.card) (O m I)) :
    Homogeneous (sourced M G).odd (h+t+I.card+1) (sourceVariation G O m I) := by
  rw [sourceVariation, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine (((intoSourced M G).alg_homogeneous hO).congr (by rw [add_right_comm])).add
    ((Homogeneous.sum _ fun j hj => ((Homogeneous.derivative _ ?_).smul _)).smul _)
  rw [_root_.add_assoc, ← Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]
  exact (homogeneous_jet (sourced M G).odd (.inr (.inl (m, insert j I))) 0).congr
    (neg_one_pow_bodd _)

/-- **The density with backgrounds has the parity of the dimension `d` of the bulk**, if `F` has
this parity, `O_(m,I)` has the parity of `p + 1 + |I|`, and `d` is not zero. -/
theorem sourcedDensity_homogeneous [Fintype M] (hd : 0 < h+r+(t+s))
    (hF : Homogeneous G.odd (h+r+(t+s)) F)
    (hO : ∀ m I, Homogeneous G.odd (h+t+1+I.card) (O m I)) :
    Homogeneous (sourced M G).odd (h+r+(t+s)) (sourcedDensity G F O) := by
  refine ((intoSourced M G).alg_homogeneous hF).add (Homogeneous.sum _ fun m _ =>
    Homogeneous.sum _ fun I _ => ((backgroundField_homogeneous G m I).mul
      (sourceVariation_homogeneous (hO m I))).congr ?_)
  rw [show h+t+I.card+(h+r+(t+s)-1)+(h+t+I.card+1) = h+r+(t+s) + 2 * (h+t+I.card) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-! ### The letters -/

/-- The letters of type `b` and the backgrounds `e_(m,I)`. -/
def sourcedType (b : ι → Prop) : ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h))) → Prop :=
  Sum.elim b fun i => i.isRight = true

/-- In the larger theory a letter `φ^i` of `G` is paired only with letters of `G`. -/
theorem sourced_partner {i : ι} {j : ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))}
    (hj : (sourced M G).pair (.inl i) j ≠ 0 ∨ (sourced M G).pair j (.inl i) ≠ 0) :
    ∃ k, j = .inl k ∧ (G.pair i k ≠ 0 ∨ G.pair k i ≠ 0) := by
  rcases j with k | k
  · exact ⟨k, rfl, hj⟩
  · exact (hj.elim (· rfl) (· rfl)).elim

variable (G b) in
/-- The sources `f_(m,I)` are paired only with the backgrounds `e_(m,I)`. -/
theorem source_spectator (a : M × Finset (Fin h)) :
    SpectatorLetters (sourced M G) (sourcedType b) 1 fun _ => .inr (.inl a) := by
  refine fun _ => ⟨Bool.false_ne_true, ?_⟩
  rintro (k | k | k) hk
  · exact (hk.elim (· rfl) (· rfl)).elim
  · exact (hk.elim (· rfl) (· rfl)).elim
  · rfl

/-- The words of the variation of a source are the words of `O_(m,I)` and the sources. -/
theorem sourceVariation_wordSpan {C : (n : ℕ) → (Fin n → ι) → Prop}
    {C' : (n : ℕ) → (Fin n → ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) → Prop} {m : M}
    {I : Finset (Fin h)} (hO : O m I ∈ wordSpan G.odd C) (h1 : ∀ n a, C n a → C' n (.inl ∘ a))
    (h2 : ∀ J, C' 1 fun _ => .inr (.inl (m, J))) :
    sourceVariation G O m I ∈ wordSpan (sourced M G).odd C' := by
  refine sub_mem ((intoSourced M G).alg_wordSpan h1 hO)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  rw [sourceField, step]
  exact Submodule.subset_span ⟨1, _, fun _ => _, h2 _, mul_one _⟩

/-- **The density with backgrounds can be joined only once**, by a letter of type `b` or by a
background, if the words of `F` can be joined only once by a letter of type `b`, and if the letters
of the operators `O_(m,I)` are paired only with letters of type `b`. -/
theorem sourcedDensity_attached [Fintype M] (hb : F ∈ wordSpan G.odd (AttachedLetters G b))
    (hs : ∀ m I, O m I ∈ wordSpan G.odd (SpectatorLetters G b)) : sourcedDensity G F O ∈
      wordSpan (sourced M G).odd (AttachedLetters (sourced M G) (sourcedType b)) := by
  refine add_mem ((intoSourced M G).alg_wordSpan (fun n a ha => ⟨ha.1, fun i j hj => ?_⟩) hb)
    (Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun I _ => jet_mul_wordSpan _ _ _
      (fun n a => SpectatorLetters.attached_cons (G := sourced M G) (b := sourcedType b)
        (i := .inr (.inr (m, I))) rfl) (sourceVariation_wordSpan (hs m I)
          (fun n a ha i => ⟨(ha i).1, fun j hj => ?_⟩) fun J => source_spectator G b (m, J)))
  · obtain ⟨k, rfl, hk⟩ := sourced_partner hj
    exact (ha i).2 k hk
  · obtain ⟨k, rfl, hk⟩ := sourced_partner hj
    exact ha.2 i k hk

end Defect.Intrinsic

end HTProof.Pairing
end
