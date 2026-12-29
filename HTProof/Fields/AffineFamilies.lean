module

public import HTProof.Fields.AffineRelation
public import HTProof.Fields.DefectOneEdge
public import HTProof.Fields.WordFamilySums

/-!
# The vector field on a defect to first order in the coefficients

Layer F, for statements D5, D12, D13 and D21 of `SPEC.md`. Let `J` be an ideal of the parameters
whose square is zero, and let `q` be a parameter which commutes with all parameters. For elements
`x`, `u`, `v`, `w` with coefficients we consider the relation `w = u + q (v - x)`
(`AffineRelation`). For parameters with `u - x` and `v - x` in `J` it is preserved by products
(`Infinitesimals.Affine`). So the sums over graphs preserve it:

* `Family.finiteEta_affine`: for the eta function of a family of words,
* `Defect.Intrinsic.Finite.eta_affine`: for the vector field on a defect of statement D12, for four
  families with the same words in the bulk and on the defect and different coefficients.

For four interactions with this relation, whose differences have coefficients in `J`, there are
presentations by the same words (`Infinitesimals.AreAffine.exists_family`).

This contains the statements that the linear part of the vector field is additive and that it
commutes with even parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- The products of coefficients preserve affine relations modulo a square-zero ideal. -/
theorem Infinitesimals.Affine.collect {J : Infinitesimals P} {q : R} (hq : ∀ z, Commute q z)
    {n : ℕ} {a b c d : Fin n → R} (h : ∀ i, J.Affine q (a i) (b i) (c i) (d i)) (f u : Fin n → ℕ)
    (B : Finset (Fin n)) : J.Affine q (Koszul.collect f u a B) (Koszul.collect f u b B)
      (Koszul.collect f u c B) (Koszul.collect f u d B) :=
  (Infinitesimals.Affine.prod h hq _).smul _

/-! ### The vector field -/

/-- The words of a family with other coefficients. -/
def Family.withCoeff {ν : Type} {H : ℕ} (y : Family ν H R) (c : y.Index → R) : Family ν H R :=
  ⟨y.Index, y.finite, y.word, y.parity, c⟩

section Bulk

variable {ν : Type} {H T : ℕ}

/-- The eta function of a family of words preserves affine relations between the coefficients modulo
a square-zero ideal. -/
theorem Family.finiteEta_affine (F : PairingData ν H T) (hd : 0 < H+T) (ℏ : R)
    {J : Infinitesimals P} {q : R} (hq : ∀ z, Commute q z) (y : Family ν H R)
    {a b c d : y.Index → R} (h : ∀ i, J.Affine q (a i) (b i) (c i) (d i)) (N : ℕ) :
    AffineRelation q (F.finiteEta hd ℏ y.word y.parity a N) (F.finiteEta hd ℏ y.word y.parity b N)
      (F.finiteEta hd ℏ y.word y.parity c N) (F.finiteEta hd ℏ y.word y.parity d N) := by
  refine AffineRelation.sum fun k _ => (AffineRelation.sum fun e _ => ?_).smul _
  simp only [F.wordBracket_sum]
  refine AffineRelation.sum fun p _ => .tmul (J := J) ?_ _
  exact (J.const q _).mul (Infinitesimals.Affine.collect hq (fun i => h (e i)) _ _ _) hq

end Bulk

namespace Defect.Intrinsic.Finite

variable {ι κ : Type} {h t r s : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- **First-order identities for the vector field on a defect.** Let the coefficients of the words
in the bulk and on the defect satisfy `d = b + q (c - a)`, where `b - a` and `c - a` are in an ideal
of the parameters whose square is zero and `q` commutes with all parameters. Then the vector fields
for these coefficients satisfy the same relation. -/
theorem eta_affine (ℏ : R) (hd : 0 < h+t) (hc : 0 < r+s) {J : Infinitesimals P} {q : R}
    (hq : ∀ z, Commute q z) (x : Family ι (h+r) R) (y : Family (Label ι κ r) h R)
    {a b c d : x.Index ⊕ y.Index → R} (hm : ∀ i, J.Affine q (a i) (b i) (c i) (d i)) (N : ℕ) :
    AffineRelation q
      (eta (G := G) (A := A) ℏ (x.withCoeff (a ∘ .inl)) (y.withCoeff (a ∘ .inr)) hd hc N)
      (eta (G := G) (A := A) ℏ (x.withCoeff (b ∘ .inl)) (y.withCoeff (b ∘ .inr)) hd hc N)
      (eta (G := G) (A := A) ℏ (x.withCoeff (c ∘ .inl)) (y.withCoeff (c ∘ .inr)) hd hc N)
      (eta (G := G) (A := A) ℏ (x.withCoeff (d ∘ .inl)) (y.withCoeff (d ∘ .inr)) hd hc N) := by
  let u : x.Index ⊕ y.Index → ℕ := Sum.elim x.parity y.parity
  let X : x.Index ⊕ y.Index → JetWord (ι ⊕ κ) (h+r) :=
    Sum.elim (bulkWord κ ∘ x.word) (defectWord ∘ y.word)
  refine (y.finiteEta_affine _ hd _ hq (fun i => hm (.inr i)) N).add
    ((AffineRelation.sum fun k _ => (AffineRelation.sum
      fun (e : Fin (k+2) → x.Index ⊕ y.Index) _ => ?_).smul _).smul _)
  by_cases he : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty
  · have h1 (c : x.Index ⊕ y.Index → R) : etaTuple (G := G) (A := A) ℏ (x.withCoeff (c ∘ .inl))
        (y.withCoeff (c ∘ .inr)) (masterOrientation h t r s) hc e = ∑ p, pairTerm G A (marked e)
          he.1 he.2 hc (masterOrientation h t r s) (JetWord.owner (X ∘ e)) (JetWord.labels (X ∘ e))
            (JetWord.jets (X ∘ e)) p ⊗ₜ[ℂ] (ℏ ^ loops (k+2) p.val.card *
              collect (JetWord.degree (Sum.elim G.odd A.odd) ∘ X ∘ e) (u ∘ e) (c ∘ e)
                Finset.univ) := by
      have h2 : Sum.elim (c ∘ .inl) (c ∘ .inr) = c := Sum.elim_comp_inl_inr c
      refine (dite_eq_left he).trans (Finset.sum_congr rfl fun p _ => ?_)
      refine (etaTerm_pair G A _ _ _ _ _ _ _ _ _ p).trans ?_
      change _ ⊗ₜ[ℂ] (_ * collect _ _ (Sum.elim (c ∘ .inl) (c ∘ .inr) ∘ e) _) = _
      rw [h2]
      rfl
    rw [h1, h1, h1, h1]
    refine AffineRelation.sum fun p _ => .tmul (J := J) ?_ _
    exact (J.const q _).mul (Infinitesimals.Affine.collect hq (fun i => hm (e i)) _ _ _) hq
  · have h1 (c : x.Index ⊕ y.Index → R) : etaTuple (G := G) (A := A) ℏ (x.withCoeff (c ∘ .inl))
        (y.withCoeff (c ∘ .inr)) (masterOrientation h t r s) hc e = 0 := dite_eq_right he
    rw [h1, h1, h1, h1]
    exact .zero

end Defect.Intrinsic.Finite

/-! ### Couplings which differ by infinitesimal terms -/

section Couplings

variable {ν : Type} {H T d : ℕ} {F : PairingData ν H T}

/-- **Four interactions `g`, `u`, `v` and `w = u + q (v - g)`**, where `u - g` and `v - g` are
couplings with coefficients in the ideal `J`. -/
structure Infinitesimals.AreAffine (J : Infinitesimals P) (F : PairingData ν H T) (d : ℕ) (q : R)
    (g u v w : In F.odd H ⊗[ℂ] R) : Prop where
  left : u - g ∈ couplings P.parity F.odd H J.ideal d
  right : v - g ∈ couplings P.parity F.odd H J.ideal d
  value : AffineRelation q g u v w

variable {J : Infinitesimals P} {q : R} {g u v w : In F.odd H ⊗[ℂ] R}

/-- **Presentations by the same words.** Let `y` be a family of words with the value `g`. Then there
are additional words `z` and coefficients in `J` such that the four interactions are the values of
`y` together with the words `z` with these coefficients. -/
theorem Infinitesimals.AreAffine.exists_family (h : J.AreAffine F d q g u v w)
    (hq : P.parity q = q) {y : Family ν H R} (hy : y.Homogeneous F P d) (hg : y.value F = g) :
    ∃ (z : Family ν H R) (a b c e : y.Index ⊕ z.Index → R),
      (∀ i, J.Affine q (a i) (b i) (c i) (e i)) ∧
      ∀ s ∈ ({(a, g), (b, u), (c, v), (e, w)} : Set ((y.Index ⊕ z.Index → R) × _)),
        ((y.add z).withCoeff s.1).Homogeneous F P d ∧ ((y.add z).withCoeff s.1).value F = s.2 ∧
          (∀ i, s.1 (.inl i) = y.coeff i) ∧ ∀ i, s.1 (.inr i) ∈ P.ideal := by
  obtain ⟨B, _, V, m, b, hv, hb, ev, gv⟩ :=
    F.coupling_presentation P.parity J.ideal _ P.invol J.stable h.left
  obtain ⟨C, _, W, n, c, hw, hc, ew, gw⟩ :=
    F.coupling_presentation P.parity J.ideal _ P.invol J.stable h.right
  let z : Family ν H R := ⟨B ⊕ C, inferInstance, Sum.elim V W, Sum.elim m n, fun _ => 0⟩
  let f (p s : R) : y.Index ⊕ z.Index → R :=
    Sum.elim y.coeff (Sum.elim (fun i => p * b i) fun j => s * c j)
  have key (p s : R) (ep : P.parity p = p) (es : P.parity s = s) (x : In F.odd H ⊗[ℂ] R)
      (hx : x = g + ((LinearMap.mulLeft ℂ p).lTensor _ (u - g) +
        (LinearMap.mulLeft ℂ s).lTensor _ (v - g))) :
      ((y.add z).withCoeff (f p s)).Homogeneous F P d ∧
        ((y.add z).withCoeff (f p s)).value F = x ∧ (∀ i, f p s (.inl i) = y.coeff i) ∧
          ∀ i, f p s (.inr i) ∈ P.ideal := by
    refine ⟨?_, ?_, fun _ => rfl, ?_⟩
    · rintro (i | i | i)
      · exact hy i
      · refine ⟨hv i, ?_⟩
        change P.parity (p * b i) = (-1 : ℂ)^m i • (p * b i)
        rw [map_mul, ep, ev, mul_smul_comm]
      · refine ⟨hw i, ?_⟩
        change P.parity (s * c i) = (-1 : ℂ)^n i • (s * c i)
        rw [map_mul, es, ew, mul_smul_comm]
    · rw [hx, ← gv, ← gw, ← hg]
      refine (Fintype.sum_sum_type _).trans (congrArg _ ((Fintype.sum_sum_type _).trans ?_))
      simp only [PairingData.present, map_sum, LinearMap.lTensor_tmul]
      rfl
    · rintro (i | i)
      exacts [J.le (Ideal.mul_mem_left _ _ (hb i)), J.le (Ideal.mul_mem_left _ _ (hc i))]
  refine ⟨z, f 0 0, f 1 0, f 0 1, f 1 q, ?_, ?_⟩
  · rintro (i | i | i)
    · exact J.const q _
    · change J.Affine q (0 * b i) (1 * b i) (0 * b i) (1 * b i)
      rw [zero_mul, one_mul]
      exact ⟨by simpa using hb i, by simp, by simp⟩
    · change J.Affine q (0 * c i) (0 * c i) (1 * c i) (q * c i)
      rw [zero_mul, one_mul]
      exact ⟨by simp, by simpa using hc i, by simp⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact key _ _ (map_zero _) (map_zero _) _ (by simp)
    · exact key _ _ (map_one _) (map_zero _) _ (by simp)
    · exact key _ _ (map_zero _) (map_one _) _ (by simp)
    · exact key _ _ (map_one _) hq _ (by
        have h1 := h.value
        rw [AffineRelation] at h1
        rw [h1]
        simp [← add_assoc])

end Couplings

end HTProof.Pairing
end
