module

public import HTProof.Defect.Theory
public import HTProof.Fields.AddedPotential
public import HTProof.Fields.RestrictedLetters
public import HTProof.Fields.SourceDescent
public import HTProof.Fields.SourcedBackground

/-!
# Backgrounds in a theory which is linear in the momenta

Layer D, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a density
`F = ∑ b_a Q^a + W` which is linear in the momenta (`MomentumData`), and the defect is `ℂ^h × ℝ^t`.
Let `F` define a theory. For the elements `m` of a finite set `M` let `O_(m,I)` be operators without
momenta as in `SourceDescent.lean`: the variation of `O_m = O_(m,∅)` is a total derivative along the
defect. By `Descent.consistent` the density with the backgrounds `e_m` in front of the `O_m` defines
a theory in the bulk.

* `Descent.solution_iff`: let `δ` be a coupling on the defect without momenta of the bulk, `x` a
  small even parameter and `k_(m,n)` even parameters. The bulk with the backgrounds, with the
  parameter `x`, and the defect with the coupling `δ + ∑ ∂^n f_(m,∅) ⊗ k_(m,n)` define a theory if
  and only if

    `η_Y(F ⊗ x, δ) + (-1)^d ∑ [∂^n O_(m,∅)|_Y] ⊗ x k_(m,n) = 0`,

  where `d` is the dimension of the bulk and `n` is the order of the normal derivatives. So an
  anomaly of the defect of this form can be cancelled by backgrounds.
* `Descent.solution_add_iff`: finitely many densities `O_i` without momenta, for which every `𝒬 O_i`
  is a total derivative, can be added to the bulk with their own small even coefficients. The
  condition remains the same.

The proof uses the formula `FiniteCoupling.eta_sourced` for the vector field on the coupling of the
defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct Defect.Intrinsic Operator.PairingData
open scoped Classical

namespace Operator.MomentumData

variable {κ M : Type} {h t r s : ℕ} {q : κ → Bool} (D : MomentumData (h+r) (t+s) q)

/-! ### Defects with sources -/

/-- The words of a density which is linear in the momenta can be joined only once: they have at most
one momentum, and every pairing contains a momentum. -/
theorem density_attached [Fintype κ] : D.density ∈ wordSpan (cotangentOdd (h+r) (t+s) q)
    (AttachedLetters (cotangent (h+r) (t+s) q) fun i => i.isRight = true) := by
  refine wordSpan_mono _ (fun n a ha => ⟨ha, fun i j hp => ?_⟩) D.density_word
  rcases hp with hp | hp
  · exact (em _).imp_right fun hi => not_not.mp (mt (cotangent_ends _ _ hp).mpr hi)
  · exact (em _).imp_right fun hi => (cotangent_ends _ _ hp).mpr hi

/-- The letters of an operator without momenta are paired only with momenta. -/
theorem baseJets_spectator {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
    (hx : x ∈ baseJets (h+r) (t+s) q) : x ∈ wordSpan (cotangentOdd (h+r) (t+s) q)
      (SpectatorLetters (cotangent (h+r) (t+s) q) fun i => i.isRight = true) := by
  refine wordSpan_mono _ (fun n a ha i => ?_) (adjoin_wordSpan _ _ hx)
  obtain ⟨c, hc⟩ := ha i
  have h0 : ¬(a i).isRight = true := by
    rw [← hc]
    exact Bool.false_ne_true
  exact ⟨h0, fun j hp => hp.elim (fun hp => not_not.mp (mt (cotangent_ends _ _ hp).mpr h0))
    fun hp => (cotangent_ends _ _ hp).mpr h0⟩

/-- The fields `X^a` are no momenta. -/
theorem not_isRight {i : κ ⊕ κ} (hi : i ∈ Set.range (Sum.inl : κ → κ ⊕ κ)) :
    ¬i.isRight = true := by
  obtain ⟨a, rfl⟩ := hi
  exact Bool.false_ne_true

variable {κ' R : Type} [Ring R] [Algebra ℂ R] {A : PairingData κ' h t} {P : Parameters R}
  {D} [Fintype κ] [Fintype M]

/-- **The criterion for a defect with sources.** Let the density `F` define a theory in the bulk,
and let the coupling `δ` on the defect contain no momenta of the bulk. The bulk with the
backgrounds, with the parameter `x`, and the coupling `δ + ∑_(m,n) ∂^n f_(m,∅) ⊗ k_(m,n)` on the
defect define a theory with a defect if and only if

  `η_Y(F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_(m,∅)|_Y] ⊗ x k_(m,n) = 0`,

where `d` is the dimension of the bulk. The even parameters `k_(m,n)` need not be small. -/
theorem Descent.solution_iff (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P}
    (hδ : LettersFrom (Set.range Sum.inl) δ)
    (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n) :
    HTProof.Defect.Solution (sourced M (cotangent (h+r) (t+s) q)) A hd hc
      (consistent X hF).compatible P
      ((sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx')
      (((intoSourcedMap M (cotangent (h+r) (t+s) q) A).coupling δ).add
        (sourceCoupling _ A P k hk)) ↔
      (HTProof.Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
        ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support,
          (theory (cotangent (h+r) (t+s) q).odd A r).localClass (restrictOp _ A
            (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  obtain ⟨y, hy, hy'⟩ := hδ
  have h1 := FiniteCoupling.eta_sourced_eq_zero_iff (P := P) (cotangent_compatible (h+r) (t+s) q) hA
    hd hc hF.homogeneous D.density_attached (O := fun m => (X m).operator) (fun m => (X m).parity)
    (fun m I => baseJets_spectator ((X m).base I)) hx hx' (g := 0) (zero_mem _) hy
    (fun i a c hi => not_isRight (hy' i a c hi)) k hk
  have h2 : (intoSourced M (cotangent (h+r) (t+s) q)).space
      (0 : (cotangent (h+r) (t+s) q).SpaceAt P (h+r+(t+s))) = 0 := Subtype.ext (map_zero _)
  rw [h2, zero_add, zero_add] at h1
  exact Iff.trans ⟨fun S => S.defect, fun S => ⟨(consistent X hF).eta_loop P hx hx' _, S⟩⟩ h1

section Potential

omit [Fintype κ] in
/-- The image of a density without momenta contains no momenta. -/
theorem Descent.intoCotangent_base {κ' : Type} (o' : κ' → Bool)
    {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
    (intoCotangent q o' (h+r) (t+s)).alg x ∈ baseJets (h+r) (t+s) (Sum.elim q o') := by
  refine LetterMap.alg_mem_letterAlgebra ?_ hx
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl⟩

/-- The coupling with the density `data` in terms of the letters of the theory with the
backgrounds. -/
theorem Descent.split_interaction (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) : LetterMap.space (F := cotangent (h+r) (t+s) (fieldOdd M h t q))
      (F' := sourced M (cotangent (h+r) (t+s) q)) (splitCotangent q (sourceOdd M h t) _ _)
        ((data X).interaction hF.pos P hx hx') =
      (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx' :=
  (LetterMap.space_coupling _ _ hx hx').trans
    (PairingData.coupling_congr _ P (split_density X) _ _ hx hx')

omit [Fintype κ] [Fintype M] in
/-- The coupling with a density `O` in terms of the letters of the theory with the backgrounds. -/
theorem Descent.split_potential {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
    (hp : Homogeneous (cotangentOdd (h+r) (t+s) q) (h+r+(t+s)) O) {k' : R} (hk : k' ∈ P.ideal)
    (hk' : P.parity k' = k') :
    LetterMap.space (F := cotangent (h+r) (t+s) (fieldOdd M h t q))
      (F' := sourced M (cotangent (h+r) (t+s) q)) (splitCotangent q (sourceOdd M h t) _ _)
        ((cotangent (h+r) (t+s) (fieldOdd M h t q)).coupling P
          ((intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous hp) hk hk') =
      (intoSourced M (cotangent (h+r) (t+s) q)).space
        ((cotangent (h+r) (t+s) q).coupling P hp hk hk') :=
  (LetterMap.space_coupling _ _ hk hk').trans
    ((PairingData.coupling_congr _ P (split_image O) _ _ hk hk').trans
      (LetterMap.space_coupling (F' := sourced M (cotangent (h+r) (t+s) q)) _ hp hk hk').symm)

variable {ν : Type} [Fintype ν] {O : ν → Alg (cotangentOdd (h+r) (t+s) q) (h+r)}
  (hO : ∀ i, O i ∈ baseJets (h+r) (t+s) q)
  (hp : ∀ i, Homogeneous (cotangentOdd (h+r) (t+s) q) (h+r+(t+s)) (O i))
  (hQ : ∀ i, (cotangent (h+r) (t+s) q).localClass (D.charge (O i)) = 0) {x : R} {k' : ν → R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : ∀ i, k' i ∈ P.ideal)
  (hk' : ∀ i, P.parity (k' i) = k' i)

include hO hQ in
/-- **The bulk with the backgrounds and additional densities without momenta** `O_i`, with their own
coefficients `k'_i`, solves the equation of the bulk, if every `𝒬 O_i` is a total derivative, up to
a constant. -/
theorem Descent.bulk_add (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) (z : ℂ) :
    (sourced M (cotangent (h+r) (t+s) q)).eta hF.pos (consistent X hF).compatible (P.withLoop z)
      (∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx') =
          0 := by
  let C := cotangent (h+r) (t+s) (fieldOdd M h t q)
  let C' := sourced M (cotangent (h+r) (t+s) q)
  let L := splitCotangent q (sourceOdd M h t) (h+r) (t+s)
  let g (i : ν) := C.coupling P ((intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous (hp i))
    (hk i) (hk' i)
  have h1 : L.space (F := C) (F' := C') ((data X).interaction hF.pos P hx hx' + ∑ i, g i) =
      ∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        C'.coupling P (consistent X hF).homogeneous hx hx' := by
    refine (LetterMap.space_add (F := C) (F' := C') L _ _).trans ((add_comm _ _).trans ?_)
    refine congrArg₂ (· + ·) ((LetterMap.space_sum (F := C) (F' := C') L g).trans ?_)
      (split_interaction X hF hx hx')
    exact Finset.sum_congr rfl fun i _ => split_potential (M := M) (hp i) (hk i) (hk' i)
  have h2 (i : ν) : C.localClass
      ((data X).charge ((intoCotangent q (sourceOdd M h t) _ _).alg (O i))) = 0 := by
    rw [charge_image]
    exact map_class (G := cotangent (h+r) (t+s) q) (G' := C) (intoCotangent q _ _ _).alg
      (LetterMap.alg_derivative _) (hQ i)
  have h3 := (data X).eta_add_family (fun i => intoCotangent_base (sourceOdd M h t) (hO i))
    (fun i => (intoCotangent q (sourceOdd M h t) _ _).alg_homogeneous (hp i)) hF.pos (P.withLoop z)
      hx hx' hk hk'
  rw [Finset.sum_eq_zero fun i _ => (congrArg (· ⊗ₜ[ℂ] _) (h2 i)).trans (zero_tmul _ _), smul_zero,
    add_zero] at h3
  have h4 := h3.trans (congrArg Subtype.val ((data_consistent X hF).eta_loop P hx hx' z))
  refine Subtype.ext ((congrArg (fun g => (C'.eta hF.pos
    (consistent X hF).compatible (P.withLoop z) g).val) h1).symm.trans ?_)
  exact (LetterMap.eta_space (splitCotangent_preserves q (sourceOdd M h t)) hF.pos
    (cotangent_compatible _ _ _) (consistent X hF).compatible z _).trans
      ((congrArg _ h4).trans (map_zero _))

include hO hQ in
/-- **Terms without momenta do not change the criterion.** Add to the bulk of `solution_iff`
finitely many densities `O_i` without momenta, for example a superpotential and a Chern–Simons term,
with their own small even coefficients `k'_i`. If every `𝒬 O_i` is a total derivative, up to a
constant, the condition for the backgrounds and the coupling of the defect is the same as without
them. -/
theorem Descent.solution_add_iff (X : M → D.Descent)
    (hF : (cotangent (h+r) (t+s) q).Consistent D.density) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P}
    (hδ : LettersFrom (Set.range Sum.inl) δ)
    (k : M → (Fin r → ℕ) →₀ R) (hks : ∀ m n, P.parity (k m n) = k m n) :
    HTProof.Defect.Solution (sourced M (cotangent (h+r) (t+s) q)) A hd hc
      (consistent X hF).compatible P
      (∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk i) (hk' i)) +
        (sourced M (cotangent (h+r) (t+s) q)).coupling P (consistent X hF).homogeneous hx hx')
      (((intoSourcedMap M (cotangent (h+r) (t+s) q) A).coupling δ).add
        (sourceCoupling _ A P k hks)) ↔
      (HTProof.Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
        ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val +
        (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support,
          (theory (cotangent (h+r) (t+s) q).odd A r).localClass (restrictOp _ A
            (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  let G := cotangent (h+r) (t+s) q
  have hG := cotangent_compatible (h+r) (t+s) q
  have hs (i) := baseJets_spectator (t := t) (s := s) (h := h) (r := r) (hO i)
  obtain ⟨y, hy, hy'⟩ := hδ
  have hb : ∀ k a c, (y.word k).label a = .inl c → ¬c.1.isRight = true :=
    fun i a c hi => not_isRight (hy' i a c hi)
  let W := smallSpan G P (Wall.wordsWithout (fun i => i.isRight = true) (h+r))
  have h3 : smallSpan G P {x | SpectatorLetters G (fun i => i.isRight = true) x.len x.label} ≤ W :=
    Submodule.span_mono fun _ ⟨w, hw, z⟩ => ⟨w, fun a => (hw a).1, z⟩
  let g (i : ν) := G.coupling P (hp i) (hk i) (hk' i)
  have hg (S : Finset ν) : (∑ i ∈ S, g i).val ∈ W := by
    rw [Submodule.coe_sum]
    exact sum_mem fun i _ => h3 (Wall.density_mem G (hp i) (hs i) (hk i))
  have h2 (S : Finset ν) : (FiniteCoupling.eta hd hc
      (∑ i ∈ S, g i + G.coupling P hF.homogeneous hx hx') δ).val =
        (FiniteCoupling.eta hd hc (G.coupling P hF.homogeneous hx hx') δ).val := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, zero_add]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm (g i), ← ih]
      exact FiniteCoupling.eta_add_spectator_density hG hA hd hc (hp i) (hs i) (hk i) (hk' i)
        (hg S) hy hb hF.homogeneous D.density_attached hx hx'
  have h1 := FiniteCoupling.eta_sourced_eq_zero_iff (P := P) hG hA hd hc hF.homogeneous
    D.density_attached (O := fun m => (X m).operator) (fun m => (X m).parity)
    (fun m I => baseJets_spectator ((X m).base I)) hx hx' (hg Finset.univ) hy hb k hks
  rw [h2 Finset.univ, LetterMap.space_sum] at h1
  exact Iff.trans ⟨fun S => S.defect, fun S => ⟨bulk_add hO hp hQ hx hx' hk hk' X hF _, S⟩⟩ h1

end Potential

end Operator.MomentumData

end HTProof.Pairing
end
