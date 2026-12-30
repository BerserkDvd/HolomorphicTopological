module

public import HTProof.Uniform.MesonCouplings
public import HTProof.Uniform.SingletMesonValues

/-!
# Uniform couplings with singlets and mesons

Layer F, for statements M8 and M9 of `SPEC.md`, section 8, together. Let `o` and `f` be two types, `o ≠ f`, of each of
which there is exactly one index. The uniform couplings with singlets and mesons (`singletMesonCouplings`) satisfy the
conditions of M8 for the type `o` and those of M9 for the type `f`.

* `mem_singletMesonCouplings_iff`: they are the sums of families of products of singlets, mesons and closed words in the
  other letters, with coefficients without `ν_o` and `ν_f`, and without constant term for a single singlet.
* `toMesons_singlets`, `exists_singletLift`, `singletMesonValue_toMesons`: the map `Φ` of M9 maps the uniform couplings
  with singlets of M8, for which `f` is one of the other types, onto those with singlets and mesons, and it does not
  change the values.
* `singletMeson_eq_zero_of_values`: a uniform coupling with singlets and mesons is zero if its values are zero for all
  finite sets of indices with one index of the type `o` and one of the type `f`, and for all complex `κ ≠ 0`. The
  condition on the fields of the type `o` in M8 is not needed for this.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν R : Type} [Ring R] [Algebra ℂ R] {o f : A} {odd : ι → Bool} {q : Types ι A} {H : ℕ}

/-! ## Uniform couplings with singlets and mesons -/

variable {P : Parameters R} {free : ι → Prop} {d : ℕ}

/-- **The uniform couplings with singlets and mesons**, of the parity `d`. They satisfy the conditions of M8 for the
type `o` and those of M9 for the type `f`. By `mem_singletMesonCouplings_iff` they are the combinations of products of
singlets, mesons and closed words without the types `o` and `f`. The coefficients are polynomials in the variable `ħ`
and the `ν_a`, `a ≠ o, f`. For a single singlet without other words there is no constant term. -/
def singletMesonCouplings (odd : ι → Bool) (q : Types ι A) (o f : A) (H : ℕ) (P : Parameters R) (free : ι → Prop)
    (d : ℕ) : Submodule ℂ (Classes odd H ⊗[ℂ] Coeff A R) :=
  singletCouplings odd q o H P free d ⊓ mesonCouplings odd q f H P free d

theorem singletMesonCouplings_le : singletMesonCouplings odd q o f H P free d ≤ couplings odd q H P free d :=
  inf_le_left.trans singletCouplings_le

/-- The projection to the products of words in which every word has at most one letter with rows of the type `f`. -/
theorem exists_mesonProjection (odd : ι → Bool) (q : Types ι A) (H : ℕ) (f : A) :
    ∃ L : Classes odd H →ₗ[ℂ] Classes odd H, ∀ X : TraceWord q H,
      L (X.class' odd) = if X.Mesonic f then X.class' odd else 0 := by
  obtain ⟨L, hL⟩ := exists_classMap (q := q) (fun (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) =>
    if OneStop (rowsOf q f i) π then traceClass odd H i π ∘ₗ jetClass k H else 0) (fun {k k'} i π ρ Q _ => by
      have h : OneStop (rowsOf q f (i ∘ ρ.symm)) (ρ.permCongr π) ↔ OneStop (rowsOf q f i) π := by
        refine ⟨fun h => ?_, fun h => h.permCongr ρ⟩
        have h1 := h.permCongr ρ.symm
        have h2 : ρ.symm.permCongr (ρ.permCongr π) = π := by ext s; simp
        have h3 : rowsOf q f (i ∘ ρ.symm) ∘ ρ.symm.symm = rowsOf q f i := by funext s; simp [rowsOf]
        rwa [h2, h3] at h1
      by_cases h1 : OneStop (rowsOf q f i) π
      · rw [ite_eq_left h1, ite_eq_left (h.mpr h1), LinearMap.comp_apply, LinearMap.comp_apply, traceClass_renumber]
      · rw [ite_eq_right h1, ite_eq_right (h.not.mpr h1), LinearMap.zero_apply, LinearMap.zero_apply, smul_zero])
    fun {k} i π a Q _ => by
      split_ifs
      · rw [LinearMap.comp_apply, traceClass_apply, traces_total, wordClass_derivative]
      · rfl
  refine ⟨L, fun X => (hL X).trans ?_⟩
  split_ifs <;> rfl

/-- **The uniform couplings with singlets and mesons are the sums of families** of products of singlets, mesons and
closed words. -/
theorem mem_singletMesonCouplings_iff (hof : o ≠ f) {y : Classes odd H ⊗[ℂ] Coeff A R} :
    y ∈ singletMesonCouplings odd q o f H P free d ↔ ∃ g : TraceFamily q H (Coeff A R), g.Good odd P free d ∧
      g.Singlet o ∧ g.Mesonic f ∧ (∀ i, Coeff.atOne o (g.coeff i) = g.coeff i) ∧ g.sum odd = y := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨g, h1, h2, h3, h4, h5⟩ =>
    ⟨mem_singletCouplings_iff.mpr ⟨g, h1, h2, h4, h5⟩, mem_mesonCouplings_iff.mpr ⟨g, h1, h3, h5⟩⟩⟩
  obtain ⟨g, h3, h4, h5, rfl⟩ := mem_singletCouplings_iff.mp h1
  obtain ⟨g', -, h6, h7⟩ := mem_mesonCouplings_iff.mp h2
  obtain ⟨L, hL⟩ := exists_mesonProjection odd q H f
  -- take the products of mesons and the terms of the coefficients without `ν_f`
  let w : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
    MvPolynomial.aeval fun v => if v = some f then 0 else MvPolynomial.X v
  have hw1 : w.comp (Coeff.oneAt f) = Coeff.oneAt f := MvPolynomial.algHom_ext fun v => by
    by_cases h : v = some f <;> simp [w, h]
  have hw2 : (Coeff.oneAt f).comp w = w := MvPolynomial.algHom_ext fun v => by
    by_cases h : v = some f <;> simp [w, h]
  have hw3 : (Coeff.oneAt o).comp w = w.comp (Coeff.oneAt o) := MvPolynomial.algHom_ext fun v => by
    by_cases h : v = some f
    · simp [w, h, hof.symm]
    · by_cases h' : v = some o <;> simp [w, h, h', hof]
  have hw4 (c : Coeff A R) : Coeff.atOne o (Coeff.specialize w c) = Coeff.specialize w (Coeff.atOne o c) :=
    (Coeff.specialize_comp _ _ c).trans ((congrArg (Coeff.specialize · c) hw3).trans (Coeff.specialize_comp _ _ c).symm)
  let g₁ : TraceFamily q H (Coeff A R) := ⟨{i // (g.word i).Mesonic f}, inferInstance, fun i => g.word i.1,
    fun i => g.parity i.1, fun i => Coeff.specialize w (g.coeff i.1)⟩
  refine ⟨g₁, fun i => (h3.specialize w) i.1, fun i => ⟨(h4 i.1).1, (h4 i.1).2.1, fun h => ?_⟩, fun i => ⟨i.2, ?_⟩,
    fun i => ?_, ?_⟩
  · refine (congrArg Coeff.constant (hw4 _)).trans ((Coeff.constant_specialize (fun v => ?_) _).trans ((h4 i.1).2.2 h))
    by_cases h' : v = some f <;> simp [w, h']
  · exact (Coeff.specialize_comp _ _ _).trans (congrArg (Coeff.specialize · _) hw2)
  · exact (hw4 _).trans (congrArg _ (h5 i.1))
  · let U := TensorProduct.map L (Coeff.specialize (R := R) w).toLinearMap
    have h8 : U (g'.sum odd) = g'.sum odd := by
      rw [TraceFamily.sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.map_tmul, hL, ite_eq_left (h6 i).1]
      refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
      change Coeff.specialize w (g'.coeff i) = g'.coeff i
      rw [← (h6 i).2]
      exact (Coeff.specialize_comp _ _ _).trans (congrArg (Coeff.specialize · _) hw1)
    have h9 (i) : U ((g.word i).class' odd ⊗ₜ[ℂ] g.coeff i) = if (g.word i).Mesonic f then
        (g.word i).class' odd ⊗ₜ[ℂ] Coeff.specialize w (g.coeff i) else 0 := by
      rw [TensorProduct.map_tmul, hL]
      split_ifs
      · rfl
      · rw [zero_tmul]
    rw [← h7, ← h8, h7, TraceFamily.sum, TraceFamily.sum, map_sum, Finset.sum_congr rfl fun i _ => h9 i,
      ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => (g.word i).Mesonic f) (fun i => by simp) fun i =>
      (g.word i).class' odd ⊗ₜ[ℂ] Coeff.specialize w (g.coeff i)).symm

/-! ## The map `Φ` -/

section Mesons

variable (hof : o ≠ f)
include hof

/-- If the words are cut into mesons, the singlets are words of their own, and the coefficients are allowed. -/
theorem TraceFamily.Singlet.cut {g : TraceFamily q H (Coeff A R)} (hg : g.Singlet o) : (g.cut f).Singlet o :=
  fun i => by
    have h1 : ((g.word i).cut f).Alone o := (hg i).1.same (singlet_not_rowsOf hof _) same_cut
    refine ⟨h1, h1.exponent_pos (g.word i).pos, fun h2 => ?_⟩
    change Coeff.constant (Coeff.atOne o (Coeff.loop _ * Coeff.fold f (g.coeff i))) = 0
    rw [map_mul, map_mul, Coeff.atOne_fold_comm hof, Coeff.constant_fold,
      (hg i).2.2 ((hg i).1.exponent_same (singlet_not_rowsOf hof _) same_cut h2), mul_zero]

/-- If the mesons are joined, the singlets are words of their own, and the coefficients are allowed. -/
theorem TraceFamily.Singlet.join {g : TraceFamily q H (Coeff A R)} (hg : g.Singlet o) : (g.join f).Singlet o :=
  fun i => by
    have h0 := (exists_join (rowsOf q f (g.word i).label) (g.word i).next).choose_spec.1
    have h1 : ((g.word i).join f).Alone o := (hg i).1.same (singlet_not_rowsOf hof _) h0
    refine ⟨h1, h1.exponent_pos (g.word i).pos, fun h2 => ?_⟩
    change Coeff.constant (Coeff.atOne o (Coeff.unfold f (g.coeff i))) = 0
    rw [Coeff.atOne_unfold_comm hof, Coeff.constant_unfold,
      (hg i).2.2 ((hg i).1.exponent_same (singlet_not_rowsOf hof _) h0 h2)]

/-- **The map `Φ` maps uniform couplings with singlets to uniform couplings with singlets and mesons.** -/
theorem toMesons_singlets {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ singletCouplings odd q o H P free d) :
    toMesons q f y ∈ singletMesonCouplings odd q o f H P free d := by
  obtain ⟨g, h1, h2, h3, rfl⟩ := mem_singletCouplings_iff.mp hy
  refine (mem_singletMesonCouplings_iff hof).mpr ⟨g.cut f, h1.cut, h2.cut hof, g.cut_mesonic, fun i => ?_,
    g.toMesons_sum.symm⟩
  change Coeff.atOne o (Coeff.loop _ * Coeff.fold f (g.coeff i)) = Coeff.loop _ * Coeff.fold f (g.coeff i)
  rw [map_mul, Coeff.atOne_loop, Coeff.atOne_fold_comm hof, h3 i]

/-- **The map `Φ` is surjective**: every uniform coupling with singlets and mesons is the image of a uniform coupling
with singlets. -/
theorem exists_singletLift {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ singletMesonCouplings odd q o f H P free d) :
    ∃ x ∈ singletCouplings odd q o H P free d, toMesons q f x = y := by
  obtain ⟨g, h1, h2, h3, h4, rfl⟩ := (mem_singletMesonCouplings_iff hof).mp hy
  exact ⟨_, mem_singletCouplings_iff.mpr ⟨g.join f, h1.join, h2.join hof, fun i =>
    (Coeff.atOne_unfold_comm hof _).trans (congrArg _ (h4 i)), rfl⟩, h3.toMesons_join⟩

/-- **The map `Φ` does not change the values** of the couplings with singlets, if there is one index of the type
`f`. -/
theorem singletMesonValue_toMesons {τ : I → A} [Fintype I] (hτ : sizes τ f = 1) {T : ℕ} (F : PairingData ν H T)
    (e : Names q τ odd F.odd) (κ : Subalgebra.center ℂ R) {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ singletCouplings odd q o H P free d) :
    singletMesonValue o f F e κ (sizes τ) (toMesons q f y) = singletValue o F e κ (sizes τ) y := by
  obtain ⟨g, -, h1, -, rfl⟩ := mem_singletCouplings_iff.mp hy
  rw [TraceFamily.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (g.word i).closed
  rw [TraceWord.class', toMesons_traceClass (g.word i).pos h2, singletMesonValue_traceClass F e κ _
    (closed_same h2 same_cut), traceSum_same hτ h2 same_cut, singletValue_traceClass F e κ _ h2]
  refine congrArg (traceSum _ _) (funext fun y => congrArg (_ ⊗ₜ[ℂ] ·) ?_)
  rw [singletMesonWeight_fold hof hτ, (h1 i).1.exponent_cut (singlet_not_rowsOf hof _)]

end Mesons

/-! ## Values -/

section Values

variable {τ : I → A} {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I]

/-- **The parities and the coefficients of the value.** The parameters `P.atLoop ħ hħ` are those of `P` with the loop
parameter `ħ`, which can be any even element. -/
theorem TraceFamily.Good.expand_singletMeson {g : TraceFamily q H (Coeff A R)} (hg : g.Good odd P free d) (N : A → ℕ)
    {κ : R} (hκ : P.parity κ = κ) {ħ : R} (hħ : P.parity ħ = ħ) :
    (g.expandWith e (g.singletMesonCoeff o f (P.evenCentral κ hκ) N)).Homogeneous F (P.atLoop ħ hħ) d ∧
      ∀ i, (g.expandWith e (g.singletMesonCoeff o f (P.evenCentral κ hκ) N)).coeff i ∈ P.ideal ∨
        ∀ s, ∃ x : Entry q τ, free x.1.1 ∧
          ((g.expandWith e (g.singletMesonCoeff o f (P.evenCentral κ hκ) N)).word i).label s = e.name x := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => (hg i.1).2.2.imp (fun h => ?_) fun h s => ⟨_, h s, rfl⟩⟩
  · rw [← (hg i.1).1]
    exact congrArg (fun k => (-1 : ℂ) ^ (k + g.parity i.1)) ((g.word i.1).degree_entry e i.2)
  · refine (singletWeight_parity P hκ _ _).trans ?_
    rw [AlgHom.toLinearMap_apply, Coeff.parity_specialize, (hg i.1).2.1, map_smul, map_smul]
    rfl
  · exact singletWeight_mem P (Coeff.specialize_mem_ideal _ P h)

/-- The value of a uniform coupling without free letters is a coupling. -/
theorem singletMesonValue_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P (fun _ => False) d)
    (N : A → ℕ) {κ : R} (hκ : P.parity κ = κ) :
    singletMesonValue o f F e (P.evenCentral κ hκ) N y ∈ Operator.couplings P.parity F.odd H P.ideal d := by
  obtain ⟨g, hg, rfl⟩ := mem_couplings_iff.mp hy
  obtain ⟨h1, h2⟩ := hg.expand_singletMeson (o := o) (f := f) F e N hκ hκ
  rw [g.singletMesonValue_sum]
  refine Family.value_mem (P := P.atLoop κ hκ) h1 fun i => (h2 i).resolve_right fun h => ?_
  obtain ⟨x, hx, -⟩ := h ⟨0, ((g.expandWith e _).word i).pos⟩
  exact hx

end Values

/-! ## Faithfulness -/

section Faithful

/-- **Indices for given letters**, as in `exists_singletIndices`, with one index of the type `o` and one of the type
`f`. The letters of all other types have different indices. -/
theorem exists_singletMesonIndices {k : ℕ} (c : Fin k → A) (N : A → ℕ) (h0 : N o = 1) (h1 : N f = 1)
    (h : ∀ a, a ≠ o → a ≠ f → Nat.card {s // c s = a} ≤ N a) (hN : {a | N a ≠ Nat.card {s // c s = a}}.Finite) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → A) (r : Fin k → I),
      (∀ s s', c s ≠ o → c s ≠ f → r s = r s' → s = s') ∧ (∀ s, τ (r s) = c s) ∧ sizes τ = N := by
  -- the letters of other types than `f`
  let e := Fintype.equivFin {s // c s ≠ f}
  let c' (t) : A := c (e.symm t).1
  have hc (a : A) (ha : a ≠ f) : Nat.card {t // c' t = a} = Nat.card {s // c s = a} :=
    Nat.card_congr ((e.symm.subtypeEquiv fun _ => Iff.rfl).trans
      (Equiv.subtypeSubtypeEquivSubtype fun {s} (hs : c s = a) => hs ▸ ha))
  have hf : Nat.card {t // c' t = f} = 0 := by
    have : IsEmpty {t // c' t = f} := ⟨fun t => (e.symm t.1).2 t.2⟩
    exact Nat.card_of_isEmpty
  obtain ⟨I, _, τ, r, hr, hr', hτ⟩ := exists_singletIndices (o := o) c' N h0 (fun a ha => by
      by_cases ha' : a = f
      · rw [ha', hf]
        exact Nat.zero_le _
      · rw [hc a ha']
        exact h a ha ha') ((hN.union (Set.finite_singleton f)).subset fun a ha => by
          by_cases ha' : a = f
          · exact .inr ha'
          · exact .inl (by rwa [Set.mem_ofPred_eq, hc a ha'] at ha))
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_eq_one_iff_unique.mp ((congrFun hτ f).trans h1)).2
  refine ⟨I, inferInstance, τ, fun s => if hs : c s ≠ f then r (e ⟨s, hs⟩) else p, fun s s' hs hs' h2 => ?_,
    fun s => ?_, hτ⟩
  · have h3 (t : {s // c s ≠ f}) : c' (e t) = c t.1 := congrArg (fun t => c t.1) (e.symm_apply_apply t)
    dsimp only at h2
    rw [dite_eq_left hs'] at h2
    split_ifs at h2 with h4
    · exact congrArg Subtype.val (e.injective (hr _ _ (by rw [h3]; exact hs) h2))
    · refine absurd ?_ hs'
      rw [← h3 ⟨s, hs'⟩, ← hr', h2, hp]
  · dsimp only
    split_ifs with hs
    · rw [hr']
      exact congrArg (fun t => c t.1) (e.symm_apply_apply ⟨s, hs⟩)
    · exact hp.trans (not_not.mp hs).symm

/-- The value of a coefficient without `ν_o` is, up to the powers of `κ`, that of M9 for the loop parameter `κ²`. -/
theorem singletMesonWeight_number (P : Parameters R) (z : ℂ) {N N' : A → ℕ} (hN : ∀ a, a ≠ o → a ≠ f → N a = N' a)
    {j : ℕ} {c : Coeff A R} (hof : o ≠ f) (hc : Allowed o j c) (h1 : Coeff.atOne o c = c) :
    z ^ 2 • singletMesonWeight o f (P.evenCentral _ (P.parity.commutes z)) N j c =
      z ^ j • Coeff.loopValue f (P.atNumber (z ^ 2)) N' c := by
  have h2 : Coeff.atOne o (Coeff.unfold f c) = Coeff.unfold f c := by rw [Coeff.atOne_unfold_comm hof, h1]
  refine singletWeight_number P z (fun a ha => ?_) ⟨hc.1, fun hj => ?_⟩ h2
  · by_cases h : a = f
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h, hN a ha h]
  · exact (congrArg _ h2).trans ((Coeff.constant_unfold c).trans ((congrArg _ h1).symm.trans (hc.2 hj)))

/-- A singlet or a letter with rows of the type `f` is the only one in its word. -/
theorem Alone.oneStop_or {k : ℕ} {c : Fin k → A} {S : Fin k → Prop} {π : Perm (Fin k)} (h : Alone o c π)
    (h' : OneStop S π) : OneStop (fun s => c s = o ∨ S s) π := fun s s' hs hs' h1 => by
  rcases hs with hs | hs
  · exact (h.eq_of_mk hs h1).symm
  · rcases hs' with hs' | hs'
    · exact h.eq_of_mk hs' h1.symm
    · exact h' s s' hs hs' h1

/-- The singlets are words of their own also for another numbering of the letters. -/
theorem Alone.renumber {k k' : ℕ} {c : Fin k → A} {π : Perm (Fin k)} (h : Alone o c π) (ρ : Fin k ≃ Fin k') :
    Alone o (c ∘ ρ.symm) (ρ.permCongr π) := fun s hs => by
  rw [Equiv.permCongr_apply, h _ hs, Equiv.apply_symm_apply]

variable (hof : o ≠ f)
include hof

/-- **M5 with singlets and mesons, for sums of words.** If the value is zero for all finite sets of indices with one
index of the type `o` and one of the type `f`, and for all complex `κ ≠ 0`, the sum of products of singlets, mesons and
closed words is zero modulo total derivatives. The entries can have any names. -/
theorem TraceFamily.Singlet.meson_sum_eq_zero {g : TraceFamily q H (Coeff A R)} (hs : g.Singlet o) (hg : g.Mesonic f)
    (ho : ∀ i, Coeff.atOne o (g.coeff i) = g.coeff i) (P : Parameters R)
    (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 → sizes τ f = 1 → ∃ (ν : Type) (T : ℕ)
      (F : PairingData ν H T) (e : Names q τ odd F.odd), ∀ z : ℂ, z ≠ 0 →
        singletMesonValue o f F e (P.evenCentral _ (P.parity.commutes z)) (sizes τ) (g.sum odd) = 0) :
    g.sum odd = 0 := by
  refine g.sum_eq_zero_of_coefficients fun k a π hc => ?_
  let S := rowsOf q f a
  let j := singletMesonExponent (cycleCount π) (singlets o (q.src ∘ a)) (stops S)
  have key {i : g.Index} (ρ : Fin (g.word i).len ≃ Fin k) (hρ : (g.word i).label = a ∘ ρ) :
      Alone o (q.src ∘ a) (ρ.permCongr (g.word i).next) ∧ OneStop S (ρ.permCongr (g.word i).next) ∧
        singlets o (q.src ∘ a) = singlets o (q.src ∘ (g.word i).label) ∧
          stops S = stops (rowsOf q f (g.word i).label) := by
    have h1 : (g.word i).label ∘ ρ.symm = a := by rw [hρ]; funext s; simp
    have h2 (t : A) : rowsOf q t (g.word i).label ∘ ρ.symm = rowsOf q t a :=
      congrArg (rowsOf q t) h1
    have h3 := (hg i).1.permCongr ρ
    rw [h2 f] at h3
    refine ⟨h1 ▸ (hs i).1.renumber ρ, h3, ?_, ?_⟩
    · rw [singlets_rowsOf, singlets_rowsOf, ← h2 o, stops_permCongr]
    · rw [← stops_permCongr ρ, h2 f]
  -- if the coefficient is not zero, the singlets are words of their own, and every word has at most one letter with
  -- rows of the type `f`
  have h0 {i : g.Index} (h1 : (g.word i).coefficient odd a π ≠ 0) : Alone o (q.src ∘ a) π ∧ OneStop S π ∧
      Allowed o j (g.coeff i) ∧ j = singletMesonExponent (g.word i).words (singlets o (q.src ∘ (g.word i).label))
        (stops (rowsOf q f (g.word i).label)) := by
    obtain ⟨ρ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h3 : (g.word i).label = a ∘ ρ ∧ ρ.permCongr (g.word i).next = π := by
      by_contra h3
      exact h2 (ite_eq_right h3)
    obtain ⟨h4, h5, h6, h7⟩ := key ρ h3.1
    have h8 : j = singletMesonExponent (g.word i).words (singlets o (q.src ∘ (g.word i).label))
        (stops (rowsOf q f (g.word i).label)) := by
      rw [TraceWord.words_of_coefficient h1, ← h6, ← h7]
    rw [h3.2] at h4 h5
    refine ⟨h4, h5, ?_, h8⟩
    rw [h8]
    exact (hs i).1.allowed (singlet_not_rowsOf hof _) (hg i).1 (g.word i).pos (hs i).2
  by_cases h1 : Alone o (q.src ∘ a) π ∧ OneStop S π
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [not_not.mp fun h2 => h1 ⟨(h0 h2).1, (h0 h2).2.1⟩, zero_tmul]
  refine Coeff.eq_zero_of_loopValues P (f := f) (fun t => Nat.card {s // (q.src ∘ a) s = t}) _ ?_
    fun ħ N hħ h2 h3 hN => ?_
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul]
    exact congrArg (_ ⊗ₜ[ℂ] ·) (hg i).2
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ħ two_pos
  have hz : z ≠ 0 := fun h => hħ (by rw [h, zero_pow two_ne_zero])
  -- the numbers of indices, with one index of the type `o`
  have hN₁ (t : A) (ht : t ≠ o) : Function.update N o 1 t = N t := Function.update_of_ne ht _ _
  obtain ⟨I, _, τ, r, hr, hr', hτ⟩ := exists_singletMesonIndices (o := o) (f := f) (q.src ∘ a) (Function.update N o 1)
    (Function.update_self _ _ _) ((hN₁ f hof.symm).trans hN) (fun t ht ht' => (h2 t ht').trans (hN₁ t ht).ge)
      ((h3.union (Set.finite_singleton o)).subset fun t ht => by
        by_cases ht' : t = o
        · exact .inr ht'
        · exact .inl (by rwa [Set.mem_ofPred_eq, hN₁ t ht'] at ht))
  obtain ⟨ν, T, F, e, hF⟩ := h I τ (by rw [hτ, Function.update_self]) (by rw [hτ, hN₁ f hof.symm, hN])
  let b : Fin k → ν := e.name ∘ entries hc ⟨r, hr'⟩
  have h4 := congrArg ((coefficient b F).rTensor R) (hF z hz)
  rw [map_zero, TraceFamily.sum, map_sum, map_sum] at h4
  have h5 (i : g.Index) : z ^ 2 • (coefficient b F).rTensor R (singletMesonValue o f F e
      (P.evenCentral _ (P.parity.commutes z)) (sizes τ) ((g.word i).class' odd ⊗ₜ[ℂ] g.coeff i)) =
        z ^ j • ((g.word i).coefficient odd a π ⊗ₜ[ℂ] Coeff.loopValue f (P.atNumber (z ^ 2)) N (g.coeff i)) := by
    rw [TraceWord.class', singletMesonValue_traceClass F e _ _ (g.word i).closed, traceSum_closed (g.word i).closed,
      map_sum]
    simp only [LinearMap.rTensor_tmul]
    rw [← TensorProduct.sum_tmul]
    have h6 : ∑ p : Typed τ (q.src ∘ (g.word i).label), coefficient b F
        (F.realizeClass (e.name ∘ entries (g.word i).closed p) (jetClass _ _ (tensorJets (g.word i).jet))) =
          (g.word i).coefficient odd a π := by
      refine sum_coefficient_of F e (g.word i) hc ⟨r, hr'⟩ fun ρ hρ h7 t => ?_
      -- both permutations are the same up to the letters with rows of the types `o` and `f`
      obtain ⟨h8, h9, -⟩ := key ρ hρ
      have h10 : SameUpToStops (fun s => (q.src ∘ a) s = o ∨ S s) π (ρ.permCongr (g.word i).next) := fun s hs =>
        (hr (π s) _ (fun h => hs (.inl h)) (fun h => hs (.inr h)) (h7 s).symm).symm
      exact congrArg (fun σ : Perm (Fin k) => σ t) (h10.eq (h1.1.oneStop_or h1.2) (h8.oneStop_or h9))
    rw [h6]
    by_cases h7 : (g.word i).coefficient odd a π = 0
    · rw [h7, zero_tmul, zero_tmul, smul_zero, smul_zero]
    · obtain ⟨-, -, h8, h9⟩ := h0 h7
      rw [← tmul_smul, ← tmul_smul]
      refine congrArg (_ ⊗ₜ[ℂ] ·) ((congrArg (fun m => z ^ 2 • singletMesonWeight o f _ _ m _) h9.symm).trans ?_)
      exact singletMesonWeight_number P z (fun t ht _ => by rw [hτ, hN₁ t ht]) hof h8 (ho i)
  have h6 := congrArg (z ^ 2 • ·) h4
  simp only [Finset.smul_sum, h5, smul_zero] at h6
  rw [← Finset.smul_sum] at h6
  have h7 := (smul_eq_zero.mp h6).resolve_left (pow_ne_zero _ hz)
  rw [map_sum]
  simpa only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply] using h7

/-- **M5 with singlets and mesons.** A uniform coupling with singlets and mesons is zero if its values are zero for all
finite sets of indices with one index of the type `o` and one of the type `f`, and for all complex `κ ≠ 0`. -/
theorem singletMeson_eq_zero_of_values {y : Classes odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ singletMesonCouplings odd q o f H P free d) (h : ∀ (I : Type) [Fintype I] (τ : I → A), sizes τ o = 1 →
      sizes τ f = 1 → ∃ (ν : Type) (T : ℕ) (F : PairingData ν H T) (e : Names q τ odd F.odd), ∀ z : ℂ, z ≠ 0 →
        singletMesonValue o f F e (P.evenCentral _ (P.parity.commutes z)) (sizes τ) y = 0) : y = 0 := by
  obtain ⟨g, -, h1, h2, h3, rfl⟩ := (mem_singletMesonCouplings_iff hof).mp hy
  exact h1.meson_sum_eq_zero hof h2 h3 P h

end Faithful

end HTProof.Uniform
end
