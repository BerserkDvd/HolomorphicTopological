module

public import HTProof.Fields.InputPermutation
public import HTProof.Fields.QuadraticPairings

/-!
# The bracket on ordered lists of letters

Layer F, statement F2. Sum all connected Laman pairings with their
Wick signs, loop parameters and diagonal signs. The bracket is linear
on the joint jet polynomial. At each input it descends modulo total
derivatives. The field algebra can be noncommutative.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n m l k H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

noncomputable def linearI (G : Graph (n+1) m) (T : ℕ) (r : Fin k → Fin (n+1)) :
    Jets (Letter m (Fin k)) H →ₗ[ℂ] Jets (Fin k) H where
  toFun := applyI G T r
  map_add' := applyI_add G T r
  map_smul' c P := by
    cases m with
    | zero => simp [applyI]
    | succ m =>
      by_cases h : G.Connected ∧ G.Laman H T
      · rw [applyI_eq G h.1 h.2, applyI_eq G h.1 h.2, map_smul, RingHom.id_apply]
      · simp [applyI,h]

theorem applyI_total (G : Graph (n+1) m) (T : ℕ) (r : Fin k → Fin (n+1))
    (P : Jets (Letter m (Fin k)) H) (v : Fin (n+1)) (a : Fin H) :
    applyI G T r (jetAt (Sum.elim G.src (Sum.elim G.tgt r)) v a * P) =
      (if v = Fin.last n then total a else 0) * applyI G T r P := by
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : G.Connected ∧ G.Laman H T
    · rw [applyI_eq G h.1 h.2, applyI_eq G h.1 h.2]
      exact contract_total G r h.1 h.2 P v a
    · simp [applyI,h]

variable {w : Fin l → Fin (n+1)} (p : Matching w)

theorem arrange_input (v : Fin (n+1)) (a : Fin H) :
    arrange p (atInput w v a) =
      jetAt (Sum.elim (graph p).src (Sum.elim (graph p).tgt (freeOwner p))) v a := by
  rw [atInput, map_sum, jetAt]
  refine Fintype.sum_equiv (places p) _ _ fun i => ?_
  rw [places_vertex p i, apply_ite (arrange p), map_zero, arrange, MvPolynomial.rename_X]
  rfl

noncomputable def wickJet (T : ℕ) : Jets (Fin l) H →ₗ[ℂ] Jets (Fin (unused p).card) H :=
  (linearI (graph p) T (freeOwner p)).comp (arrange p).toLinearMap

variable (s : Finset (Fin l)) (η : Edge l → ℂ) (L : Letters d l) (hbar : A)

noncomputable def wickTerm (T : ℕ) : Jets (Fin l) H →ₗ[ℂ] A :=
  (LinearMap.mulLeft ℂ (hbar ^ loops (n+1) p.val.card)).comp
    ((diagonal (H+T) (n+1) * wickFactor s η p) • ((freeLetters p L).realize.comp (wickJet p T)))

theorem wickTerm_apply (P : Jets (Fin l) H) :
    wickTerm p s η L hbar T P =
      hbar ^ loops (n+1) p.val.card * ((diagonal (H+T) (n+1) * wickFactor s η p) •
        (freeLetters p L).realize (applyI (graph p) T (freeOwner p) (arrange p P))) := rfl

variable (w) in
noncomputable def wickBracket (T : ℕ) : Jets (Fin l) H →ₗ[ℂ] A :=
  ∑ p : Matching w, wickTerm p s η L hbar T

theorem wickTerm_total (hh : ∀ a, d.D a hbar = 0) (P : Jets (Fin l) H)
    (v : Fin (n+1)) (a : Fin H) :
    wickTerm p s η L hbar T (atInput w v a * P) =
      if v = Fin.last n then d.D a (wickTerm p s η L hbar T P) else 0 := by
  rw [wickTerm_apply, wickTerm_apply, map_mul (arrange p), arrange_input, applyI_total]
  split
  · rw [Letters.realize_total, d.leibniz, derivative_const_pow hbar hh, zero_mul,
      zero_add, map_smul]
  · simp

variable (w) in
theorem wickBracket_total (T : ℕ) (hh : ∀ a, d.D a hbar = 0) (P : Jets (Fin l) H)
    (v : Fin (n+1)) (a : Fin H) :
    wickBracket w s η L hbar T (atInput w v a * P) =
      d.D a (if v = Fin.last n then wickBracket w s η L hbar T P else 0) := by
  simp only [wickBracket, LinearMap.sum_apply, wickTerm_total _ _ _ L hbar hh]
  split <;> simp

variable (w) in
noncomputable def wickOnQuotient (T : ℕ) (hh : ∀ a, d.D a hbar = 0) :
    (Jets (Fin l) H ⧸ inputDerivatives w H) →ₗ[ℂ] A ⧸ outputDerivatives d :=
  (inputDerivatives w H).mapQ _ (wickBracket w s η L hbar T) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,a,P,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, wickBracket_total _ _ _ _ _ _ hh]
    exact Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range (d.D a) from ⟨_,rfl⟩))

end HTProof.Pairing
