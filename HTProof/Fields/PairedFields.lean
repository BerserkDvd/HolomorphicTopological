module

public import HTProof.Fields.ClassicalBracket

/-!
# Theories with finitely many paired fields

Layers F and D of `SPEC.md`, section 4.3. The formulas of `ClassicalBracket.lean` are sums over all
fields, and there the number of fields is finite. In the theory on a linear defect the restrictions
of the bulk fields with all their normal holomorphic derivatives can be infinitely many fields, but
they are not paired. Here the set of fields is arbitrary, and a finite set `S` contains all paired
fields. If the words of a density `F` of the parity of `H+T` are at tree level, then

  `η(F ⊗ r) = ½ (-1)^(H+T) ∑_(a,b ∈ S) ⟨φ^a, φ^b⟩ [E_a F · E_b F] ⊗ r²`   (`eta_paired`),

where `E_a` is the variational derivative and `[ ]` the class modulo total derivatives and
constants. For the loop parameter zero this holds for every density (`eta_paired_limit`). For an
evolutionary vector field `D` with characteristics `Q^a` which vanish for `a` outside `S`, the class
of `D F` is the sum of the classes of `Q^a · E_a F` over `a` in `S` (`localClass_vary_on`).

The variational derivative of a total derivative is zero (`euler_derivative`). So it is defined for
operators modulo total derivatives and constants (`eulerClass`), and all variational derivatives of
an operator vanish if its class is zero (`euler_class`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

namespace PairingData

section Paired

variable {ι : Type} {H T m n : ℕ} (G : PairingData ι H T) (S : Finset ι)

/-- The classical bracket of a density with itself, as a sum over a finite set `S` which contains
all paired fields. There can be infinitely many other fields. -/
def pairedBracket (F : Alg G.odd H) : In G.odd H :=
  ∑ e ∈ S, ∑ f ∈ S, G.pair e f • G.localClass (euler G.odd e F * euler G.odd f F)

variable {S}

/-- A double sum over the values of two maps. -/
theorem sum_paired {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] (a : α → ι)
    (b : β → ι) (X : α → β → M) (h : ∀ i j, X i j ≠ 0 → a i ∈ S ∧ b j ∈ S) :
    (∑ e ∈ S, ∑ f ∈ S, ∑ i, ∑ j, if a i = e then (if b j = f then X i j else 0) else 0) =
      ∑ i, ∑ j, X i j := by
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : X i j = 0
  · simp [h0]
  · obtain ⟨h1, h2⟩ := h i j h0
    simp [h1, h2]

variable (hS : ∀ e f, G.pair e f ≠ 0 → e ∈ S ∧ f ∈ S)

include hS

/-- The bracket with one contraction of two words, as in `single_euler`. -/
theorem single_paired (hd : 0 < H + T) (a : Fin (m + 1) → ι) (p : Fin (m + 1) → Fin H → ℕ)
    (b : Fin (n + 1) → ι) (q : Fin (n + 1) → Fin H → ℕ)
    (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (H + T)) :
    G.single ![jetWord a p, jetWord b q] = (-1 : ℂ) ^ (H + T) • ∑ e ∈ S, ∑ f ∈ S,
      G.pair e f • G.localClass (euler G.odd e (product G.odd a p) *
        euler G.odd f (product G.odd b q)) := by
  rw [G.single_words hd]
  congr 1
  have h (e f : ι) : G.pair e f • G.localClass (euler G.odd e (product G.odd a p) *
      euler G.odd f (product G.odd b q)) = ∑ i, ∑ j, if a i = e then (if b j = f then
        (G.pair (a i) (b j) * ((-1 : ℂ) ^ ((G.odd (a i)).toNat * oddBefore (G.odd ∘ a) i +
          ∑ c, p i c) * (-1) ^ ((G.odd (b j)).toNat * oddBefore (G.odd ∘ b) j + ∑ c, q j c))) •
        G.localClass (iterD G.odd (p i) (product G.odd (a ∘ i.succAbove) (p ∘ i.succAbove)) *
          iterD G.odd (q j) (product G.odd (b ∘ j.succAbove) (q ∘ j.succAbove)))
        else 0) else 0 := by
    rw [euler_word, euler_word, Finset.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : a i = e
    · by_cases h2 : b j = f
      · subst h1 h2
        simp only [↓reduceIte]
        rw [smul_mul_smul_comm, map_smul, smul_smul]
      · simp only [h1, h2, ↓reduceIte, mul_zero, map_zero, smul_zero]
    · simp only [h1, ↓reduceIte, zero_mul, map_zero, smul_zero]
  simp only [h]
  rw [sum_paired a b _ fun i j h0 => hS _ _ fun h1 => h0 (by rw [h1, zero_mul, zero_smul])]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (p i), ← iterD_add, G.localClass_parts, smul_smul]
  by_cases h0 : G.pair (a i) (b j) = 0
  · simp only [h0, zero_mul, mul_zero, zero_smul]
  · congr 1
    rw [pairSign_even (G.odd ∘ b) i j hd ha (G.parity _ _ h0), pow_add, pow_add]
    simp only [Function.comp_apply]
    ring

variable {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} (w : Words G.odd H k C) (hd : 0 < H + T)
  (hk : (-1 : ℂ) ^ k = (-1) ^ (H + T))

include hd hk

theorem single_paired_input (i j : {i : w.index // 0 < w.len i}) :
    G.single ![w.input i, w.input j] = (-1 : ℂ) ^ (H + T) • ∑ e ∈ S, ∑ f ∈ S, G.pair e f •
      G.localClass (euler G.odd e (product G.odd (w.label i.val) (w.order i.val)) *
        euler G.odd f (product G.odd (w.label j.val) (w.order j.val))) := by
  have h {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : Fin m → ι) (p : Fin m → Fin H → ℕ)
      (b : Fin n → ι) (q : Fin n → Fin H → ℕ)
      (ha : (-1 : ℂ) ^ oddTotal (G.odd ∘ a) = (-1) ^ (H + T)) :
      G.single ![⟨m, hm, a, fun r => orders (p r)⟩, ⟨n, hn, b, fun r => orders (q r)⟩] =
        (-1 : ℂ) ^ (H + T) • ∑ e ∈ S, ∑ f ∈ S, G.pair e f •
          G.localClass (euler G.odd e (product G.odd a p) *
            euler G.odd f (product G.odd b q)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact G.single_paired hS hd a p b q ha
  exact h i.prop j.prop _ _ _ _ ((w.parity i.val).trans hk)

/-- The sum over the pairs of words of a density is its classical bracket with itself. -/
theorem single_paired_value :
    (∑ i : {i : w.index // 0 < w.len i}, ∑ j : {i : w.index // 0 < w.len i},
      (w.coeff i.val * w.coeff j.val) • G.single ![w.input i, w.input j]) =
        (-1 : ℂ) ^ (H + T) • G.pairedBracket S w.value := by
  simp only [G.single_paired_input hS w hd hk]
  have h (e f : ι) : G.pair e f • G.localClass (euler G.odd e w.value * euler G.odd f w.value) =
      ∑ i : {i : w.index // 0 < w.len i}, ∑ j : {i : w.index // 0 < w.len i},
        (w.coeff i.val * w.coeff j.val) • G.pair e f •
          G.localClass (euler G.odd e (product G.odd (w.label i.val) (w.order i.val)) *
            euler G.odd f (product G.odd (w.label j.val) (w.order j.val))) := by
    rw [G.euler_value, G.euler_value, Finset.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_comm]
  simp only [pairedBracket, h, smul_comm _ ((-1 : ℂ) ^ (H + T)), ← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]

omit hk

variable {R : Type} [Ring R] [Algebra ℂ R] (hG : G.fields.Compatible) (P : Parameters R)
  {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F) {r : R} (hr : r ∈ P.ideal)
  (he : P.parity r = r)

/-- **At tree level eta is the classical bracket**, as in `eta_classical`, for finitely many paired
fields and any number of other fields. -/
theorem eta_paired (hC : G.TreeKind C) (hw : F ∈ wordSpan G.odd C) :
    (G.eta hd hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.pairedBracket S F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd hw hF
  rw [G.eta_tree w.input hd hG P _ (fun _ => 0) (fun i => w.coeff i.val • r) (G.degree_input w)
    (fun i => (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (G.present_input w r)
    (hC _ _ fun i => w.good i.val), G.single_pairs, G.single_paired_value hS w hd rfl, mul_smul,
    smul_tmul', smul_tmul']

/-- **For the loop parameter zero eta is the classical bracket**, as in `eta_classical_limit`, for
finitely many paired fields and any number of other fields. -/
theorem eta_paired_limit (h0 : P.hbar = 0) :
    (G.eta hd hG P (G.coupling P hF hr he)).val =
      ((2 : ℂ)⁻¹ * (-1) ^ (H + T)) • G.pairedBracket S F ⊗ₜ[ℂ] (r * r) := by
  obtain ⟨w, rfl⟩ := exists_words G.odd (mem_wordSpan G.odd F) hF
  rw [G.eta_eq hd hG P _ w.input (fun _ => 0) (fun i => w.coeff i.val • r)
      (P.nil_of_le (le_max_left P.bound 3))
      (G.degree_input w) (fun i => (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hr)
      (fun i => by rw [map_smul, he, pow_zero, one_smul]) (G.present_input w r), h0,
    G.finiteEta_classical w.input hd _ _ _ (le_max_right P.bound 3), G.single_pairs,
    G.single_paired_value hS w hd rfl, mul_smul, smul_tmul', smul_tmul']

end Paired

/-- The class of an evolutionary vector field applied to a density, as in `localClass_vary`, for
characteristics which vanish outside a finite set of fields. -/
theorem localClass_vary_on {ι : Type} {H T k : ℕ} (G : PairingData ι H T) {Q : ι → Alg G.odd H}
    (hQ : ∀ i, Homogeneous G.odd ((G.odd i).toNat + k) (Q i)) (S : Finset ι)
    (hS : ∀ i, i ∉ S → Q i = 0) (F : Alg G.odd H) :
    G.localClass (G.evolution Q hQ F) = ∑ e ∈ S, G.localClass (Q e * euler G.odd e F) := by
  induction mem_wordSpan G.odd F using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, a, p, -, rfl⟩ := hx
    cases n with
    | zero =>
      have h1 : product G.odd a p = algebraMap ℂ (Alg G.odd H) 1 := (map_one _).symm
      simp only [h1, evolution_scalar, euler_scalar, mul_zero, map_zero, Finset.sum_const_zero]
    | succ n =>
      rw [evolution, derivation_front, map_sum]
      simp only [euler_word, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : a j ∈ S
      · rw [Finset.sum_eq_single (a j) (fun e _ he => by
          rw [ite_eq_right fun h => he h.symm, mul_zero, map_zero])
          (fun h => absurd hj h), ite_eq_left rfl, map_smul, G.localClass_parts,
          smul_smul, ← pow_add, mul_smul_comm, map_smul]
      · rw [hS _ hj, map_zero, zero_mul, smul_zero, map_zero, Finset.sum_eq_zero]
        intro e he
        rw [ite_eq_right fun h => hj (by rw [h]; exact he), mul_zero, map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp only [map_smul, mul_smul_comm, Finset.smul_sum, hx]

end PairingData

end HTProof.Pairing.Operator
end
