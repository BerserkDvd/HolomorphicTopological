module

public import HTProof.Fields.EtaMarked
public import HTProof.Uniform.EtaSquare
public import HTProof.Uniform.LocalOperators

/-!
# The linear part of the vector field in words

Layers F and D, for statement M4 (c) of `SPEC.md`, section 8. Let `θ` be a new odd parameter with `θ² = 0`. The
coefficient of `θ` in the sum over the graphs for the coupling `g + θ z` is computed. Only the graphs with exactly one
vertex with a term of `z` contribute. The bracket is symmetric (`bracket_perm`), so this vertex can be moved to the last
place. This cancels one factor of the factorial. By `TraceFamily.Good.coeff_eta_shift` the coefficient of `θ` is
`(-1)^(H+T+1)` times the sum over `n ≥ 1` of `1/n!` times the brackets of `n` copies of `g` and of `z`. Here `θ` is
written to the right of all other factors.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Pairing.Operator.PairingData (loopSign)
open Pairing.OddExtension (Ext base body coeff gen marks tagged markAt)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-! ## An odd parameter in the coefficients -/

namespace Coeff

variable (P : Parameters R)

variable (A) in
/-- The polynomials with coefficients in `R` as polynomials with coefficients in `R[θ]`. -/
def base : Coeff A R →ₐ[ℂ] Coeff A (Ext P.parity) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) (OddExtension.base P.parity)

variable (A) in
/-- The odd parameter `θ`. -/
def theta : Coeff A (Ext P.parity) := 1 ⊗ₜ[ℂ] gen P.parity

/-- The inclusion as a map of the coefficients. -/
theorem mapBy_base (c : Coeff A R) : mapBy (OddExtension.base P.parity).toLinearMap c = base A P c := rfl

/-- The map `r ↦ r θ` of the parameters is the multiplication with `θ`. -/
theorem mapBy_timesTheta (c : Coeff A R) : mapBy (timesTheta P) c = base A P c * theta A P := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]
  | tmul f r =>
    rw [mapBy_tmul, base, Algebra.TensorProduct.map_tmul, theta, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rfl

/-- The parameter `θ` passes a coefficient with the sign of its parity. -/
theorem theta_mul (c : Coeff A R) : theta A P * base A P c = base A P (parity A P c) * theta A P := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul f r =>
    rw [parity_tmul, base, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, theta,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact congrArg (f ⊗ₜ[ℂ] ·) (Subtype.ext (OddExtension.theta_mul P.parity r))

theorem theta_sq : theta A P ^ 2 = 0 := by
  rw [theta, Algebra.TensorProduct.tmul_pow,
    show gen P.parity ^ 2 = 0 from Subtype.ext (OddExtension.theta_sq (R := R)), tmul_zero]

/-- The coefficient of `θ` in a multiple of `θ`. -/
theorem coeff_theta (c : Coeff A R) : mapBy (coeff P.parity) (base A P c * theta A P) = c := by
  rw [← mapBy_timesTheta]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul f r =>
    rw [mapBy_tmul, mapBy_tmul]
    refine congrArg (f ⊗ₜ[ℂ] ·) ?_
    change coeff P.parity (OddExtension.base P.parity r * gen P.parity) = r
    rw [OddExtension.coeff_mul, OddExtension.coeff_base, zero_mul, add_zero, OddExtension.body_base,
      ← OddExtension.pair_gen, OddExtension.coeff_pair, mul_one]

theorem coeff_base (c : Coeff A R) : mapBy (coeff P.parity) (base A P c) = 0 := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul f r =>
    change f ⊗ₜ[ℂ] coeff P.parity (OddExtension.base P.parity r) = 0
    rw [OddExtension.coeff_base, tmul_zero]

theorem coeff_power (c : Coeff A R) {k : ℕ} (hk : k ≠ 1) :
    mapBy (coeff P.parity) (base A P c * theta A P ^ k) = 0 := by
  match k with
  | 0 => rw [pow_zero, mul_one, coeff_base]
  | 1 => exact absurd rfl hk
  | k + 2 => rw [pow_add, theta_sq, mul_zero, mul_zero, map_zero]

theorem parity_base (c : Coeff A R) : parity A P.extend (base A P c) = base A P (parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => exact congrArg (f ⊗ₜ[ℂ] ·) (OddExtension.parity_base P.parity r)

theorem parity_theta : parity A P.extend (theta A P) = (-1 : ℂ) • theta A P := by
  rw [theta, parity_tmul, ← tmul_smul, neg_one_smul]
  exact congrArg (1 ⊗ₜ[ℂ] ·) (OddExtension.parity_gen P.parity)

variable {P}

theorem base_mem {c : Coeff A R} (hc : c ∈ ideal A P) : base A P c ∈ ideal A P.extend := by
  obtain ⟨c, rfl⟩ := hc
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r =>
    refine tmul_mem_ideal P.extend f ?_
    change body P.parity (OddExtension.base P.parity r) ∈ P.ideal
    rw [OddExtension.body_base]
    exact r.2

theorem theta_mem (c : Coeff A (Ext P.parity)) : c * theta A P ∈ ideal A P.extend := by
  refine mul_mem_ideal P.extend c (tmul_mem_ideal P.extend 1 ?_)
  change body P.parity (gen P.parity) ∈ P.ideal
  rw [← OddExtension.pair_gen, OddExtension.body_pair]
  exact zero_mem _

variable {n : ℕ}

/-- **The product of coefficients**, some of which are multiples of `θ`, is `y θ^m`, where `m` is the number of
these. -/
theorem collect_theta (s t : Fin n → ℕ) {c : Fin n → Coeff A (Ext P.parity)} {b : Fin n → Bool}
    (h : ∀ i, ∃ a, c i = base A P a * theta A P ^ (b i).toNat) :
    ∃ a, collect s t c Finset.univ = base A P a * theta A P ^ marks b := by
  have h1 (l : List (Fin n)) : ∃ a, (l.map c).prod =
      base A P a * theta A P ^ (l.map fun i => (b i).toNat).sum := by
    induction l with
    | nil => exact ⟨1, by simp⟩
    | cons i l ih =>
      obtain ⟨a, ha⟩ := h i
      obtain ⟨a', ha'⟩ := ih
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ha, ha']
      cases b i with
      | false => exact ⟨a * a', by simp [mul_assoc]⟩
      | true =>
        refine ⟨a * parity A P a', ?_⟩
        rw [Bool.toNat_true, pow_one, pow_add, pow_one, mul_assoc, ← mul_assoc (theta A P), theta_mul, map_mul]
        simp only [mul_assoc]
  obtain ⟨a, ha⟩ := h1 (indices Finset.univ)
  have h2 : ((indices Finset.univ).map fun i => (b i).toNat).sum = marks b := by
    rw [indices_univ, List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨koszulPairs (fun i j => interchange (t i) (s j)) (indices Finset.univ) • a, ?_⟩
  rw [collect, ha, h2, map_smul, smul_mul_assoc]

end Coeff

/-! ## The symmetry of the bracket -/

section Bracket

variable {G : PairingData ι H T} {P : Parameters R} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (hq : Opposite q G)

include hd hG hq in
/-- **The bracket does not depend on the order of the products of words**, if each of them has the parity `H + T`
together with its coefficient. By M5 it is enough to prove this for the values. -/
theorem bracket_perm {n : ℕ} {x : Fin (n + 1) → TraceWord q H} {t : Fin (n + 1) → ℕ} {c : Fin (n + 1) → Coeff A R}
    (h1 : ∀ v, (-1 : ℂ) ^ ((x v).degree G.odd + t v) = (-1) ^ (H + T))
    (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v) (h3 : ∀ v, c v ∈ Coeff.ideal A P)
    (π : Perm (Fin (n + 1))) : bracket G ε (x ∘ π) (t ∘ π) (c ∘ π) = bracket G ε x t c := by
  have hm {x : Fin (n + 1) → TraceWord q H} {t : Fin (n + 1) → ℕ} {c : Fin (n + 1) → Coeff A R}
      (h1 : ∀ v, (-1 : ℂ) ^ ((x v).degree G.odd + t v) = (-1) ^ (H + T))
      (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v) (h3 : ∀ v, c v ∈ Coeff.ideal A P) :
      bracket G ε x t c ∈ couplings G.odd q H P (fun _ => False) (H + T + 1) :=
    bracket_mem ε hd hq (fun _ _ _ => id) x t c h1 h2 fun v => .inl (h3 v)
  refine sub_eq_zero.mp (eq_zero_of_values (sub_mem (hm (fun v => h1 (π v)) (fun v => h2 (π v)) fun v => h3 (π v))
    (hm h1 h2 h3)) fun I _ τ => ⟨_, T, G.matrices q τ, Names.self G, fun ħ _ => ?_⟩)
  let Q := P.atNumber ħ
  let F := G.matrices q τ
  let e := Names.self (q := q) (τ := τ) G
  rw [map_sub, sub_eq_zero, value_bracket ε _ _ _ e (Names.self_respects G τ) hq Q hd,
    value_bracket ε _ _ _ e (Names.self_respects G τ) hq Q hd]
  let S (v : Fin (n + 1)) := Typed τ (q.src ∘ (x v).label)
  let C (v : Fin (n + 1)) : R := Q.hbar ^ ((x v).words - 1) * Coeff.value Q (sizes τ) (c v)
  have hC (v) : Q.parity (C v) = (-1 : ℂ) ^ t v • C v := by
    refine hbar_power Q _ _ _ ?_
    rw [Coeff.value_parity, show Coeff.parity A Q = Coeff.parity A P from rfl, h2, map_smul]
  refine Fintype.sum_equiv (Equiv.piCongrLeft S π) _ _ fun r => ?_
  have h4 := F.wordBracket_permute hd (ε • Q.hbar) (fun v => (x v).entry e (Equiv.piCongrLeft S π r v)) t C π.symm
    (matrices_compatible q τ hG)
    (fun v => (congrArg (fun k => (-1 : ℂ) ^ (k + t v)) ((x v).degree_entry e _)).trans (h1 v))
    (fun v w => Q.graded (hC v) (hC w))
  rw [Equiv.symm_symm] at h4
  refine Eq.trans (congrArg (fun y => F.wordBracket hd y (t ∘ π) (C ∘ π) (ε • Q.hbar)) (funext fun v => ?_)) h4
  exact congrArg (fun z : S (π v) => (x (π v)).entry e z) (Equiv.piCongrLeft_apply_apply S π r v).symm

/-! ### The coefficient of `θ` in a bracket -/

variable (G) in
/-- The coefficient of `θ` in a bracket whose coefficients have the product `a θ^k`. -/
theorem coeff_bracket_term {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A (Ext P.parity)) {a : Coeff A R} {k : ℕ}
    (h : collect (degree G.odd ∘ lists x) t c Finset.univ = Coeff.base A P a * Coeff.theta A P ^ k) :
    (Coeff.mapBy (coeff P.parity)).lTensor _ (bracket G ε x t c) = ∑ p, if k = 1 then
      traceClass G.odd H (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x))
        (G.output (labels (lists x)) ε p (tensorJets (jets (lists x)))) ⊗ₜ[ℂ] (tupleSurface x p R * a) else 0 := by
  rw [bracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : tupleSurface x p (Ext P.parity) = Coeff.base A P (tupleSurface x p R) :=
    congrArg (_ ⊗ₜ[ℂ] ·) (map_one (OddExtension.base P.parity)).symm
  rw [bracketTerm, LinearMap.lTensor_tmul, h, h1, ← mul_assoc, ← map_mul]
  split_ifs with hk
  · rw [hk, pow_one, Coeff.coeff_theta]
  · rw [Coeff.coeff_power _ _ hk, tmul_zero]

end Bracket

/-! ## The coefficient of `θ` in the vector field at `g + θ z` -/

section Shift

variable (P : Parameters R) (d : ℕ) (f f' : TraceFamily q H (Coeff A R))

/-- **The words of `g + θ z`**: those of `g`, and those of `z`, where `θ` is written to the right of the coefficients.
For `z` of the parity `d` this gives the sign `(-1)^d`. -/
def TraceFamily.shift : TraceFamily q H (Coeff A (Ext P.parity)) where
  Index := f.Index ⊕ f'.Index
  finite := inferInstance
  word := Sum.elim f.word f'.word
  parity := Sum.elim f.parity fun j => f'.parity j + 1
  coeff := Sum.elim (fun i => Coeff.base A P (f.coeff i)) fun j =>
    (-1 : ℂ) ^ d • (Coeff.base A P (f'.coeff j) * Coeff.theta A P)

/-- These words present `g + θ z`. -/
theorem TraceFamily.sum_shift (odd : ι → Bool) : (f.shift P d f').sum odd =
    (Coeff.mapBy (OddExtension.base P.parity).toLinearMap).lTensor _ (f.sum odd) +
      (-1 : ℂ) ^ d • (Coeff.mapBy (timesTheta P)).lTensor _ (f'.sum odd) := by
  refine (Fintype.sum_sum_type _).trans ?_
  rw [TraceFamily.sum, TraceFamily.sum, map_sum, map_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => rfl) (Finset.sum_congr rfl fun j _ => ?_)
  rw [LinearMap.lTensor_tmul, Coeff.mapBy_timesTheta, ← tmul_smul]
  rfl

variable {G : PairingData ι H T} {P f f'} (ε : ℂ) (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)
  (hf : f.Good G.odd P (fun _ => False) (H + T))
  (h1 : ∀ j, (-1 : ℂ) ^ ((f'.word j).degree G.odd + f'.parity j) = (-1) ^ (H + T + 1))
  (h2 : ∀ j, Coeff.parity A P (f'.coeff j) = (-1 : ℂ) ^ f'.parity j • f'.coeff j)

include hf h1 h2 in
/-- The parities and the coefficients of `g + θ z`. The coefficients of `z` need not be in the ideal of the
parameters. -/
theorem TraceFamily.Good.shift : (f.shift P (H + T + 1) f').Good G.odd P.extend (fun _ => False) (H + T) := by
  rintro (i | j)
  · refine ⟨(hf i).1, ?_, .inl (Coeff.base_mem (hf.coeff_mem i))⟩
    change Coeff.parity A P.extend (Coeff.base A P (f.coeff i)) = (-1 : ℂ) ^ f.parity i • Coeff.base A P (f.coeff i)
    rw [Coeff.parity_base, (hf i).2.1, map_smul]
  · refine ⟨?_, ?_, .inl (Submodule.smul_mem _ _ (Coeff.theta_mem _))⟩
    · change (-1 : ℂ) ^ ((f'.word j).degree G.odd + (f'.parity j + 1)) = _
      rw [← add_assoc, pow_succ, h1, ← pow_succ, add_assoc, pow_add, one_add_one_eq_two, neg_one_sq, mul_one]
    · change Coeff.parity A P.extend ((-1 : ℂ) ^ (H + T + 1) • (Coeff.base A P (f'.coeff j) * Coeff.theta A P)) =
        (-1 : ℂ) ^ (f'.parity j + 1) • (-1 : ℂ) ^ (H + T + 1) • (Coeff.base A P (f'.coeff j) * Coeff.theta A P)
      rw [map_smul, map_mul, Coeff.parity_base, Coeff.parity_theta, h2, map_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul ((-1 : ℂ) ^ _) (-1 : ℂ), ← pow_succ, smul_comm]

include hd hG hq hf h1 h2 in
/-- **The coefficient of `θ` in the sum over the graphs for `g + θ z`.** Exactly one vertex has a term of `z`. It is
moved to the last place, which cancels one factor of the factorial. -/
theorem TraceFamily.Good.coeff_eta_shift (N : ℕ) :
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _ ((f.shift P (H + T + 1) f').eta G ε (N + 2)) =
      (-1 : ℂ) ^ (H + T + 1) • ∑ n ∈ Finset.range N, (Nat.factorial (n + 1) : ℂ)⁻¹ •
        ∑ e : Fin (n + 1) → f.Index, ∑ j, bracket G ε (finalWord (f.word ∘ e) (f'.word j))
          (finalWord (f.parity ∘ e) (f'.parity j)) (finalWord (f.coeff ∘ e) (f'.coeff j)) := by
  let g := f.shift P (H + T + 1) f'
  have hg : g.Good G.odd P.extend (fun _ => False) (H + T) := hf.shift h1 h2
  let κ : Classes G.odd H ⊗[ℂ] Coeff A (Ext P.parity) →ₗ[ℂ] Classes G.odd H ⊗[ℂ] Coeff A R :=
    (Coeff.mapBy (OddExtension.coeff P.parity)).lTensor _
  let B {n : ℕ} (z : Fin (n + 1) → f.Index ⊕ f'.Index) := κ (bracket G ε (g.word ∘ z) (g.parity ∘ z) (g.coeff ∘ z))
  -- the coefficients of a tuple with their powers of `θ`
  have h3 {n : ℕ} (z : Fin (n + 1) → f.Index ⊕ f'.Index) (v : Fin (n + 1)) : ∃ a, (g.coeff ∘ z) v =
      Coeff.base A P a * Coeff.theta A P ^ (((Sum.isRight ∘ z) v).toNat) := by
    change ∃ a, g.coeff (z v) = _ * _ ^ ((z v).isRight).toNat
    rcases z v with i | j
    · exact ⟨f.coeff i, (mul_one _).symm⟩
    · refine ⟨(-1 : ℂ) ^ (H + T + 1) • f'.coeff j, ?_⟩
      change _ = _ * Coeff.theta A P ^ 1
      rw [pow_one, map_smul, smul_mul_assoc]
      rfl
  -- only the tuples with exactly one term of `z` contribute
  have h4 {n : ℕ} (z : Fin (n + 1) → f.Index ⊕ f'.Index) (hz : marks (Sum.isRight ∘ z) ≠ 1) : B z = 0 := by
    obtain ⟨a, ha⟩ := Coeff.collect_theta (degree G.odd ∘ lists (g.word ∘ z)) (g.parity ∘ z) (h3 z)
    refine (coeff_bracket_term G ε _ _ _ ha).trans (Finset.sum_eq_zero fun p _ => ite_eq_right hz)
  -- this term is moved to the last place
  have h5 {n : ℕ} (i : Fin (n + 1)) (e : Fin n → f.Index) (j : f'.Index) : B (markAt i e j) = B (tagged e j) :=
    congrArg κ (bracket_perm ε hd hG hq (x := g.word ∘ tagged e j) (t := g.parity ∘ tagged e j)
      (c := g.coeff ∘ tagged e j) (fun v => (hg _).1) (fun v => (hg _).2.1) (fun v => hg.coeff_mem _) _)
  have h6 {n : ℕ} (e : Fin n → f.Index) (j : f'.Index) : B (tagged e j) = (-1 : ℂ) ^ (H + T + 1) •
      bracket G ε (finalWord (f.word ∘ e) (f'.word j)) (finalWord (f.parity ∘ e) (f'.parity j))
        (finalWord (f.coeff ∘ e) (f'.coeff j)) := by
    have h7 : g.word ∘ tagged e j = finalWord (f.word ∘ e) (f'.word j) := final_comp _ _ _
    have h8 : g.parity ∘ tagged e j = finalWord (f.parity ∘ e) (f'.parity j + 1) := final_comp _ _ _
    have h9 : g.coeff ∘ tagged e j = finalWord (Coeff.base A P ∘ f.coeff ∘ e)
      ((-1 : ℂ) ^ (H + T + 1) • (Coeff.base A P (f'.coeff j) * Coeff.theta A P)) := final_comp _ _ _
    let x := finalWord (f.word ∘ e) (f'.word j)
    let a := collect (degree G.odd ∘ lists x) (finalWord (f.parity ∘ e) (f'.parity j))
      (finalWord (f.coeff ∘ e) (f'.coeff j)) Finset.univ
    have h10 : collect (degree G.odd ∘ lists x) (finalWord (f.parity ∘ e) (f'.parity j + 1))
        (finalWord (Coeff.base A P ∘ f.coeff ∘ e)
          ((-1 : ℂ) ^ (H + T + 1) • (Coeff.base A P (f'.coeff j) * Coeff.theta A P))) Finset.univ =
        Coeff.base A P ((-1 : ℂ) ^ (H + T + 1) • a) * Coeff.theta A P ^ 1 := by
      dsimp only [a, x]
      rw [degree_finalWord, collect_final_any, collect_final_any, pow_one, map_smul, map_smul, map_mul, collect_map,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc, smul_comm]
    dsimp only [B]
    rw [h7, h8, h9]
    refine (coeff_bracket_term G ε _ _ _ h10).trans ?_
    rw [bracket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_left rfl, mul_smul_comm, tmul_smul]
    rfl
  rw [TraceFamily.eta, map_sum, Nat.add_sub_cancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h7 : ∑ z : Fin (n + 2) → f.Index ⊕ f'.Index, B z = ∑ _i : Fin (n + 2), (-1 : ℂ) ^ (H + T + 1) •
      ∑ e : Fin (n + 1) → f.Index, ∑ j, bracket G ε (finalWord (f.word ∘ e) (f'.word j))
        (finalWord (f.parity ∘ e) (f'.parity j)) (finalWord (f.coeff ∘ e) (f'.coeff j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun z : Fin (n + 2) → f.Index ⊕ f'.Index =>
      marks (Sum.isRight ∘ z) = 1, Finset.sum_eq_zero (s := Finset.univ.filter fun z : Fin (n + 2) → f.Index ⊕ f'.Index
        => ¬marks (Sum.isRight ∘ z) = 1) (fun z hz => h4 z (Finset.mem_filter.mp hz).2), add_zero,
      OddExtension.sum_single_mark]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h5, h6, Finset.smul_sum]
  have h8 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [map_smul, map_sum]
  refine (congrArg (_ • ·) h7).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.factorial_succ (n + 1),
    Nat.cast_mul, mul_inv_rev, ← smul_smul, inv_smul_smul₀ h8, smul_comm]

end Shift

end HTProof.Uniform
end
