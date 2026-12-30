module

public import HTProof.Bulk.Heat
public import HTProof.Fields.IdealRules
public import HTProof.Uniform.Bracket
public import HTProof.Uniform.Faithful

/-!
# The vector field on the uniform couplings

Layer D, for statement M2 of `SPEC.md`, section 8. For uniform couplings `g` the vector field `eta` is the sum over
`n ≥ 2` of `1/n!` times the bracket of `n` copies of `g` (`eta_eq`). Any presentation of `g` as a sum of products of
words, and any bound on nilpotence, compute it.

* `eta_ev`: the value of `eta g` for a finite set of indices and an even loop parameter `ħ` is the vector field of
  the theory of the matrix entries at the value of `g`. By `eta_unique` it is the only map with this property.
* `solution_iff`: `eta g = 0` if and only if the values of `g` are theories for all finite sets of indices and all even
  `ħ`. It is enough to know this for complex `ħ ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι ν A I : Type} {q : Types ι A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R]

/-! ## Families of words -/

section Family

variable (G : PairingData ι H T) (ε : ℂ) (f : TraceFamily q H (Coeff A R))

/-- The sum over `2 ≤ n < N` of `1/n!` times the bracket of `n` copies of the sum of the family. The number `ε` is a
factor for every loop of the graphs. -/
def TraceFamily.eta (N : ℕ) : Classes G.odd H ⊗[ℂ] Coeff A R :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ •
    ∑ u : Fin (k + 2) → f.Index, bracket G ε (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u)

variable {G}

/-- The value is the vector field for the words in the entries of the matrices. -/
theorem TraceFamily.value_eta {τ : I → A} [Fintype I] {F : PairingData ν H T} (e : Names q τ G.odd F.odd)
    (he : e.Respects) (hq : Opposite q G) (P : Parameters R) (hd : 0 < H + T) (N : ℕ) :
    value F e P (f.eta G ε N) = F.finiteEta hd (ε • P.hbar) (f.expand e P).word (f.expand e P).parity
      (f.expand e P).coeff N := by
  rw [TraceFamily.eta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) ?_
  refine Eq.trans (Finset.sum_congr rfl fun u _ => value_bracket ε (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) e he hq P
    hd)
    (sum_tuples (S := fun i => Typed τ (q.src ∘ (f.word i).label)) fun u =>
      F.wordBracket hd ((f.expand e P).word ∘ u) ((f.expand e P).parity ∘ u) ((f.expand e P).coeff ∘ u)
        (ε • P.hbar)).symm

/-! ### Parities and coefficients -/

variable {P : Parameters R} {free : ι → Prop} {d : ℕ} {f}

theorem Coeff.mul_mem_ideal_right {x : Coeff A R} (hx : x ∈ Coeff.ideal A P) (y : Coeff A R) :
    x * y ∈ Coeff.ideal A P := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul g r =>
    induction y using TensorProduct.inductionOn with
    | tmul f s =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact Coeff.tmul_mem_ideal P _ (P.ideal.mul_mem_right s r.2)
    | add x x' hx hx' => rw [mul_add]; exact add_mem hx hx'
  | add y y' hy hy' => rw [map_add, add_mul]; exact add_mem hy hy'

/-- The product of coefficients is in the ideal if one of them is. -/
theorem Coeff.collect_mem_ideal {n : ℕ} (s t : Fin n → ℕ) (c : Fin n → Coeff A R) (h : ∃ v, c v ∈ Coeff.ideal A P) :
    collect s t c Finset.univ ∈ Coeff.ideal A P := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨l, l', hl⟩ := List.append_of_mem ((mem_indices Finset.univ v).mpr (Finset.mem_univ v))
  rw [collect, hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  exact Submodule.smul_mem _ _ (Coeff.mul_mem_ideal P _ (Coeff.mul_mem_ideal_right hv _))

/-- **The bracket is a uniform coupling** of the opposite parity, if the free letters are not paired. Its coefficients
are in the ideal of the parameters. -/
theorem bracket_mem (hd : 0 < H + T) (hq : Opposite q G) (hfree : ∀ i j, G.pair i j ≠ 0 → ¬free i) {n : ℕ}
    (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (h1 : ∀ v, (-1 : ℂ) ^ ((x v).degree G.odd + t v) = (-1 : ℂ) ^ (H + T))
    (h2 : ∀ v, Coeff.parity A P (c v) = (-1 : ℂ) ^ t v • c v)
    (h3 : ∀ v, c v ∈ Coeff.ideal A P ∨ ∀ s, free ((x v).label s)) :
    bracket G ε x t c ∈ couplings G.odd q H P (fun _ => False) (H + T + 1) := by
  refine Submodule.sum_mem _ fun p _ => ?_
  let a := labels (lists x)
  by_cases h0 : G.output a 1 p (tensorJets (jets (lists x))) = 0
  · rw [bracketTerm, G.output_scale, h0, smul_zero, map_zero, zero_tmul]
    exact zero_mem _
  obtain ⟨hL, -⟩ := G.output_support _ p _ h0
  have hz : ∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2) ≠ 0 := fun hz => h0 (by
    rw [output_shape]
    exact (congrArg (· • _) hz).trans (zero_smul ℂ _))
  have hz' := Finset.prod_ne_zero_iff.mp hz
  have hk : 0 < (unused p).card := by
    rw [PairingData.output] at h0
    split_ifs at h0 with h
    · exact Finset.card_pos.mpr h.2.2
    · exact absurd rfl h0
  have hp : p.val.Nonempty := Finset.card_pos.mp (Finset.card_pos.mpr (by
    rw [PairingData.output] at h0
    split_ifs at h0 with h
    · exact h.1
    · exact absurd rfl h0))
  obtain ⟨Q, hQ⟩ : ∃ Q, jetClass (unused p).card H Q = G.output a ε p (tensorJets (jets (lists x))) :=
    Submodule.mkQ_surjective _ _
  rw [bracketTerm, ← hQ]
  refine traces_mem (t := ∑ v, t v) hk (closed_newWords (closed_nextAll x) fun e he => hq _ _ (hz' e he)) Q ?_ ?_
    (.inl ?_)
  · refine G.output_parity a t hd p _ ?_ h0
    rw [JetWord.count_owner]
    exact h1
  · rw [map_mul, parity_surface, reflect_collect _ _ _ _ h2, mul_smul_comm]
  · refine Coeff.mul_mem_ideal P _ (Coeff.collect_mem_ideal _ _ _ ?_)
    obtain ⟨e, he⟩ := hp
    refine ⟨owner (lists x) (ofLex e).1, (h3 _).resolve_right fun h4 => hfree _ _ (hz' e he) ?_⟩
    exact h4 _

theorem TraceFamily.Good.eta_mem (hf : f.Good G.odd P free (H + T)) (hd : 0 < H + T) (hq : Opposite q G)
    (hfree : ∀ i j, G.pair i j ≠ 0 → ¬free i) (N : ℕ) :
    f.eta G ε N ∈ couplings G.odd q H P (fun _ => False) (H + T + 1) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ =>
    bracket_mem ε hd hq hfree _ _ _ (fun v => (hf (u v)).1) (fun v => (hf (u v)).2.1) fun v => (hf (u v)).2.2)

end Family

/-! ## Uniform couplings -/

variable {G : PairingData ι H T} {P : Parameters R}

variable (q G P) in
/-- **The uniform couplings** of the parity `d` over the parameters `P`, with coefficients in the polynomials in `ħ²`
and the `ν_a` over the ideal. For `d = H + T` this is the space `𝔤_∞(R)` of `SPEC.md`, for `d = H + T + 1` it is
`𝔤'_∞(R)`. It does not depend on the loop parameter of `P`. -/
abbrev Space (d : ℕ) := ↥(couplings G.odd q H P (fun _ => False) d)

namespace Space

variable {d : ℕ} (g : Space q G P d)

/-- **The value** `ev_{I,ħ}(g)` for the finite set `I` of indices with the types `τ` and for an even `ħ`. It is a
coupling of the theory of the matrix entries. -/
def ev (τ : I → A) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) : (G.matrices q τ).SpaceAt (P.atLoop ħ he) d :=
  ⟨value (G.matrices q τ) (Names.self G) (P.atLoop ħ he) g.val,
    value_mem (P := P.atLoop ħ he) (G.matrices q τ) (Names.self G) g.2⟩

/-- The value for a complex loop parameter. -/
abbrev evNumber (τ : I → A) [Fintype I] (ħ : ℂ) : (G.matrices q τ).SpaceAt (P.atNumber ħ) d :=
  g.ev τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)

variable {g}

/-- **M5: the values determine a uniform coupling.** It is enough to know them for complex `ħ ≠ 0`. -/
theorem ext_ev {g' : Space q G P d}
    (h : ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), ħ ≠ 0 → g.evNumber τ ħ = g'.evNumber τ ħ) : g = g' := by
  refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_values (sub_mem g.2 g'.2) fun I _ τ =>
    ⟨_, T, G.matrices q τ, Names.self G, fun ħ h0 => ?_⟩))
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (h I τ ħ h0)

/-- A uniform coupling is the sum of a family of products of closed words. -/
theorem exists_family (g : Space q G P d) :
    ∃ f : TraceFamily q H (Coeff A R), f.Good G.odd P (fun _ => False) d ∧ f.sum G.odd = g.val :=
  mem_couplings_iff.mp g.2

end Space

/-! ## The vector field -/

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

include hq in
/-- The values of the sum over the graphs for a family. -/
theorem TraceFamily.Good.eta_value {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T))
    {τ : I → A} [Fintype I] {F : PairingData ν H T} (hF : F.fields.Compatible) (e : Names q τ G.odd F.odd)
    (he : e.Respects) (ε : ℂ) {N : ℕ} (hN : P.ideal ^ N = ⊥) (g : F.SpaceAt P (H + T))
    (hg : g.val = value F e P (f.sum G.odd)) :
    value F e P (f.eta G ε N) = (F.eta hd hF (P.withLoop ε) g).val := by
  obtain ⟨h1, h2⟩ := hf.expand F e
  rw [f.value_eta ε e he hq P hd]
  refine (F.eta_eq hd hF (P.withLoop ε) g (f.expand e P).word (f.expand e P).parity (f.expand e P).coeff hN
    (fun i => (h1 i).1) (fun i => (h2 i).resolve_right fun h => ?_) (fun i => (h1 i).2) ?_).symm
  · obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand e P).word i).pos⟩
    exact hx
  · rw [hg, f.value_sum]
    rfl

include hd hG hq in
theorem eta_exists (g : Space q G P (H + T)) : ∃ z : Space q G P (H + T + 1), ∀ f : TraceFamily q H (Coeff A R),
    f.Good G.odd P (fun _ => False) (H + T) → f.sum G.odd = g.val → ∀ N, P.ideal ^ N = ⊥ →
      z.val = f.eta G (loopSign (H + T)) N := by
  obtain ⟨f₀, h₀, hg₀⟩ := g.exists_family
  let m (f : TraceFamily q H (Coeff A R)) (hf : f.Good G.odd P (fun _ => False) (H + T)) (N : ℕ) :
      Space q G P (H + T + 1) := ⟨_, hf.eta_mem (loopSign (H + T)) hd hq (fun _ _ _ => id) N⟩
  refine ⟨m f₀ h₀ P.bound, fun f hf hg N hN => congrArg Subtype.val (Space.ext_ev (g' := m f hf N) fun I _ τ ħ _ => ?_)⟩
  -- both sides have the values of the vector field of the theory of the matrix entries
  have h (f : TraceFamily q H (Coeff A R)) (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
      (N : ℕ) (hN : P.ideal ^ N = ⊥) : ((m f hf N).evNumber τ ħ).val =
        ((G.matrices q τ).eta hd (matrices_compatible q τ hG) ((P.atNumber ħ).withLoop (loopSign (H + T)))
          (g.evNumber τ ħ)).val :=
    TraceFamily.Good.eta_value (P := P.atNumber ħ) hd hq hf (matrices_compatible q τ hG) (Names.self G)
      (Names.self_respects G τ) _ hN (g.evNumber τ ħ) (congrArg _ hg.symm)
  exact Subtype.ext ((h f₀ h₀ hg₀ _ P.nil).trans (h f hf hg N hN).symm)

/-- **The vector field `η_∞`** on the uniform couplings. -/
def eta (g : Space q G P (H + T)) : Space q G P (H + T + 1) := (eta_exists hd hG hq g).choose

/-- **M2: the sum over the graphs.** For every presentation of `g` as a sum of products of closed words with
coefficients, `η_∞(g)` is the sum over `n ≥ 2` of `1/n!` times the brackets of `n` of these terms. A bracket is a sum
over the matchings with Laman graphs, see `bracketTerm`. Every loop has the factor `loopSign (H + T)`, the sign `χ` of
`SPEC.md`. -/
theorem eta_eq (g : Space q G P (H + T)) {f : TraceFamily q H (Coeff A R)}
    (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) :
    (eta hd hG hq g).val = f.eta G (loopSign (H + T)) N := (eta_exists hd hG hq g).choose_spec f hf hg N hN

/-- **M2: the values.** For every finite set `I` of indices and every even `ħ` the value of `η_∞(g)` is the vector
field of the theory of the matrix entries at the value of `g`. -/
theorem eta_ev (g : Space q G P (H + T)) (τ : I → A) [Fintype I] (ħ : R) (he : P.parity ħ = ħ) :
    (eta hd hG hq g).ev τ ħ he = (G.matrices q τ).eta hd (matrices_compatible q τ hG)
      (Bulk.signed H T (P.atLoop ħ he)) (g.ev τ ħ he) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  refine Subtype.ext ?_
  change value _ _ _ (eta hd hG hq g).val = _
  rw [eta_eq hd hG hq g hf hg P.nil]
  exact TraceFamily.Good.eta_value (P := P.atLoop ħ he) hd hq hf (matrices_compatible q τ hG) (Names.self G)
    (Names.self_respects G τ) _ P.nil (g.ev τ ħ he) (congrArg _ hg.symm)

/-- **M2: uniqueness.** There is only one map with these values. It is enough to know them for complex `ħ ≠ 0`. -/
theorem eta_unique (η : Space q G P (H + T) → Space q G P (H + T + 1))
    (h : ∀ g (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), ħ ≠ 0 → (η g).evNumber τ ħ =
      (G.matrices q τ).eta hd (matrices_compatible q τ hG) (Bulk.signed H T (P.atNumber ħ)) (g.evNumber τ ħ)) :
    η = eta hd hG hq :=
  funext fun g => Space.ext_ev fun I _ τ ħ h0 =>
    (h g I τ ħ h0).trans (eta_ev hd hG hq g τ (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm

/-- **M2: theories for all sizes.** `η_∞(g) = 0` if and only if the value of `g` is a solution, that is, defines a
theory, for all finite sets of indices and all even `ħ`. -/
theorem solution_iff (g : Space q G P (H + T)) : eta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : R) (he : P.parity ħ = ħ),
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atLoop ħ he) (g.ev τ ħ he) := by
  constructor
  · intro h I _ τ ħ he
    refine Bulk.solve _ hd _ _ _ (Eq.trans (eta_ev hd hG hq g τ ħ he).symm ?_)
    rw [h]
    exact Subtype.ext (map_zero _)
  · intro h
    refine Space.ext_ev fun I _ τ ħ _ => ?_
    refine (eta_ev hd hG hq g τ _ (P.parity.commutes ħ)).trans ((h I τ _ (P.parity.commutes ħ)).zero.trans ?_)
    exact (Subtype.ext (map_zero _)).symm

/-- It is enough that the values are theories for complex `ħ ≠ 0`. -/
theorem solution_iff_complex (g : Space q G P (H + T)) : eta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) (ħ : ℂ), ħ ≠ 0 →
      Bulk.Solution (G.matrices q τ) hd (matrices_compatible q τ hG) (P.atNumber ħ) (g.evNumber τ ħ) := by
  refine ⟨fun h I _ τ ħ _ => (solution_iff hd hG hq g).mp h I τ _ (P.parity.commutes ħ), fun h => ?_⟩
  refine Space.ext_ev fun I _ τ ħ h0 => ?_
  refine (eta_ev hd hG hq g τ _ (P.parity.commutes ħ)).trans ((h I τ ħ h0).zero.trans ?_)
  exact (Subtype.ext (map_zero _)).symm

end HTProof.Uniform
end
