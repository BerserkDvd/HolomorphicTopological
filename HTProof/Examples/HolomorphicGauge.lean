module

public import HTProof.Examples.BetaGamma
public import HTProof.Examples.GaugeTheory
public import HTProof.Universal.GraphClosedLoop
public import Mathlib.LinearAlgebra.Trace

/-!
# Gauge theories without topological directions

Layer D, statement D6 of `SPEC.md`. Let `T = 0` and `H ≥ 1`. As in `GaugeTheory.lean` let `L` be a
finite-dimensional complex Lie algebra with basis `b_a`, `V` a finite-dimensional representation,
and

  `F = ½ ∑ f^a_{pq} b_a c^p c^q + ∑ ρ_a^i_j b_i c^a X^j + W`   (`GaugeTheory.density`)

with odd ghosts `c`, even matter fields `X`, their momenta, and a density `W` in the jets of `c`
and `X`. Let `𝒬` be the BRST charge on `c` and `X`. Over every parameter algebra

  `η(F ⊗ r) = (-1)^H [𝒬 W] ⊗ r² + Z ⊗ ħ r^(H+1) / (H+1)!`   (`holomorphicGauge_eta`),

where the class `Z` is defined with the bases of `L` and `V` and does not depend on `W`
(`HolomorphicGauge.loopClass`). This is the eta function of Lean, without the sign `χ` of `SPEC.md`,
which only changes the sign of `Z` for `H ≡ 2` mod 4. So `F` defines a theory if and only if `𝒬 W`
is a total derivative, up to a constant, and the anomaly `Z` at one loop vanishes
(`holomorphicGauge_iff`). In `HolomorphicGaugeExact.lean` it is proved that `Z = 0` if and only if

  `Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all `x ∈ L`

(`HolomorphicGauge.loopClass_eq_zero_iff`, and `holomorphicGauge_exact` for the density `F`).

The densities are the interactions of the following theories. The twists are not formalized.

* `H = 2`: the holomorphic twist of four-dimensional `N=1` gauge theory with chiral multiplets in
  `V` and superpotential `W = w(X)`. Up to the signs of `b` and `c` the action is that of
  Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, sections "Twisted Gauge Theory as a
  Holomorphic BF Theory" and "Twisted SQCD". The condition is the cancellation of the cubic gauge
  anomaly.
* `H = 1`: the `βγ` system of `V` gauged by `L`. The density `½ b[c, c] + b[c, X]` is the BRST
  current. The condition is that the trace form of `V` is the Killing form of `L`. It says that the
  ghosts cancel the level of the `βγ` system. This reading is not formalized.

These anomalies are known. That only loops with `H+1` vertices contribute at one loop is in
Costello–Li (arXiv:1505.06703, section 7.2) for holomorphic Chern–Simons theory and in Williams
(arXiv:1809.02661v2, Proposition 4.4) in general. For matter in a background gauge field the
anomaly, with its coefficient, is Proposition 3.9 of Gwilliam–Williams (arXiv:1810.06534), for every
`H`. Bomans–Wu (arXiv:2311.04304, equation (1.15)) compute the bracket of three currents for
`H = 2`. That the bracket with `H+1` inputs gives the anomaly for every `H` was expected by
Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Point-Splitting Example"). The condition above is known
for `H = 1`, where it says that the BRST operator of the gauged `βγ` system is nilpotent
(Beem–Lemos–Liendo–Peelaers–Rastelli–van Rees, arXiv:1312.5344, section 3.4.1), and for `H = 3`
(Costello, arXiv:2302.00770, section 1.2). For `H = 2` the twist is identified with holomorphic BF
theory in Costello, arXiv:1303.2632, section 4, and Elliott–Safronov–Williams, arXiv:2002.10517,
Theorem 10.1. Existence for `H = 2` is proved by Costello (section 16) for `V = 0` and
(arXiv:1111.4234, Corollary 16.6.3) for the pure `N=1`, `N=2` and `N=4` theories of a simple group,
by Saberi–Williams (arXiv:1910.04120, Proposition 7.1) for `N=2` with matter, and by
Elliott–Gwilliam–Williams (arXiv:2108.13392, Theorem 3.7) for `N=4`.

In the proof eta is a sum over the matchings of the letters of some words of `F`. Each word has at
most one momentum, and each pair contains exactly one. So if a matching has a loop, every word has a
momentum and all momenta are paired. By the Laman condition the pairs form one closed loop through
`H+1` words: the momentum of the word `v` is paired with a letter of the word `σ v`, where `σ` is a
cyclic permutation (`HolomorphicGauge.exists_cycle`). Either all words of the loop are `b_i c^a X^j`
or all are `b_a c^p c^q` (`HolomorphicGauge.same_type`). In the second case one of the two ghosts of
each word is paired, and this choice cancels the factors `½` (`HolomorphicGauge.sum_ghosts`). In
both cases the free letters are ghosts. For given free ghosts the loop is the trace of the product
of their matrices on `V` or `L`, times a factor which has opposite signs for matter and ghosts and
does not depend on `V` and `L` otherwise (`HolomorphicGauge.chain_joined`). The factor is computed
in `LoopValue.lean`. That it is the same for `σ` and `σ⁻¹`, because the exchange of the field in the
loop with its momentum reverses the loop (`HolomorphicGauge.loop_reverse`), is used in
`ChiralDefect.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct
open scoped Classical

namespace HolomorphicGauge

section Circuits

variable {n : ℕ} {γ : Type} [Fintype γ]

/-- The sum over the closed paths of the permutation `σ`, with one matrix for each point,
`∑_f ∏_v N_v(f(σ v), f(v))`. -/
def circuit (N : Fin (n + 1) → Matrix γ γ ℂ) (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  ∑ f : Fin (n + 1) → γ, ∏ v, N v (f (σ v)) (f v)

/-- The trace of a product of matrices is a sum over paths. -/
theorem trace_path (X : Matrix γ γ ℂ) (N : Fin n → Matrix γ γ ℂ) :
    (X * (List.ofFn N).prod).trace =
      ∑ f : Fin (n + 1) → γ, X (f (Fin.last n)) (f 0) * ∏ v, N v (f v.castSucc) (f v.succ) := by
  induction n generalizing X with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, mul_one, Matrix.trace,
      ← (Equiv.funUnique (Fin 1) γ).symm.sum_comp]
    simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ih]
    conv_rhs => rw [← (Fin.consEquiv fun _ => γ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ, ← mul_assoc]
    rfl

theorem rotate_inv_zero : (finRotate (n + 1))⁻¹ 0 = Fin.last n :=
  Equiv.Perm.inv_eq_iff_eq.mpr finRotate_last.symm

theorem rotate_inv_succ (v : Fin n) : (finRotate (n + 1))⁻¹ v.succ = v.castSucc :=
  Equiv.Perm.inv_eq_iff_eq.mpr (by rw [finRotate_apply, Fin.coeSucc_eq_succ])

/-- The inverse of the rotation is a cycle through all points. -/
theorem rotate_cycle : ∀ (n : ℕ) (u v : Fin (n + 1)), (finRotate (n + 1))⁻¹.SameCycle u v
  | 0, u, v => Subsingleton.elim (α := Fin 1) u v ▸ .refl _ _
  | d + 1, u, v => Equiv.Perm.sameCycle_inv.mpr ((Graph.cycle_closedLoop d).cyclic u v)

theorem circuit_rotate (N : Fin (n + 1) → Matrix γ γ ℂ) :
    circuit N (finRotate (n + 1))⁻¹ = (List.ofFn N).prod.trace := by
  rw [List.ofFn_succ, List.prod_cons, trace_path, circuit]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.prod_univ_succ, rotate_inv_zero]
  simp only [rotate_inv_succ]

theorem circuit_conj (N : Fin (n + 1) → Matrix γ γ ℂ) (σ τ : Equiv.Perm (Fin (n + 1))) :
    circuit N (τ * σ * τ⁻¹) = circuit (N ∘ τ) σ := by
  rw [circuit, ← (Equiv.arrowCongr τ (Equiv.refl γ)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.prod_comp τ]
  simp

theorem rotate_rev : finRotate (n + 1) = Fin.revPerm * (finRotate (n + 1))⁻¹ * Fin.revPerm⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  ext v
  induction v using Fin.lastCases with
  | last => simp
  | cast v => simp [Fin.rev_succ, Fin.rev_castSucc]

/-- The sums over the closed paths of a cycle through all points and of the inverse cycle are the
traces of the products of the matrices in the two cyclic orders. -/
theorem circuit_cycle (hn : 0 < n) {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ u v, σ.SameCycle u v) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ {γ : Type} [Fintype γ] (N : Fin (n + 1) → Matrix γ γ ℂ),
      circuit N σ = (List.ofFn (N ∘ τ)).prod.trace ∧
        circuit N σ⁻¹ = (List.ofFn (N ∘ τ ∘ Fin.rev)).prod.trace := by
  obtain ⟨τ, h⟩ := sameCycle_conj hn (rotate_cycle n) hσ
  refine ⟨τ, fun N => ⟨?_, ?_⟩⟩
  · rw [← h, circuit_conj, circuit_rotate]
  · rw [← h, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc, circuit_conj, rotate_rev,
      circuit_conj, circuit_rotate]
    rfl

theorem trace_matrix {M : Type*} [AddCommGroup M] [Module ℂ M] (m : Module.Basis γ ℂ M)
    (A : Fin n → Module.End ℂ M) : (List.ofFn fun k => LinearMap.toMatrix m m (A k)).prod.trace =
      LinearMap.trace ℂ M (List.ofFn A).prod := by
  have h := map_list_prod (LinearMap.toMatrixAlgEquiv m) (List.ofFn A)
  rw [List.map_ofFn] at h
  rw [LinearMap.trace_eq_matrix_trace ℂ m]
  exact congrArg Matrix.trace h.symm

end Circuits

section Graphs

variable {n m H : ℕ} {G : Graph (n + 1) m}

/-- If each edge of a connected graph joins a vertex `v` to `σ v` for a permutation `σ`, all
vertices are in one cycle of `σ`. -/
theorem same_cycle (hG : G.Connected) {σ : Equiv.Perm (Fin (n + 1))}
    (h : ∀ j, G.tgt j = σ (G.src j) ∨ G.src j = σ (G.tgt j)) (u v : Fin (n + 1)) :
    σ.SameCycle u v := by
  induction hG u v with
  | refl => exact .refl _ _
  | tail _ ha ih =>
    obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha <;> rcases h j with h | h
    · exact h ▸ Equiv.Perm.sameCycle_apply_right.mpr ih
    · exact Equiv.Perm.sameCycle_apply_right.mp (h ▸ ih)
    · exact Equiv.Perm.sameCycle_apply_right.mp (h ▸ ih)
    · exact h ▸ Equiv.Perm.sameCycle_apply_right.mpr ih

/-- Let a Laman graph have one edge for each vertex `v`, from `v` to `σ v` or back. Then `σ` is a
permutation with one cycle. Indeed the set of the vertices `σ v` contains at least as many edges as
vertices, so it satisfies the Laman inequality only if it has `H+1` elements. -/
theorem laman_cycle (hH : 0 < H) (hL : G.Laman H 0) (e : Fin m ≃ Fin (n + 1))
    (σ : Fin (n + 1) → Fin (n + 1)) (h : ∀ j, G.src j = e j ∧ G.tgt j = σ (e j) ∨
      G.src j = σ (e j) ∧ G.tgt j = e j) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)), ⇑ρ = σ ∧ ∀ u v, ρ.SameCycle u v := by
  let S := Finset.univ.image σ
  have hS (v) : σ v ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hv (v) : G.src (e.symm v) = v ∧ G.tgt (e.symm v) = σ v ∨
      G.src (e.symm v) = σ v ∧ G.tgt (e.symm v) = v := by simpa using h (e.symm v)
  have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨_, hS 0, _, hS (σ 0), fun h' =>
    G.src_ne_tgt (e.symm (σ 0)) (by rcases hv (σ 0) with h | h <;> rw [h.1, h.2, ← h'])⟩
  have hE : S.card ≤ (G.edgeSet S).card := Finset.card_le_card_of_injOn e.symm (fun v hv' => by
    rw [Finset.mem_coe, Graph.mem_edgeSet]
    rcases hv v with h | h <;> rw [h.1, h.2]
    · exact ⟨hv', hS v⟩
    · exact ⟨hS v, hv'⟩) e.symm.injective.injOn
  obtain rfl : m = n + 1 := by simpa using Fintype.card_congr e
  have hn := laman_degree (H := H) (T := 0) _ hH hL
  have hτ := hL.2 S h2
  rw [Graph.tau, ← Graph.edgeSet_card] at hτ
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [add_zero, Nat.add_sub_cancel] at hn
  push_cast at hτ
  have hu : S = Finset.univ := Finset.eq_univ_of_card _
    (le_antisymm (Finset.card_le_univ _) (by rw [Fintype.card_fin]; nlinarith))
  have hs : Function.Surjective σ := fun u => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (hu.ge (Finset.mem_univ u))
    exact ⟨v, hv⟩
  refine ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp hs), rfl,
    same_cycle (hL.connected hH n.succ_pos) fun j => ?_⟩
  rcases h j with h | h <;> rw [h.1, h.2]
  · exact .inl rfl
  · exact .inr rfl

end Graphs

section Pairs

variable {l n : ℕ} {w w' : Fin l → Fin (n + 1)} {π : Equiv.Perm (Fin l)} {p : Matching w}
  {r t t' : Fin l}

/-- Two letters are paired by the matching. -/
def Mate (p : Matching w) (r t : Fin l) : Prop := toLex (r, t) ∈ p.val ∨ toLex (t, r) ∈ p.val

namespace Mate

theorem symm (h : Mate p r t) : Mate p t r := Or.symm h

theorem of_mem {f : Edge l} (hf : f ∈ p.val) : Mate p (ofLex f).1 (ofLex f).2 := .inl hf

/-- A letter is paired with at most one other letter. -/
theorem unique (h : Mate p r t) (h' : Mate p r t') : t = t' := by
  have key {f g : Edge l} (hf : f ∈ p.val) (hg : g ∈ p.val) (h : r ∈ ends f) (h' : r ∈ ends g) :
      f = g := by
    by_contra hn
    exact Finset.disjoint_left.mp (p.prop.unique f hf g hg hn) h h'
  rcases h with h | h <;> rcases h' with h' | h' <;>
    have := congrArg ofLex (key h h' (by simp [ends]) (by simp [ends])) <;>
    simp only [ofLex_toLex, Prod.mk.injEq] at this
  · exact this.2
  · exact this.2.trans this.1
  · exact this.1.trans this.2
  · exact this.1

theorem unused_iff : r ∈ unused p ↔ ∀ t, ¬Mate p r t := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h t ht => ht.elim (fun ht => h _ ht (by simp [ends])) fun ht =>
    h _ ht (by simp [ends]), fun h f hf hr => ?_⟩
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact h _ (of_mem hf)
  · rw [Finset.mem_singleton.mp hr] at h
    exact h _ (of_mem hf).symm

theorem move (h : Reindex w w' π) (hr : Mate p r t) : Mate (h.move p) (π r) (π t) := by
  have key {r t : Fin l} (hf : toLex (r, t) ∈ p.val) : Mate (h.move p) (π r) (π t) := by
    have hm := (h.mem_move p _).mpr hf
    change carry π _ ∈ _ at hm
    unfold carry at hm
    dsimp only at hm
    split_ifs at hm
    · exact .inl hm
    · exact .inr hm
  exact hr.elim key fun h => (key h).symm

theorem move_iff (h : Reindex w w' π) : Mate (h.move p) (π r) (π t) ↔ Mate p r t := by
  refine ⟨fun hr => ?_, move h⟩
  have hr := hr.move h.symm
  rwa [h.undo, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr

end Mate

/-- A new order of the letters does not change which words are joined. -/
theorem connected_move (h : Reindex w w' π) (hg : (graph p).Connected) :
    (graph (h.move p)).Connected := fun u v => by
  refine Relation.ReflTransGen.mono (fun u v ⟨j, hj⟩ => ⟨h.edges p j, ?_⟩) u v (hg u v)
  by_cases hi : j ∈ Reindex.turned π p
  · simpa [graph, h.oriented_edge, hi, h.owner, and_comm] using hj.symm
  · simpa [graph, h.oriented_edge, hi, h.owner] using hj

theorem card_move (h : Reindex w w' π) : (h.move p).val.card = p.val.card := by simp [Reindex.move]

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

/-- The class of a summand of the bracket is the class of the Wick contraction. -/
theorem realize_output (a : Fin l → ι) (p : Matching w) (P : Jets (Fin l) H) :
    G.realizeClass (a ∘ freeLabel p) (G.output a 1 p P) = (totalsOp G.odd H).mkQ (remove G.odd H
      (wickTerm p (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) 1 T P)) := by
  rw [wickTerm_apply, one_pow, one_mul, map_smul, map_smul, PairingData.output]
  split_ifs with h
  · rw [one_pow, one_smul, map_smul, PairingData.realizeClass_apply]
    rfl
  · rw [map_zero]
    refine (smul_eq_zero_of_right _ ?_).symm
    by_cases hu : (unused p).Nonempty
    · have h0 : wickJet p T P = 0 :=
        PairingData.wickJet_off_laman p P fun h' => h ⟨h'.1, h'.2, hu⟩
      refine (congrArg (fun Q => (totalsOp G.odd H).mkQ (remove G.odd H
        ((freeLetters p (G.fields.letters a)).realize Q))) h0).trans ?_
      simp only [map_zero]
    · refine (congrArg _ (remove_empty _ ?_ _)).trans (map_zero _)
      rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero] at hu

/-- A permutation of the letters which preserves the words changes a summand of the bracket by the
sign of the permutations of the odd letters in each word. -/
theorem realize_move (hG : G.fields.Compatible) (hd : 0 < H + T) (h : Reindex w w' π)
    (a : Fin l → ι) (p : Matching w) (P : Jets (Fin l) H) :
    G.realizeClass ((a ∘ π.symm) ∘ freeLabel (h.move p))
      (G.output (a ∘ π.symm) 1 (h.move p) (MvPolynomial.rename (Prod.map π id) P)) =
        withinSign (oddPlaces G.odd a) w π •
          G.realizeClass (a ∘ freeLabel p) (G.output a 1 p P) := by
  rw [realize_output, realize_output, oddPlaces_move, ← map_smul, ← map_smul]
  exact congrArg (fun x => (totalsOp G.odd H).mkQ (remove G.odd H x))
    (h.term p hd (G.fields.pair_parity a) (G.fields.transports a hG π) (G.fields.super_letters a)
      (by simp [Fields.letters]) 1 P)

end Pairs

open Abelian (Place vertex kind site shape Joined loopSign vertex_site kind_site site_eq site_lt
  site_injective prod_place prod_edges edge_ends loopSign_not)

/-- The matchings of the letters of `n+1` words with three letters. -/
abbrev Pairings (H n : ℕ) : Type := Matching (vertex : Place H n → Fin (n + 1))

/-- The matching `p` is a closed loop. The letter `0` of each word `v` is paired with the letter `2`
of the word `σ v`, and `J` is an enumeration of the pairs. -/
abbrev Follows {H n : ℕ} (p : Pairings H n) (σ : Equiv.Perm (Fin (n + 1)))
    (J : Fin (n + 1) ≃ Fin p.val.card) : Prop :=
  ∀ v, label p (J v) = if σ v < v then toLex (site (σ v) 2, site v 0)
    else toLex (site v 0, site (σ v) 2)

section Turns

variable {H n : ℕ} {τ : Fin (n + 1) → Equiv.Perm (Fin 3)}

/-- The permutation of the letters by `τ v` in each word `v`. -/
def turn (τ : Fin (n + 1) → Equiv.Perm (Fin 3)) : Equiv.Perm (Place H n) where
  toFun r := site (vertex r) (τ (vertex r) (kind r))
  invFun r := site (vertex r) ((τ (vertex r)).symm (kind r))
  left_inv r := by simp only [vertex_site, kind_site, Equiv.symm_apply_apply, site_eq]
  right_inv r := by simp only [vertex_site, kind_site, Equiv.apply_symm_apply, site_eq]

theorem turn_site (v : Fin (n + 1)) (k : Fin 3) :
    turn τ (site v k : Place H n) = site v (τ v k) := by
  change site _ _ = _
  rw [vertex_site, kind_site]

theorem reindex (τ : Fin (n + 1) → Equiv.Perm (Fin 3)) :
    Reindex (vertex : Place H n → Fin (n + 1)) vertex (turn τ) := ⟨fun _ => vertex_site _ _⟩

theorem turn_symm (h : ∀ v, (τ v).symm = τ v) :
    (turn τ : Equiv.Perm (Place H n)).symm = turn τ := by
  ext1 r
  change site _ _ = site _ _
  rw [h]

variable {p : Pairings H n}

theorem move_twice (h : ∀ v, (τ v).symm = τ v) : (reindex τ).move ((reindex τ).move p) = p := by
  have key {π : Equiv.Perm (Place H n)} (hπ : Reindex vertex vertex π) (he : π = turn τ) (q) :
      hπ.move q = (reindex τ).move q := by
    subst he
    rfl
  rw [← key (reindex τ).symm (turn_symm h), Reindex.undo]

theorem mate_turn (r : Place H n) :
    (∀ t, ¬Mate ((reindex τ).move p) (turn τ r) t) ↔ ∀ t, ¬Mate p r t :=
  (turn τ).surjective.forall.trans (forall_congr' fun _ => not_congr (Mate.move_iff _))

/-- The sign of a permutation of the letters in each word, if the parity `o k` of a letter depends
only on its place `k` in the word. -/
theorem withinSign_turn (o : Fin 3 → Bool) (τ : Fin (n + 1) → Equiv.Perm (Fin 3)) :
    withinSign (oddPlaces o (kind : Place H n → Fin 3)) vertex (turn τ) = ∏ v, ∏ k, ∏ l,
      if (o k = true ∧ o l = true) ∧ k < l ∧ τ v l < τ v k then (-1 : ℂ) else 1 := by
  have h (v u : Fin (n + 1)) (k l : Fin 3) : (if vertex (site v k : Place H n) = vertex
      (site u l : Place H n) ∧ (site v k : Place H n) < site u l ∧
        turn τ (site u l : Place H n) < turn τ (site v k) then (-1 : ℂ) else 1) =
      if v = u then (if k < l ∧ τ v l < τ v k then -1 else 1) else 1 := by
    by_cases hv : v = u
    · subst hv
      simp [vertex_site, turn_site, site_lt]
    · simp [vertex_site, hv]
  simp only [withinSign_eq, oddPlaces, Finset.prod_filter, prod_place, kind_site, h]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : o k = true
  · rw [ite_eq_left hk]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : o l = true <;> simp [hk, hl]
  · simp [hk]

end Turns

section Cycles

variable {H n : ℕ} {p : Pairings H n}

theorem joined_iff : Joined p ↔
    ∀ r t, Mate p r t → kind r = 0 ∧ kind t = 2 ∨ kind r = 2 ∧ kind t = 0 :=
  ⟨fun h _ _ hr => hr.elim (h _) fun hr => (h _ hr).symm.imp And.symm And.symm,
    fun h _ hf => h _ _ (Mate.of_mem hf)⟩

/-- If there are as many pairs as words, and each joins a letter `0` to a letter `2`, exactly the
letters `1` are free. -/
theorem kind_one_iff (hj : Joined p) (hc : p.val.card = n + 1) (r : Place H n) :
    (∀ t, ¬Mate p r t) ↔ kind r = 1 := by
  refine ⟨fun h => hj.kind_unused hc (Mate.unused_iff.mpr h), fun h t ht => ?_⟩
  rcases joined_iff.mp hj r t ht with h' | h' <;> rw [h] at h' <;> exact absurd h'.1 (by decide)

/-- Every pair joins a letter `0` to a letter which is not `0`. -/
def Directed (p : Pairings H n) : Prop := ∀ r t, Mate p r t → (kind r = 0 ↔ kind t ≠ 0)

/-- Let each pair join a letter `0` to another letter, and let there be as many pairs as words. If
the graph is a Laman graph, it is a closed loop: the letter `0` of the word `v` is paired with a
letter of the word `σ v`, where `σ` is a cycle through all words. -/
theorem exists_cycle (hH : 0 < H) (hd : Directed p) (hc : p.val.card = n + 1)
    (hL : (graph p).Laman H 0) : ∃ σ : Equiv.Perm (Fin (n + 1)),
      (∀ v, ∃ k, k ≠ 0 ∧ Mate p (site v 0) (site (σ v) k)) ∧ ∀ u v, σ.SameCycle u v := by
  have hz (j : Fin p.val.card) : ∃ v t, kind t ≠ 0 ∧
      (label p j = toLex (site v 0, t) ∨ label p j = toLex (t, site v 0)) := by
    have hm := hd _ _ (Mate.of_mem (label_mem p j))
    by_cases hk : kind (ofLex (label p j)).1 = 0
    · exact ⟨_, _, hm.mp hk, .inl (by rw [← hk, site_eq]; rfl)⟩
    · exact ⟨_, _, hk, .inr (by rw [← not_not.mp (mt hm.mpr hk), site_eq]; rfl)⟩
  choose z t hk hz using hz
  have h0 (j : Fin p.val.card) : site (z j) 0 ∈ ends (label p j) := by
    rcases hz j with h | h <;> simp [h, ends]
  have hi : Function.Injective z := fun i j h => by_contra fun hn => Finset.disjoint_left.mp
    (p.prop.unique _ (label_mem p i) _ (label_mem p j) ((label p).injective.ne hn)) (h0 i)
      (h ▸ h0 j)
  let e := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hi, by simp [hc]⟩)
  obtain ⟨σ, hσ, hs⟩ := laman_cycle hH hL e (fun v => vertex (t (e.symm v))) fun j => by
    rw [e.symm_apply_apply, show e j = z j from rfl]
    rcases hz j with h | h
    · exact .inl ⟨by simp [graph, h, vertex_site], by simp [graph, h]⟩
    · exact .inr ⟨by simp [graph, h], by simp [graph, h, vertex_site]⟩
  refine ⟨σ, fun v => ⟨_, hk (e.symm v), ?_⟩, hs⟩
  have h := hz (e.symm v)
  rw [show z (e.symm v) = v from e.apply_symm_apply v] at h
  rw [hσ, site_eq]
  exact h.imp (fun h => by rw [← h]; exact label_mem p _) fun h => by rw [← h]; exact label_mem p _

/-- Exchange the letters `1` and `2` in the words of `K`. -/
def swapOn (K : Finset (Fin (n + 1))) (v : Fin (n + 1)) : Equiv.Perm (Fin 3) :=
  if v ∈ K then Equiv.swap 1 2 else 1

theorem swapOn_symm (K : Finset (Fin (n + 1))) (v : Fin (n + 1)) :
    (swapOn K v).symm = swapOn K v := by
  unfold swapOn
  split_ifs
  · exact Equiv.symm_swap _ _
  · rfl

/-- In a closed loop there is one way to exchange the letters `1` and `2` in some of the words, such
that each letter `0` is paired with a letter `2`. -/
theorem existsUnique_swap (hH : 0 < H) (hd : Directed p) (hc : p.val.card = n + 1)
    (hL : (graph p).Laman H 0) :
    ∃! K : Finset (Fin (n + 1)), Joined ((reindex (swapOn K)).move p) := by
  obtain ⟨σ, hσ, -⟩ := exists_cycle hH hd hc hL
  choose k hk hσ using hσ
  let K : Finset (Fin (n + 1)) := Finset.univ.filter fun u => ∃ t, Mate p (site u 1) t
  refine ⟨K, joined_iff.mpr fun r t hr => ?_, fun K hK => ?_⟩
  · obtain ⟨r, rfl⟩ := (turn (swapOn K)).surjective r
    obtain ⟨t, rfl⟩ := (turn (swapOn K)).surjective t
    rw [Mate.move_iff] at hr
    have key {r t : Place H n} (hr : Mate p r t) (h : kind r = 0) :
        kind (turn (swapOn K) r) = 0 ∧ kind (turn (swapOn K) t) = 2 := by
      rw [← site_eq r, h] at hr ⊢
      generalize vertex r = v at hr ⊢
      obtain rfl := (hσ v).unique hr
      rw [turn_site, turn_site, kind_site, kind_site]
      refine ⟨by unfold swapOn; split_ifs <;> decide, ?_⟩
      by_cases h1 : k v = 1
      · rw [h1] at hr ⊢
        rw [swapOn, ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hr.symm⟩)]
        decide
      · have h2 : k v = 2 := by have := hk v; omega
        rw [h2, swapOn, ite_eq_right fun h' => ?_]
        · rfl
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp h').2
        have h0 : kind t = 0 := (hd _ _ ht.symm).mpr (by rw [kind_site]; decide)
        rw [← site_eq t, h0] at ht
        obtain ⟨h3, h4⟩ := site_injective (ht.symm.unique (hσ _))
        rw [σ.injective h3] at h1
        exact h1 h4.symm
    by_cases h : kind r = 0
    · exact .inl (key hr h)
    · exact .inr (key hr.symm ((hd _ _ hr.symm).mpr h)).symm
  · ext u
    have h := (kind_one_iff hK ((card_move _).trans hc) _).symm.trans (mate_turn (site u 1))
    rw [turn_site, kind_site] at h
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u), ← not_iff_not, not_exists, ← h,
      swapOn]
    split_ifs with hu <;> simp [hu]

end Cycles

section Reverse

variable {H n : ℕ} {p : Pairings H n}

variable (p) in
/-- The matching with the letters `0` and `2` exchanged in each word. -/
def reverse : Pairings H n := (reindex fun _ => Equiv.swap 0 2).move p

theorem reverse_twice : reverse (reverse p) = p := move_twice fun _ => Equiv.symm_swap _ _

theorem reverse_card : (reverse p).val.card = p.val.card := card_move _

theorem reverse_joined (hj : Joined p) : Joined (reverse p) := by
  refine joined_iff.mpr fun r t hr => ?_
  obtain ⟨r, rfl⟩ := (turn fun _ => Equiv.swap 0 2).surjective r
  obtain ⟨t, rfl⟩ := (turn fun _ => Equiv.swap 0 2).surjective t
  have h := joined_iff.mp hj r t ((Mate.move_iff _).mp hr)
  rw [← site_eq r, ← site_eq t, turn_site, turn_site, kind_site, kind_site]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide

variable {σ : Equiv.Perm (Fin (n + 1))} {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J)

include hJ

/-- If the letter `0` of `v` is paired with the letter `2` of `σ v`, then in the reversed matching
the letter `0` of `v` is paired with the letter `2` of `σ⁻¹ v`. -/
theorem reverse_label : ∃ J', Follows (reverse p) σ⁻¹ J' := by
  refine ⟨(σ⁻¹).trans (J.trans ((reindex fun _ => Equiv.swap 0 2).edges p)), fun v => ?_⟩
  refine ((reindex fun _ => Equiv.swap 0 2).edges_apply p _).trans ?_
  have hi : σ (σ⁻¹ v) = v := σ.apply_symm_apply v
  have hv : v ≠ σ⁻¹ v := fun h => (graph p).src_ne_tgt (J (σ⁻¹ v)) <| by
    rcases edge_ends hJ (σ⁻¹ v) with h' | h' <;> rw [h'.1, h'.2, hi, ← h]
  rw [carry_ordered (p.prop.ordered _ (label_mem p _)), hJ, hi]
  generalize σ⁻¹ v = u at hv
  rcases lt_or_gt_of_ne hv with h | h <;> simp [h, h.not_gt, turn_site, site_lt, hv]

theorem loop_cycle (hg : (graph p).Connected) (u v : Fin (n + 1)) : σ.SameCycle u v := by
  refine same_cycle hg (fun j => ?_) u v
  obtain ⟨i, rfl⟩ := J.surjective j
  rcases edge_ends hJ i with h | h <;> rw [h.1, h.2]
  · exact .inl rfl
  · exact .inr rfl

end Reverse

section Words

variable {ι : Type} {H n : ℕ}

/-- The labels of `n+1` words with three letters: `x v`, `c v`, `y v` in the word `v`. -/
def letters (x c y : Fin (n + 1) → ι) (r : Place H n) : ι :=
  ![x (vertex r), c (vertex r), y (vertex r)] (kind r)

variable {x c y : Fin (n + 1) → ι}

theorem letters_site (v : Fin (n + 1)) (k : Fin 3) :
    letters x c y (site v k : Place H n) = ![x v, c v, y v] k := by
  rw [letters, vertex_site, kind_site]

theorem letters_reverse : letters x c y ∘ (turn fun _ => Equiv.swap 0 2).symm =
    (letters y c x : Place H n → ι) := by
  funext r
  rw [turn_symm fun _ => Equiv.symm_swap _ _, Function.comp_apply, ← site_eq r, turn_site,
    letters_site, letters_site]
  generalize kind r = k
  fin_cases k <;> rfl

theorem letters_swap (K : Finset (Fin (n + 1))) : letters x c y ∘ (turn (swapOn K)).symm =
    (letters x (fun v => if v ∈ K then y v else c v) (fun v => if v ∈ K then c v else y v) :
      Place H n → ι) := by
  funext r
  rw [turn_symm (swapOn_symm K), Function.comp_apply, ← site_eq r, turn_site, letters_site,
    letters_site, swapOn]
  generalize kind r = k
  split_ifs <;> fin_cases k <;> rfl

theorem oddPlaces_letters (odd : ι → Bool) {o o' : Bool} (hx : ∀ v, odd (x v) = o)
    (hc : ∀ v, odd (c v) = true) (hy : ∀ v, odd (y v) = o') :
    oddPlaces odd (letters x c y : Place H n → ι) = oddPlaces ![o, true, o'] kind := by
  refine Finset.filter_congr fun r _ => ?_
  rw [← site_eq r, letters_site, kind_site]
  generalize kind r = k
  fin_cases k
  · exact (hx _).congr_left
  · exact (hc _).congr_left
  · exact (hy _).congr_left

variable (G : PairingData ι H 0) {p : Pairings H n}

/-- The summand of a matching in the bracket of `n+1` words with three letters without derivatives
and with the labels `a`. -/
def term (a : Place H n → ι) (p : Pairings H n) : In G.odd H :=
  G.realizeClass (a ∘ freeLabel p) (G.output a 1 p (tensorJets (JetWord.jets (shape H n))))

theorem jets_one : tensorJets (JetWord.jets (shape H n)) = 1 := Finset.prod_eq_one fun r _ => by
  change MvPolynomial.rename _ (orders 0) = 1
  rw [orders_zero, map_one]

section Contributing

variable {G} {a : Place H n → ι} (h : term G a p ≠ 0)

include h

theorem output_ne : G.output a 1 p (tensorJets (JetWord.jets (shape H n))) ≠ 0 :=
  fun h' => h (by rw [term, h', map_zero])

theorem term_pairs {r t : Place H n} (hr : toLex (r, t) ∈ p.val) : G.pair (a r) (a t) ≠ 0 :=
  G.output_pairs a 1 p _ (output_ne h) _ hr

theorem term_laman : (graph p).Laman H 0 := (G.output_support _ p _ (output_ne h)).1

end Contributing

theorem term_turn (hG : G.fields.Compatible) (hH : 0 < H) (τ : Fin (n + 1) → Equiv.Perm (Fin 3))
    (a : Place H n → ι) : term G (a ∘ (turn τ).symm) ((reindex τ).move p) =
      withinSign (oddPlaces G.odd a) vertex (turn τ) • term G a p := by
  have h := realize_move G hG hH (reindex τ) a p 1
  rw [map_one] at h
  rwa [term, term, jets_one]

/-- What is left of a closed loop with free letters `c`: the weight of its graph, applied to these
letters. -/
def rest (p : Pairings H n) (c : Fin (n + 1) → ι) : In G.odd H :=
  G.realizeClass (fun r => c (vertex (freeLabel p r)))
    (if p.val.Nonempty ∧ (graph p).Laman H 0 ∧ (unused p).Nonempty then diagonal (H + 0) (n + 1) •
      jetClass _ _ (wickJet p 0 (tensorJets (JetWord.jets (shape H n)))) else 0)

theorem term_loop (hj : Joined p) (hc : p.val.card = n + 1) :
    term G (letters x c y) p = wickFactor (oddPlaces G.odd (letters x c y))
      (G.fields.coeff (letters x c y)) p • rest G p c := by
  have hl : letters x c y ∘ freeLabel p = fun r => c (vertex (freeLabel p r)) := by
    funext r
    change ![_, _, _] (kind (freeLabel p r)) = _
    rw [freeLabel, hj.kind_unused hc ((unused p).orderEmbOfFin_mem rfl r)]
    rfl
  rw [term, hl, rest, PairingData.output, one_pow, one_smul]
  split_ifs
  · simp only [map_smul, smul_smul]
    congr 1
    ring
  · simp only [map_zero, smul_zero]

variable {G} in
theorem pair_reverse (hG : G.fields.Compatible) (hH : 0 < H) (i j : ι) : G.pair j i =
    (if G.odd i = true ∨ G.odd j = true then 1 else -1) * G.pair i j := by
  by_cases h0 : G.pair i j = 0
  · exact (hG i j).trans (by rw [show G.fields.pair i j = 0 from h0, h0, mul_zero, mul_zero])
  · obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
    have hp := G.parity i j h0
    refine (hG i j).trans (congrArg (· * G.pair i j) ?_)
    change (-1 : ℂ) ^ (d + 1 + 0) * (if G.odd i = true ∧ G.odd j = true then -1 else 1) = _
    rw [add_zero, Nat.add_sub_cancel] at hp
    rw [add_zero, pow_succ, ← hp]
    cases G.odd i <;> cases G.odd j <;> simp

/-- The sign of the exchange of the letters `0` and `2` in a word with an odd letter `1`. -/
theorem reverse_sign (a b : Bool) : (∏ k : Fin 3, ∏ l : Fin 3,
    if (![a, true, b] k = true ∧ ![a, true, b] l = true) ∧ k < l ∧
      Equiv.swap 0 2 l < Equiv.swap 0 2 k then (-1 : ℂ) else 1) =
        if a = true ∨ b = true then -1 else 1 := by
  cases a <;> cases b <;> simp [Fin.prod_univ_three, Equiv.swap_apply_def]

/-- In a word with odd letters `1` and `2` the exchange of these letters has the sign `-1`. -/
theorem swap_sign (K : Finset (Fin (n + 1))) (v : Fin (n + 1)) (o : Bool) :
    (∏ k : Fin 3, ∏ l : Fin 3, if (![o, true, true] k = true ∧ ![o, true, true] l = true) ∧
      k < l ∧ swapOn K v l < swapOn K v k then (-1 : ℂ) else 1) = if v ∈ K then -1 else 1 := by
  unfold swapOn
  split_ifs <;> cases o <;> simp [Fin.prod_univ_three, Equiv.swap_apply_def]

section Factor

variable {σ : Equiv.Perm (Fin (n + 1))} {J : Fin (n + 1) ≃ Fin p.val.card} (hJ : Follows p σ J)
  {o o' : Bool}

include hJ

/-- The Wick factor of a closed loop, in terms of the pairings of the letters `0` with the letters
`2`. -/
theorem factor_loop (hG : G.fields.Compatible) (hH : 0 < H) (hx : ∀ v, G.odd (x v) = o)
    (hc : ∀ v, G.odd (c v) = true) (hy : ∀ v, G.odd (y v) = o') :
    wickFactor (oddPlaces G.odd (letters x c y)) (G.fields.coeff (letters x c y)) p =
      (∏ v, G.pair (x v) (y (σ v))) * loopSign p σ o o' := by
  have hp (v u : Fin (n + 1)) {k l : Fin 3} (h : k ≠ l) : G.fields.coeff (letters x c y)
      (toLex ((site v k : Place H n), site u l)) =
        G.pair (![x v, c v, y v] k) (![x u, c u, y u] l) := by
    refine (ite_eq_right fun h' => h (site_injective h').2).trans ?_
    change G.pair (letters x c y (site v k)) (letters x c y (site u l)) = _
    rw [letters_site, letters_site]
  rw [wickFactor, prod_edges J, oddPlaces_letters _ hx hc hy, loopSign, mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hJ, apply_ite (G.fields.coeff _), hp _ _ (by decide), hp _ _ (by decide)]
  by_cases h : σ v < v
  · rw [ite_eq_left h, ite_eq_left h]
    exact (pair_reverse hG hH (x v) (y (σ v))).trans (by rw [hx, hy, mul_comm])
  · rw [ite_eq_right h, ite_eq_right h]
    exact (mul_one _).symm

/-- **Reversal of a closed loop.** Let `f` be a field of any parity with momentum `b`. A closed loop
of `f` through `H+1` words is equal to the reversed loop with the same free letters. -/
theorem loop_reverse (hG : G.fields.Compatible) (hH : 0 < H) (hn : n = H) (hj : Joined p)
    (hc : p.val.card = n + 1) (hg : (graph p).Connected) {b f : ι} (hb : G.pair b f = 1)
    (hc' : ∀ v, G.odd (c v) = true) :
    loopSign (reverse p) σ⁻¹ (G.odd b) (G.odd f) • rest G (reverse p) c =
      loopSign p σ (G.odd b) (G.odd f) • rest G p c := by
  obtain ⟨J', hJ'⟩ := reverse_label hJ
  have hf' : G.pair f b = if G.odd b = true ∨ G.odd f = true then 1 else -1 := by
    rw [pair_reverse hG hH b f, hb, mul_one]
  have h1 := term_loop (x := fun _ => b) (c := c) (y := fun _ => f) G hj hc
  have h2 := term_loop (x := fun _ => f) (c := c) (y := fun _ => b) G (reverse_joined hj)
    (reverse_card.trans hc)
  have h3 := term_turn (p := p) G hG hH (fun _ => Equiv.swap 0 2)
    (letters (fun _ => b) c fun _ => f)
  rw [letters_reverse, oddPlaces_letters _ (fun _ => rfl) hc' (fun _ => rfl), withinSign_turn] at h3
  simp only [reverse_sign, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  rw [h1, factor_loop G hJ hG hH (fun _ => rfl) hc' (fun _ => rfl)] at h3
  replace h3 := h2.symm.trans h3
  rw [factor_loop G hJ' hG hH (fun _ => rfl) hc' (fun _ => rfl)] at h3
  simp only [hb, hf', Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h3
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  have hp := G.parity b f (by rw [hb]; exact one_ne_zero)
  rw [add_zero, Nat.add_sub_cancel] at hp
  have hs : (-1 : ℂ) ^ (n + 1) = (-1) ^ ((G.odd b).toNat + (G.odd f).toNat) := by
    rw [hp, hn, pow_succ, pow_succ, mul_assoc, neg_mul_neg, one_mul, mul_one]
  have h := loopSign_not hJ' (connected_move _ hg) (G.odd b) (G.odd f)
  cases hob : G.odd b <;> cases hof : G.odd f <;> rw [hob, hof] at h3 hs h <;>
    simp at h3 hs h ⊢ <;> rw [hs] at h3
  · linear_combination (norm := module) h3
  · rw [h] at h3
    linear_combination (norm := module) -h3
  · rw [h] at h3
    linear_combination (norm := module) -h3
  · linear_combination (norm := module) h3

end Factor

theorem term_off_laman (h : ¬(graph p).Laman H 0) (a : Place H n → ι) : term G a p = 0 :=
  by_contra fun h' => h (term_laman h')

theorem reverse_off_laman (hG : G.fields.Compatible) (hH : 0 < H) (h : ¬(graph p).Laman H 0)
    (a : Place H n → ι) : term G a (reverse p) = 0 := by
  have h' := term_turn (p := p) G hG hH (fun _ => Equiv.swap 0 2) (a ∘ turn fun _ => Equiv.swap 0 2)
  rwa [term_off_laman G h, smul_zero, Function.comp_assoc, Equiv.self_comp_symm] at h'

end Words

section Chains

variable {H n : ℕ} {α β γ : Type}

/-- The free theory of the ghosts `c^a`, the matter fields `X^i` and their momenta, without
topological directions. -/
abbrev free (H : ℕ) (α β : Type) : PairingData ((α ⊕ β) ⊕ (α ⊕ β)) H 0 :=
  cotangent H 0 (GaugeTheory.parity α β)

/-- The parity of the momenta `b_a` of the ghosts. -/
def antighostOdd (H : ℕ) : Bool := true ^^ decide (Odd (H + 0 - 1))

/-- The labels of the words `b_m c^a φ^f` with `w v = (m, a, f)`, where the fields `φ` are the
ghosts (`t = Sum.inl`) or the matter fields (`t = Sum.inr`). -/
def chainLetters (t : γ → α ⊕ β) (w : Fin (n + 1) → γ × α × γ) :
    Place H n → (α ⊕ β) ⊕ (α ⊕ β) :=
  letters (fun v => .inr (t (w v).1)) (fun v => .inl (.inl (w v).2.1)) fun v => .inl (t (w v).2.2)

theorem sum_words [Fintype α] [Fintype γ] {E : Type*} [AddCommMonoid E]
    (F : (Fin n → γ × α × γ) → E) :
    ∑ w, F w = ∑ a : Fin n → α, ∑ f : Fin n → γ, ∑ m : Fin n → γ, F fun v => (m v, a v, f v) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => γ) fun _ => α × γ).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α)
      fun _ => γ).symm.sum_comp, Fintype.sum_prod_type]
  rfl

variable [Fintype α] [Fintype γ]

/-- The summand of a matching, summed over all words `b_m c^a φ^f` with the coefficients
`M_a(m, f)`. -/
def chain (t : γ → α ⊕ β) (M : α → Matrix γ γ ℂ) (p : Pairings H n) : In (free H α β).odd H :=
  ∑ w : Fin (n + 1) → γ × α × γ, (∏ v, M (w v).2.1 (w v).1 (w v).2.2) •
    term (free H α β) (chainLetters t w) p

omit [Fintype α] in
/-- The closed loop of a ghost with the free ghosts `c^(a v)`, without the structure constants. -/
def ghostLoop (p : Pairings H n) (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → α) :
    In (free H α β).odd H :=
  loopSign p σ (antighostOdd H) true • rest (free H α β) p fun v => .inl (.inl (a v))

variable {p : Pairings H n} {σ : Equiv.Perm (Fin (n + 1))} {J : Fin (n + 1) ≃ Fin p.val.card}
  (hJ : Follows p σ J)

include hJ

/-- **Closed loops as traces.** The value of a closed loop is a sum over the labels `a` of its free
letters, which are ghosts. It depends on the field in the loop by the sum over the closed paths of
the matrices `M_a` and by a sign, `1` for a ghost and `-1` for a matter field. -/
theorem chain_joined (hH : 0 < H) (hj : Joined p) (hc : p.val.card = n + 1)
    (hg : (graph p).Connected) {t : γ → α ⊕ β} (ht : Function.Injective t) {s : Bool}
    (hs : ∀ g, GaugeTheory.parity α β (t g) = s) (M : α → Matrix γ γ ℂ) :
    chain t M p = ∑ a : Fin (n + 1) → α,
      (circuit (fun v => M (a v)) σ * if s = true then 1 else -1) • ghostLoop p σ a := by
  rw [chain, sum_words]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (m f : Fin (n + 1) → γ) :
      term (free H α β) (chainLetters t fun v => (m v, a v, f v)) p =
        (if m = f ∘ σ then 1 else 0 : ℂ) • (if s = true then 1 else -1 : ℂ) • ghostLoop p σ a := by
    have hp : ∏ v, (free H α β).pair (.inr (t (m v))) (.inl (t (f (σ v)))) =
        if m = f ∘ σ then 1 else 0 := by
      simp only [ht.eq_iff]
      rw [Finset.prod_ite_zero, Finset.prod_const_one]
      simp [funext_iff]
    have h1 (v : Fin (n + 1)) : (free H α β).odd (.inr (t (m v))) =
        (s ^^ decide (Odd (H + 0 - 1))) := congrArg (· ^^ _) (hs _)
    have h2 (v : Fin (n + 1)) : (free H α β).odd (.inl (.inl (a v))) = true := rfl
    have h3 (v : Fin (n + 1)) : (free H α β).odd (.inl (t (f v))) = s := hs _
    rw [chainLetters, term_loop _ hj hc, factor_loop (free H α β) hJ (cotangent_compatible _ _ _) hH
      h1 h2 h3, hp, mul_smul, ghostLoop, smul_smul (if s = true then 1 else -1 : ℂ)]
    congr 2
    cases s
    · have h := loopSign_not hJ hg (antighostOdd H) true
      rw [antighostOdd] at h ⊢
      rw [Bool.true_xor, Bool.not_not, Bool.not_true] at h
      rw [Bool.false_xor, h, Bool.true_xor]
      simp
    · rw [ite_eq_left rfl, one_mul]
      rfl
  simp only [h]
  rw [circuit, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (f ∘ σ) (fun m _ hm => by rw [ite_eq_right hm, zero_smul, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_smul, mul_smul]
  rfl

end Chains

section Sums

variable {H n : ℕ} {α β : Type} {p : Pairings H n}

/-- In a contributing matching each pair joins the momentum in front of a word to another letter. -/
theorem term_directed {a : Place H n → (α ⊕ β) ⊕ (α ⊕ β)} (h : term (free H α β) a p ≠ 0)
    (ha : ∀ r, (a r).isRight = true ↔ kind r = 0) : Directed p := by
  have key {r t : Place H n} (hr : toLex (r, t) ∈ p.val) : kind r = 0 ↔ ¬kind t = 0 := by
    rw [← ha, ← ha]
    exact cotangent_ends _ _ (term_pairs h hr)
  intro r t hr
  rcases hr with hr | hr
  · exact key hr
  · have := key hr
    tauto

theorem chain_momentum {γ : Type} (t : γ → α ⊕ β) (w : Fin (n + 1) → γ × α × γ) (r : Place H n) :
    (chainLetters t w r).isRight = true ↔ kind r = 0 := by
  rw [← site_eq r, chainLetters, letters_site, kind_site]
  generalize kind r = k
  fin_cases k <;> simp

/-- The momentum `b_i` is paired only with the matter field `X^i`. -/
theorem matter_joined {w : Fin (n + 1) → β × α × β}
    (h : term (free H α β) (chainLetters .inr w) p ≠ 0) : Joined p := by
  intro f hf
  have hp : (free H α β).pair (chainLetters .inr w (ofLex f).1) (chainLetters .inr w (ofLex f).2) ≠
      0 := term_pairs h hf
  rw [chainLetters, letters, letters] at hp
  generalize kind (ofLex f).1 = k at hp ⊢
  generalize kind (ofLex f).2 = l at hp ⊢
  fin_cases k <;> fin_cases l <;> simp at hp ⊢

variable [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis α ℂ L)

/-- The matrices of the adjoint representation. -/
def adjoint (a : α) : Matrix α α ℂ := LinearMap.toMatrix b b (LieAlgebra.ad ℂ L (b a))

theorem adjoint_swap (a x y : α) : adjoint b a x y = -adjoint b y x a := by
  rw [adjoint, adjoint, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply, ← lie_skew, map_neg, Finsupp.neg_apply]

/-- Exchange the two ghosts in the words of `K`. -/
def swapGhosts (K : Finset (Fin (n + 1))) (w : Fin (n + 1) → α × α × α) (v : Fin (n + 1)) :
    α × α × α := if v ∈ K then ((w v).1, (w v).2.2, (w v).2.1) else w v

omit [Fintype α] in
theorem swapGhosts_twice (K : Finset (Fin (n + 1))) :
    Function.Involutive (swapGhosts K : (Fin (n + 1) → α × α × α) → _) := fun w => by
  funext v
  by_cases h : v ∈ K <;> simp [swapGhosts, h]

/-- The exchange of the two ghosts in some of the words does not change the sum over all words
`b_x c^a c^y`. -/
theorem chain_swap (hH : 0 < H) (K : Finset (Fin (n + 1))) :
    (chain .inl (adjoint b) ((reindex (swapOn K)).move p) : In (free H α β).odd H) =
      chain .inl (adjoint b) p := by
  rw [chain, ← Equiv.sum_comp (swapGhosts_twice K).toPerm, chain]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hl : (chainLetters .inl (swapGhosts K w) : Place H n → (α ⊕ β) ⊕ (α ⊕ β)) =
      chainLetters .inl w ∘ (turn (swapOn K)).symm := by
    rw [chainLetters, chainLetters, letters_swap]
    congr 1 <;> funext v <;> by_cases h : v ∈ K <;> simp [swapGhosts, h]
  have ho : oddPlaces (free H α β).odd (chainLetters .inl w) =
      oddPlaces ![antighostOdd H, true, true] (kind : Place H n → Fin 3) :=
    oddPlaces_letters _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hc : ∏ v, adjoint b (swapGhosts K w v).2.1 (swapGhosts K w v).1 (swapGhosts K w v).2.2 =
      (∏ v, if v ∈ K then -1 else 1) * ∏ v, adjoint b (w v).2.1 (w v).1 (w v).2.2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : v ∈ K
    · simp only [swapGhosts, h, ↓reduceIte]
      rw [adjoint_swap, neg_one_mul]
    · simp only [swapGhosts, h, ↓reduceIte, one_mul]
  change (∏ v, adjoint b (swapGhosts K w v).2.1 (swapGhosts K w v).1 (swapGhosts K w v).2.2) •
    term _ (chainLetters .inl (swapGhosts K w)) _ = _
  rw [hl, term_turn _ (cotangent_compatible _ _ _) hH, hc, ho, withinSign_turn]
  simp only [swap_sign]
  rw [smul_smul, mul_right_comm, Abelian.prod_mul_self _ _ fun v => Abelian.sign_mul_self _,
    one_mul]

/-- The sum over the closed loops of ghosts. In each word one of two ghosts can be paired. -/
theorem sum_ghosts (hH : 0 < H) :
    ∑ p : Pairings H n with p.val.card = n + 1,
      (chain .inl (adjoint b) p : In (free H α β).odd H) = (2 : ℂ) ^ (n + 1) •
        ∑ p : Pairings H n with p.val.card = n + 1 ∧ Joined p, chain .inl (adjoint b) p := by
  let F (p : Pairings H n) : In (free H α β).odd H := chain .inl (adjoint b) p
  have h1 (p : Pairings H n) (hp : p.val.card = n + 1) :
      F p = ∑ K : Finset (Fin (n + 1)),
        if Joined ((reindex (swapOn K)).move p) then F p else 0 := by
    by_cases h0 : F p = 0
    · simp only [h0, ite_self, Finset.sum_const_zero]
    · obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      have hw := right_ne_zero_of_smul hw
      obtain ⟨K, hK, hu⟩ := existsUnique_swap hH (term_directed hw (chain_momentum _ _)) hp
        (term_laman hw)
      rw [Finset.sum_eq_single K (fun K' _ hK' => ite_eq_right fun h => hK' (hu K' h))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hK]
  have h2 (K : Finset (Fin (n + 1))) :
      ∑ p : Pairings H n with p.val.card = n + 1,
        (if Joined ((reindex (swapOn K)).move p) then F p else 0) =
          ∑ p : Pairings H n with p.val.card = n + 1 ∧ Joined p, F p := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans ((reindex (swapOn K)).equiv.sum_comp
      fun p => if p.val.card = n + 1 ∧ Joined p then F p else 0)
    change _ = if ((reindex (swapOn K)).move p).val.card = n + 1 ∧
      Joined ((reindex (swapOn K)).move p) then F ((reindex (swapOn K)).move p) else 0
    rw [card_move, show F ((reindex (swapOn K)).move p) = F p from chain_swap b hH K, ite_and]
  calc ∑ p : Pairings H n with p.val.card = n + 1, F p
      = ∑ p : Pairings H n with p.val.card = n + 1,
          ∑ K : Finset (Fin (n + 1)), if Joined ((reindex (swapOn K)).move p) then F p else 0 :=
        Finset.sum_congr rfl fun p hp => h1 p (Finset.mem_filter.mp hp).2
    _ = ∑ K : Finset (Fin (n + 1)), ∑ p : Pairings H n with p.val.card = n + 1 ∧ Joined p, F p :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun K _ => h2 K)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]

variable [Fintype β] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  [LieModule ℂ L V] (e : Module.Basis β ℂ V)

/-- The matrices of the representation `V`. -/
def action (a : α) : Matrix β β ℂ := LinearMap.toMatrix e e (LieModule.toEnd ℂ L V (b a))

end Sums

section Density

variable {H n : ℕ} {α β : Type}

/-- The labels `(x, a, y)` of the words `b_x c^a c^y` and `(i, a, j)` of the words `b_i c^a X^j`. -/
abbrev Triple (α β : Type) : Type := (α × α × α) ⊕ (β × α × β)

/-- The letters of the words `b_x c^a c^y` and `b_i c^a X^j`. -/
def wordLetter : Triple α β → Fin 3 → (α ⊕ β) ⊕ (α ⊕ β)
  | .inl w => ![.inr (.inl w.1), .inl (.inl w.2.1), .inl (.inl w.2.2)]
  | .inr w => ![.inr (.inr w.1), .inl (.inl w.2.1), .inl (.inr w.2.2)]

/-- The words `b_x c^a c^y` and `b_i c^a X^j`. -/
def word (H : ℕ) (w : Triple α β) : JetWord ((α ⊕ β) ⊕ (α ⊕ β)) H :=
  jetWord (wordLetter w) fun _ => 0

/-- The labels of the letters in `n+1` such words. -/
def wordLetters (w : Fin (n + 1) → Triple α β) (r : Place H n) :
    (α ⊕ β) ⊕ (α ⊕ β) := wordLetter (w (vertex r)) (kind r)

theorem word_momentum (w : Triple α β) (k : Fin 3) :
    (wordLetter w k).isRight = true ↔ k = 0 := by
  rcases w with w | w <;> fin_cases k <;> simp [wordLetter]

/-- Each word has at most one momentum, also if words without momenta are added. -/
theorem oneMomentum_words {J : Type} {Y : J → JetWord ((α ⊕ β) ⊕ (α ⊕ β)) H}
    (hY : ∀ i r, (Y i).label r ∈ Set.range Sum.inl) :
    ∀ i, OneMomentum _ (Sum.elim (word H) Y i).label
  | .inl w => fun _ _ hi hj => ((word_momentum w _).mp hi).trans ((word_momentum w _).mp hj).symm
  | .inr i => oneMomentum_base _ _ (hY i)

theorem word_degree (hH : 0 < H) (w : Triple α β) :
    (-1 : ℂ) ^ (JetWord.degree (free H α β).odd (word H w) + 0) = (-1) ^ (H + 0) := by
  have h (s : Bool) : (-1 : ℂ) ^ ((if (s ^^ decide (Odd (H + 0 - 1))) = true then 1 else 0) + 1 +
      if s = true then 1 else 0) = (-1) ^ (H + 0) := by
    rw [← Abelian.word_parity hH s]
    cases s <;> cases decide (Odd (H + 0 - 1)) <;> rfl
  have hd : JetWord.degree (free H α β).odd (word H w) = _ :=
    (Finset.card_filter _ _).trans (Fin.sum_univ_three _)
  rw [add_zero, hd]
  rcases w with w | w
  · exact h true
  · exact h false

/-- In a closed loop either all words have matter fields, or none. -/
theorem same_type (hH : 0 < H) {w : Fin (n + 1) → Triple α β} {p : Pairings H n}
    (hp : p.val.card = n + 1) (h : term (free H α β) (wordLetters w) p ≠ 0) :
    (∀ v, (w v).isLeft = true) ∨ ∀ v, (w v).isRight = true := by
  obtain ⟨σ, hσ, hs⟩ :=
    exists_cycle hH (term_directed h fun r => word_momentum _ _) hp (term_laman h)
  have key (v : Fin (n + 1)) (hv : (w v).isRight = true) : (w (σ v)).isRight = true := by
    obtain ⟨k, -, hk⟩ := hσ v
    have hf : (free H α β).pair (wordLetter (w v) 0) (wordLetter (w (σ v)) k) ≠ 0 ∨
        (free H α β).pair (wordLetter (w (σ v)) k) (wordLetter (w v) 0) ≠ 0 := by
      have hl (u : Fin (n + 1)) (k : Fin 3) : wordLetters w (site u k : Place H n) =
          wordLetter (w u) k := by rw [wordLetters, vertex_site, kind_site]
      rw [← hl, ← hl]
      exact hk.imp (term_pairs h) (term_pairs h)
    generalize w v = x at hv hf
    generalize w (σ v) = y at hf ⊢
    rcases x with x | x <;> rcases y with y | y
    · exact absurd hv (by simp)
    · rfl
    · fin_cases k <;> simp [wordLetter] at hf
    · rfl
  by_cases h' : ∃ v, (w v).isRight = true
  · obtain ⟨v, hv⟩ := h'
    refine .inr fun u => ?_
    obtain ⟨i, rfl⟩ := (hs v u).exists_nat_pow_eq
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [pow_succ']
      exact key _ ih
  · push Not at h'
    exact .inl fun v => by simpa using h' v

/-- A sum over tuples with values in two types, if the tuples of mixed type do not contribute. -/
theorem sum_types {A B E : Type*} [Fintype A] [Fintype B] [AddCommMonoid E]
    (F : (Fin (n + 1) → A ⊕ B) → E)
    (h : ∀ w, F w ≠ 0 → (∀ v, (w v).isLeft = true) ∨ ∀ v, (w v).isRight = true) :
    ∑ w, F w = ∑ w : Fin (n + 1) → A, F (.inl ∘ w) + ∑ w : Fin (n + 1) → B, F (.inr ∘ w) := by
  let Φ : (Fin (n + 1) → A) ⊕ (Fin (n + 1) → B) → Fin (n + 1) → A ⊕ B :=
    Sum.elim (Sum.inl ∘ ·) (Sum.inr ∘ ·)
  have hΦ : Function.Injective Φ := by
    rintro (w | w) (w' | w') h'
    · exact congrArg _ (Sum.inl_injective.comp_left h')
    · exact absurd (congrFun h' 0) (by simp [Φ])
    · exact absurd (congrFun h' 0) (by simp [Φ])
    · exact congrArg _ (Sum.inr_injective.comp_left h')
  refine (Fintype.sum_of_injective Φ hΦ (F ∘ Φ) F (fun w hw => ?_) fun _ => rfl).symm.trans
    (Fintype.sum_sum_type _)
  by_contra h0
  refine hw ((h w h0).elim (fun h' => ⟨.inl fun v => (w v).getLeft (h' v), ?_⟩)
    fun h' => ⟨.inr fun v => (w v).getRight (h' v), ?_⟩) <;> funext v <;> simp [Φ]

section Bracket

variable {κ B R : Type} [Ring R] [Algebra ℂ R] {T : ℕ}

/-- Let every nonzero pairing be between a letter of type `β` and a letter which is not of type `β`,
and let every word have at most one letter of type `β`. Then a contributing matching has at most as
many pairs as there are words. If there are as many, each word has a letter of type `β`. -/
theorem pairs_le (G : PairingData κ H T) {β : κ → Prop} {X : B → JetWord κ H}
    (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j))
    (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a')
    {M : B → Prop} (hM : ∀ i a, β ((X i).label a) → M i) (u : Fin (n + 1) → B)
    (p : Matching (JetWord.owner (X ∘ u)))
    (h : G.output (JetWord.labels (X ∘ u)) 1 p (tensorJets (JetWord.jets (X ∘ u))) ≠ 0) :
    p.val.card ≤ n + 1 ∧ (p.val.card = n + 1 → ∀ v, M (u v)) := by
  have hc := card_pairs_le p (fun r => β (JetWord.labels (X ∘ u) r))
    (Finset.univ.filter fun v => M (u v)) (fun f hf => by
      obtain ⟨i, hi, _, _, hb, _⟩ := G.output_ends _ _ p _ β hβ h f hf
      exact ⟨i, hi, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM _ _ hb⟩⟩)
    (PairingData.charge_unique X β hX u)
  have hu := Finset.card_filter_le Finset.univ fun v => M (u v)
  rw [Finset.card_univ, Fintype.card_fin] at hu
  refine ⟨hc.trans hu, fun hp v => (Finset.card_filter_eq_iff (s := Finset.univ)
    (p := fun v => M (u v))).mp ?_ v (Finset.mem_univ v)⟩
  rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- The terms with one loop in the bracket of `n+1` words, without coefficients. -/
def loopPart (G : PairingData κ H T) (x : Fin (n + 1) → JetWord κ H) : In G.odd H :=
  ∑ p : Matching (JetWord.owner x) with p.val.card = n + 1,
    G.realizeClass (JetWord.labels x ∘ freeLabel p)
      (G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)))

/-- If there is at most one loop, the bracket is the sum of its value at `ħ = 0` and the terms with
one loop. -/
theorem wordBracket_loop (G : PairingData κ H T) (hd : 0 < H + T) (x : Fin (n + 1) → JetWord κ H)
    (hx : ∀ p : Matching (JetWord.owner x), G.output (JetWord.labels x) 1 p
      (tensorJets (JetWord.jets x)) ≠ 0 → p.val.card ≤ n + 1) (t : Fin (n + 1) → ℕ)
    (r : Fin (n + 1) → R) (h : R) :
    G.wordBracket hd x t r h = G.wordBracket hd x t r 0 + loopPart G x ⊗ₜ[ℂ]
      (h * collect (JetWord.degree G.odd ∘ x) t r Finset.univ) := by
  rw [G.wordBracket_sum, G.wordBracket_sum, loopPart, Finset.sum_filter, sum_tmul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)) = 0
  · simp only [h0, map_zero, zero_tmul, ite_self, add_zero]
  · have hp := hx p h0
    split_ifs with h1
    · rw [h1, show loops (n + 1) (n + 1) = 1 by unfold loops; omega, pow_one, pow_one, zero_mul,
        tmul_zero, zero_add]
    · rw [show loops (n + 1) p.val.card = 0 by unfold loops; omega, pow_zero, pow_zero, zero_tmul,
        add_zero]

/-- Coefficients which are multiples of one parameter of parity zero. -/
theorem collect_smul (f : Fin n → ℕ) (c : Fin n → ℂ) (r : R) :
    collect f (fun _ => 0) (fun v => c v • r) Finset.univ = (∏ v, c v) • r ^ n := by
  have h : koszulPairs (fun i j => interchange 0 (f j)) (indices (Finset.univ : Finset (Fin n))) =
      1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  have hl (l : List (Fin n)) : (l.map fun v => c v • r).prod = (l.map c).prod • r ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        smul_mul_smul_comm, pow_succ']
  rw [collect, h, one_smul, hl, indices_prod, indices, List.length_ofFn, Finset.card_univ,
    Fintype.card_fin]

/-- Without topological directions only `H+1` words can form a closed loop. -/
theorem loopPart_degree (G : PairingData κ H 0) (hH : 0 < H) (hn : n ≠ H)
    (x : Fin (n + 1) → JetWord κ H) : loopPart G x = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases h0 : G.output (JetWord.labels x) 1 p (tensorJets (JetWord.jets x)) = 0
  · rw [h0, map_zero]
  · refine absurd ?_ hn
    obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
    have h := laman_degree (H := d + 1) (T := 0) _ hH (G.output_support _ p _ h0).1
    rw [(Finset.mem_filter.mp hp).2, add_zero, Nat.add_sub_cancel] at h
    linarith

end Bracket

variable [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V]
  [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- The coefficients of the words `b_x c^a c^y` and `b_i c^a X^j` in the density. -/
def coefficient : Triple α β → ℂ :=
  Sum.elim (fun w => 2⁻¹ * adjoint b w.2.1 w.1 w.2.2) fun w => action b e w.2.1 w.1 w.2.2

theorem density_words : GaugeTheory.density b e 0 = ∑ w : Triple α β,
    coefficient b e w • product (free H α β).odd (wordLetter w) fun _ => 0 := by
  have h1 (w : α × α × α) : product (free H α β).odd (wordLetter (.inl w)) (fun _ => 0) =
      GaugeTheory.antighost w.1 * (GaugeTheory.ghost w.2.1 * GaugeTheory.ghost w.2.2) := by
    change GaugeTheory.antighost w.1 * (GaugeTheory.ghost w.2.1 * (GaugeTheory.ghost w.2.2 * 1)) = _
    rw [mul_one]
  have h2 (w : β × α × β) : product (free H α β).odd (wordLetter (.inr w)) (fun _ => 0) =
      GaugeTheory.antimatter w.1 * (GaugeTheory.ghost w.2.1 * GaugeTheory.matter w.2.2) := by
    change GaugeTheory.antimatter w.1 * (GaugeTheory.ghost w.2.1 * (GaugeTheory.matter w.2.2 * 1)) =
      _
    rw [mul_one]
  rw [GaugeTheory.density, add_zero, Fintype.sum_sum_type]
  simp only [h1, h2, Fintype.sum_prod_type, coefficient, Sum.elim_inl, Sum.elim_inr, adjoint,
    action, LinearMap.toMatrix_apply, LieAlgebra.ad_apply, LieModule.toEnd_apply_apply,
    Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul]

theorem present_words {R : Type} [Ring R] [Algebra ℂ R] (r : R) :
    (free H α β).present (word H) (fun w => coefficient b e w • r) =
      (free H α β).localClass (GaugeTheory.density b e 0) ⊗ₜ[ℂ] r := by
  change ∑ w, (free H α β).wordClass (word H w) ⊗ₜ[ℂ] (coefficient b e w • r) = _
  rw [density_words, map_sum, sum_tmul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [word, jetWord, PairingData.localClass_word, map_smul, tmul_smul, smul_tmul']

variable (H) in
/-- The class of the terms with one loop, from the brackets of `H+1` words `b_x c^a c^y` and
`b_i c^a X^j` with the structure constants of `L` and `V`. -/
def loopClass : In (free H α β).odd H :=
  ∑ w : Fin (H + 1) → Triple α β,
    (∏ v, coefficient b e (w v)) • loopPart (free H α β) (word H ∘ w)

/-- The class of the terms with one loop is the sum over the closed loops of ghosts and of matter
fields in which each letter `0` is paired with a letter `2`. -/
theorem loopClass_eq (hH : 0 < H) : loopClass H b e =
    ∑ p : Pairings H H with p.val.card = H + 1 ∧ Joined p,
      (chain .inl (adjoint b) p + chain .inr (action b e) p) := by
  have h (p : Pairings H H) (hp : p.val.card = H + 1) :
      ∑ w : Fin (H + 1) → Triple α β, (∏ v, coefficient b e (w v)) •
        term (free H α β) (wordLetters w) p =
          (2 : ℂ)⁻¹ ^ (H + 1) • chain .inl (adjoint b) p + chain .inr (action b e) p := by
    rw [sum_types _ fun w hw => same_type hH hp (right_ne_zero_of_smul hw), chain, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_) rfl
    rw [smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    refine (Finset.prod_mul_distrib (f := fun _ => (2 : ℂ)⁻¹)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h' : ∑ p : Pairings H H with p.val.card = H + 1 ∧ Joined p,
      (chain .inr (action b e) p : In (free H α β).odd H) =
        ∑ p : Pairings H H with p.val.card = H + 1, chain .inr (action b e) p := by
    rw [← Finset.filter_filter]
    refine Finset.sum_filter_of_ne fun p _ h0 => ?_
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact matter_joined (right_ne_zero_of_smul hw)
  change ∑ w : Fin (H + 1) → Triple α β, (∏ v, coefficient b e (w v)) •
    ∑ p : Pairings H H with p.val.card = H + 1, term (free H α β) (wordLetters w) p = _
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun p hp => h p (Finset.mem_filter.mp hp).2,
    Finset.sum_add_distrib, ← Finset.smul_sum, sum_ghosts b hH, ← h', smul_smul, ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow, one_smul, ← Finset.sum_add_distrib]

/-- Words without momenta do not contribute to the terms with one loop. -/
theorem sum_loopPart {J : Type} [Fintype J] (Y : J → JetWord ((α ⊕ β) ⊕ (α ⊕ β)) H) (y : J → ℂ)
    (hY : ∀ i r, (Y i).label r ∈ Set.range Sum.inl) (n : ℕ) :
    ∑ u : Fin (n + 1) → Triple α β ⊕ J,
      (∏ v, Sum.elim (coefficient b e) y (u v)) •
        loopPart (free H α β) (Sum.elim (word H) Y ∘ u) =
          ∑ w : Fin (n + 1) → Triple α β, (∏ v, coefficient b e (w v)) •
            loopPart (free H α β) (word H ∘ w) := by
  refine (Fintype.sum_of_injective (fun w : Fin (n + 1) → Triple α β => Sum.inl ∘ w)
    (Sum.inl_injective.comp_left) _ _ (fun u hu => ?_) fun w => rfl).symm
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => by_contra fun h0 => hu ?_)
  have h := (pairs_le (M := fun i => i.isLeft = true) (free H α β) cotangent_ends
    (oneMomentum_words hY) (fun i r hi => ?_) u p fun h => h0 (by rw [h, map_zero])).2
      (Finset.mem_filter.mp hp).2
  · exact ⟨fun v => (u v).getLeft (h v), funext fun v => by simp⟩
  · rcases i with i | i
    · rfl
    · obtain ⟨x, hx⟩ := hY i r
      change ((Y i).label r).isRight = true at hi
      rw [← hx] at hi
      exact absurd hi (by simp)

/-- Eta of the words `b_x c^a c^y`, `b_i c^a X^j` and of words without momenta is the sum of its
value at `ħ = 0` and of the terms with one loop, which are of order `H+1`. -/
theorem finiteEta_loop (hH : 0 < H) {J : Type} [Fintype J]
    (Y : J → JetWord ((α ⊕ β) ⊕ (α ⊕ β)) H) (y : J → ℂ)
    (hY : ∀ i r, (Y i).label r ∈ Set.range Sum.inl) {R : Type} [Ring R] [Algebra ℂ R] (r h : R)
    {m : ℕ} (hm : H + 2 ≤ m) : (free H α β).finiteEta hH h (Sum.elim (word H) Y) (fun _ => 0)
        (fun i => Sum.elim (coefficient b e) y i • r) m =
      (free H α β).finiteEta hH 0 (Sum.elim (word H) Y) (fun _ => 0)
        (fun i => Sum.elim (coefficient b e) y i • r) m +
          ((H + 1).factorial : ℂ)⁻¹ • loopClass H b e ⊗ₜ[ℂ] (h * r ^ (H + 1)) := by
  let X := Sum.elim (word (α := α) (β := β) H) Y
  let c := Sum.elim (coefficient b e) y
  have h1 (k : ℕ) : (free H α β).etaOrder hH h X (fun _ => 0) (fun i => c i • r) k =
      (free H α β).etaOrder hH 0 X (fun _ => 0) (fun i => c i • r) k +
        ((k + 2).factorial : ℂ)⁻¹ • (∑ w : Fin (k + 2) → Triple α β,
          (∏ v, coefficient b e (w v)) • loopPart (free H α β) (word H ∘ w)) ⊗ₜ[ℂ]
            (h * r ^ (k + 2)) := by
    rw [PairingData.etaOrder, PairingData.etaOrder, ← smul_add,
      ← sum_loopPart (H := H) b e Y y hY (k + 1), sum_tmul, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    refine (wordBracket_loop _ hH (X ∘ u) (fun p hp => (pairs_le (M := fun _ => True)
      (free H α β) cotangent_ends (oneMomentum_words hY) (fun _ _ _ => trivial) u p hp).1)
        _ _ h).trans (congrArg _ ?_)
    rw [← smul_tmul', ← tmul_smul, ← mul_smul_comm]
    exact congrArg _ (congrArg _ (collect_smul _ (c ∘ u) r))
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [PairingData.finiteEta, PairingData.finiteEta, Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_eq_single d (fun k _ hk => ?_)
    fun hd => absurd (Finset.mem_range.mpr (by omega)) hd)
  rw [Finset.sum_eq_zero fun w _ => smul_eq_zero_of_right _
    (loopPart_degree _ hH (by omega) _), zero_tmul, smul_zero]

omit [LieModule ℂ L V] in
theorem density_parity (hH : 0 < H) {W : Alg (cotangentOdd H 0 (GaugeTheory.parity α β)) H}
    (hW : W ∈ baseJets H 0 (GaugeTheory.parity α β)) (hp : Homogeneous _ (H + 0) W) :
    Homogeneous _ (H + 0) (GaugeTheory.density b e W) := by
  rw [← GaugeTheory.density_data b e hW hp]
  exact MomentumData.density_parity _ hH

end Density

section DimensionOne

section Detection

variable {ι : Type} (odd : ι → Bool)

/-- The derivatives in two odd fields anticommute. -/
theorem partial_anticommute {H : ℕ} {i j : ι} (hi : odd i = true) (hj : odd j = true)
    (x : Alg odd H) : Operator.partialJet odd i 0 (Operator.partialJet odd j 0 x) +
      Operator.partialJet odd j 0 (Operator.partialJet odd i 0 x) = 0 := by
  have ht {a : ι} (ha : odd a = true) (x : Alg odd H) :
      twist odd 1 (Operator.partialJet odd a 0 x) =
        -Operator.partialJet odd a 0 (twist odd 1 x) := by
    have hs : (-1 : ℂ) ^ (odd a).toNat = -1 := by simp [ha]
    rw [twist_odd odd odd_one, twist_odd odd odd_one, Operator.partialJet, reflect_derivation, hs,
      neg_one_smul]
  have h1 (a : ι) : Operator.partialJet odd a 0 (1 : Alg odd H) = 0 := Poisson.partial_one odd a 0
  induction x using Operator.induction with
  | c z => simp only [partialJet_scalar, map_zero, add_zero]
  | j k p => simp only [partialJet_jet, apply_ite, h1, map_zero, ite_self, add_zero]
  | mul x y hx hy =>
    have h2 : twist odd 1 (twist odd 1 x) = x := by
      rw [twist_odd odd odd_one, twist_odd odd odd_one, reflect_twice]
    simp only [partialJet_mul, map_add, hi, hj, Bool.toNat_true, ht hi, ht hj, h2]
    linear_combination (norm := noncomm_ring) hx * y + x * hy
  | add x y hx hy =>
    simp only [map_add]
    linear_combination (norm := abel) hx + hy

/-- The sum of the coefficients of `∂φ^i φ^j` and `∂φ^j φ^i` in an operator, for fields in one
holomorphic dimension. -/
def pairCoefficient (i j : ι) : Alg odd 1 →ₗ[ℂ] ℂ := (constant odd 1).toLinearMap ∘ₗ
  (Operator.partialJet odd j 0 ∘ₗ Operator.partialJet odd i (0 + Pi.single 0 1) +
    Operator.partialJet odd i 0 ∘ₗ Operator.partialJet odd j (0 + Pi.single 0 1))

theorem pairCoefficient_derivative {i j : ι} (hi : odd i = true) (hj : odd j = true) (a : Fin 1)
    (x : Alg odd 1) : pairCoefficient odd i j ((derivatives odd 1).D a x) = 0 := by
  have h (i j : ι) : Operator.partialJet odd j 0 (Operator.partialJet odd i (0 + Pi.single 0 1)
      ((derivatives odd 1).D 0 x)) = (derivatives odd 1).D 0 (Operator.partialJet odd j 0
        (Operator.partialJet odd i (0 + Pi.single 0 1) x)) +
          Operator.partialJet odd j 0 (Operator.partialJet odd i 0 x) := by
    rw [BetaGamma.partialJet_derivative, map_add, Poisson.partial_derivative]
  rw [Subsingleton.elim a 0]
  change constant odd 1 (Operator.partialJet odd j 0 (Operator.partialJet odd i _ _) +
    Operator.partialJet odd i 0 (Operator.partialJet odd j _ _)) = 0
  rw [h, h, add_add_add_comm, partial_anticommute odd hj hi, add_zero, map_add,
    constant_derivative, constant_derivative, add_zero]

theorem pairCoefficient_jets (i j k l : ι) : pairCoefficient odd i j
    ((derivatives odd 1).D 0 (jet odd k 0) * jet odd l 0) =
      (if k = i ∧ l = j then 1 else 0) + if k = j ∧ l = i then 1 else 0 := by
  have h0 : ¬(0 : Fin 1 → ℕ) = 0 + Pi.single 0 1 := fun h => absurd (congrFun h 0) (by simp)
  have h (i j : ι) : constant odd 1 (Operator.partialJet odd j 0 (Operator.partialJet odd i
      (0 + Pi.single 0 1) ((derivatives odd 1).D 0 (jet odd k 0) * jet odd l 0))) =
        if k = i ∧ l = j then 1 else 0 := by
    simp only [step, zero_add, partialJet_mul, partialJet_jet] at h0 ⊢
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl, h0, partialJet_jet]
  change constant odd 1 (Operator.partialJet odd j 0 (Operator.partialJet odd i _ _) +
    Operator.partialJet odd i 0 (Operator.partialJet odd j _ _)) = _
  rw [map_add, h, h]

/-- An operator `∑ S_pq ∂c^p c^q` in odd fields with a symmetric matrix `S` is a total derivative,
up to a constant, only if `S = 0`. -/
theorem symmetric_class {ν α : Type} [Fintype α] {T : ℕ} (G : PairingData ν 1 T) {c : α → ν}
    (hc : Function.Injective c) (ho : ∀ a, G.odd (c a) = true) {S : α → α → ℂ}
    (hS : ∀ p q, S p q = S q p) (h : ∑ p, ∑ q, S p q • G.localClass
      ((derivatives _ 1).D 0 (jet G.odd (c p) 0) * jet G.odd (c q) 0) = 0) (p q : α) :
    S p q = 0 := by
  let f := pairCoefficient G.odd (c p) (c q)
  simp only [← map_smul, ← map_sum] at h
  have h1 := PairingData.localClass_detect _ f
    (pairCoefficient_derivative _ (ho p) (ho q))
    (by simp [f, pairCoefficient, Poisson.partial_one]) h
  have h2 (k l : α) : f ((derivatives _ 1).D 0 (jet G.odd (c k) 0) * jet G.odd (c l) 0) =
      (if k = p ∧ l = q then 1 else 0) + if k = q ∧ l = p then 1 else 0 := by
    refine (pairCoefficient_jets _ _ _ _ _).trans ?_
    simp only [hc.eq_iff]
  simp only [map_sum, map_smul, h2, smul_eq_mul, mul_add, Finset.sum_add_distrib, ite_and, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hS q p] at h1
  linear_combination (2 : ℂ)⁻¹ * h1

end Detection

/-- What is left of the closed loop through two words. The weight of its graph is `-λ`. -/
theorem rest_loop {ι : Type} (G : PairingData ι 1 0) (c : Fin 2 → ι) :
    rest G BetaGamma.loop c =
      G.localClass ((derivatives G.odd 1).D 0 (jet _ (c 0) 0) * jet _ (c 1) 0) := by
  let g (v : Fin 2) : Place 1 1 := site v 1
  let F {k : ℕ} (f : Fin k → Place 1 1) : In G.odd 1 :=
    G.localClass ((G.fields.letters (c ∘ vertex ∘ f)).realize (Pairing.momentum (vertex ∘ f) 0))
  have hr : rest G BetaGamma.loop c = F (freeLabel BetaGamma.loop) := by
    rw [rest, ite_eq_left ⟨Finset.insert_nonempty _ _, (graph BetaGamma.loop).laman_two rfl, _,
      (BetaGamma.mem_unused_loop _).mpr ⟨0, rfl⟩⟩, BetaGamma.loop_jet,
      show diagonal (1 + 0) (1 + 1) = -1 by simp [diagonal], map_neg, neg_one_smul, neg_neg]
    exact PairingData.realizeClass_apply _ _ _
  have hb : vertex ∘ g = id := funext fun v => vertex_site v 1
  have hm : Pairing.momentum (H := 1) (id : Fin 2 → Fin 2) 0 =
      tensorJets fun v => orders ((![Pi.single 0 1, 0] : Fin 2 → Fin 1 → ℕ) v) := by
    simp [Pairing.momentum, tensorJets, orders, Fin.prod_univ_two]
  rw [hr, freeLabel_unique BetaGamma.loop (fun v u h => site_lt.mpr (.inl h))
    BetaGamma.mem_unused_loop F]
  change G.localClass ((G.fields.letters (c ∘ vertex ∘ g)).realize
    (Pairing.momentum (vertex ∘ g) 0)) = _
  rw [hb, hm, G.realize_product, step, zero_add]
  change G.localClass (jet _ (c 0) (Pi.single 0 1) * (jet _ (c 1) 0 * 1)) = _
  rw [mul_one]

end DimensionOne

section Forms

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Adjoint operators for a nondegenerate form have the same trace. -/
theorem trace_adjoint [FiniteDimensional ℂ M] {B : LinearMap.BilinForm ℂ M} (hB : B.Nondegenerate)
    {P Q : Module.End ℂ M} (h : ∀ v w, B (P v) w = B v (Q w)) :
    LinearMap.trace ℂ M P = LinearMap.trace ℂ M Q := by
  rw [← LinearMap.trace_transpose' (R := ℂ) Q, ← LinearMap.trace_conj' P (B.toDual hB)]
  congr 1
  refine LinearMap.ext fun φ => LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (B.toDual hB).surjective φ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact h v w

theorem ofFn_rev {E : Type*} {n : ℕ} (A : Fin n → E) :
    List.ofFn (A ∘ Fin.rev) = (List.ofFn A).reverse :=
  List.ext_getElem (by simp) fun i h h' => by
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply]
    exact congrArg A (Fin.ext (by simp only [Fin.val_rev]; omega))

/-- The trace of a product of `n` operators which are antisymmetric for a nondegenerate form is
`(-1)^n` times the trace of the product in the opposite order. -/
theorem trace_antisymmetric [FiniteDimensional ℂ M] {B : LinearMap.BilinForm ℂ M}
    (hB : B.Nondegenerate) {n : ℕ} (A : Fin n → Module.End ℂ M)
    (hA : ∀ k v w, B (A k v) w = -B v (A k w)) : LinearMap.trace ℂ M (List.ofFn A).prod =
      (-1) ^ n * LinearMap.trace ℂ M (List.ofFn (A ∘ Fin.rev)).prod := by
  have h (l : List (Module.End ℂ M)) (hl : ∀ a ∈ l, ∀ v w, B (a v) w = -B v (a w)) (v w : M) :
      B (l.prod v) w = B v (((-1 : ℂ) ^ l.length • l.reverse.prod) w) := by
    induction l generalizing v w with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, Module.End.mul_apply, hl a List.mem_cons_self,
        ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]
      simp [pow_succ]
  rw [trace_adjoint hB (h _ fun a ha => ?_), map_smul, List.length_ofFn, ofFn_rev, smul_eq_mul]
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  exact hA k

/-- The symmetrized trace of three operators is a polarization of the trace of the cube. -/
theorem trace_polarize (x y z : Module.End ℂ M) :
    3 * (LinearMap.trace ℂ M (x * y * z) + LinearMap.trace ℂ M (z * y * x)) =
      LinearMap.trace ℂ M ((x + y + z) ^ 3) - LinearMap.trace ℂ M ((x + y) ^ 3) -
        LinearMap.trace ℂ M ((x + z) ^ 3) - LinearMap.trace ℂ M ((y + z) ^ 3) +
          LinearMap.trace ℂ M (x ^ 3) + LinearMap.trace ℂ M (y ^ 3) +
            LinearMap.trace ℂ M (z ^ 3) := by
  have h : (x + y + z) ^ 3 - (x + y) ^ 3 - (x + z) ^ 3 - (y + z) ^ 3 + x ^ 3 + y ^ 3 + z ^ 3 =
      x * y * z + y * z * x + z * x * y + z * y * x + y * x * z + x * z * y := by noncomm_ring
  have h' := congrArg (LinearMap.trace ℂ M) h
  simp only [map_add, map_sub] at h'
  rw [h']
  linear_combination LinearMap.trace_mul_cycle ℂ x y z - LinearMap.trace_mul_cycle ℂ y z x +
    LinearMap.trace_mul_cycle ℂ z y x - LinearMap.trace_mul_cycle ℂ y x z

end Forms

section Parameters

/-- The parameter `ħ r^(H+1)` is not zero in `ℂ[r, ħ]/(r, ħ)^(H+3)`. -/
theorem parameter_ne_zero (H : ℕ) :
    (Parameters.truncated (H + 3)).hbar * Parameters.coupling (H + 3) ^ (H + 1) ≠ 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.X 1) * Ideal.Quotient.mk _ (MvPolynomial.X 0) ^ _ ≠ 0
  rw [← map_pow, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, map_add, Finsupp.degree_single,
    Finsupp.degree_single]
  omega

/-- A vector vanishes if its product with a nonzero parameter vanishes. -/
theorem zero_of_tmul {M R : Type} [AddCommGroup M] [Module ℂ M] [Ring R] [Algebra ℂ R] {x : M}
    {r : R} (hr : r ≠ 0) (h : x ⊗ₜ[ℂ] r = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ r).mp hr)
  have h1 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hf

end Parameters

end HolomorphicGauge

open HolomorphicGauge GaugeTheory

variable {H : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- **Eta of a gauge theory without topological directions.** For any density `W` in the jets of
the ghosts and the matter fields and the density `F = ½ b[c, c] + b[c, X] + W`, eta of `F ⊗ r` is
`(-1)^H [𝒬 W] ⊗ r² + Z ⊗ ħ r^(H+1) / (H+1)!`. The class `Z` does not depend on `W`. -/
theorem holomorphicGauge_eta (hH : 0 < H) {W : Alg (cotangentOdd H 0 (parity α β)) H}
    (hW : W ∈ baseJets H 0 (parity α β)) (hp : Homogeneous _ (H + 0) W) {R : Type} [Ring R]
    [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    ((cotangent H 0 (parity α β)).eta hH (cotangent_compatible _ _ _) P
      ((cotangent H 0 (parity α β)).coupling P (density_parity b e hH hW hp) hr he)).val =
        (-1 : ℂ) ^ (H + 0) • (cotangent H 0 (parity α β)).localClass (charge b e W) ⊗ₜ[ℂ] (r * r) +
          ((H + 1).factorial : ℂ)⁻¹ • loopClass H b e ⊗ₜ[ℂ] (P.hbar * r ^ (H + 1)) := by
  obtain ⟨w, hw⟩ := exists_words _ (adjoin_wordSpan _ (Set.range Sum.inl) hW) hp
  let X := Sum.elim (word (α := α) (β := β) H) w.input
  let c := Sum.elim (coefficient b e) fun i : {i : w.index // 0 < w.len i} => w.coeff i.val
  have h0 : P.ideal ^ max P.bound (H + 2) = ⊥ :=
    P.nil_of_le (le_max_left P.bound (H + 2))
  have h1 (i) : (-1 : ℂ) ^ (JetWord.degree (free H α β).odd (X i) + 0) = (-1) ^ (H + 0) := by
    rcases i with i | i
    · exact word_degree hH i
    · exact (free H α β).degree_input w i
  have h2 : (free H α β).present X (fun i => c i • r) =
      (free H α β).localClass (density b e W) ⊗ₜ[ℂ] r := by
    have hd : density b e W = density b e 0 + W := by rw [density, density, add_zero]
    rw [hd, map_add, add_tmul, ← present_words, ← hw]
    exact (Fintype.sum_sum_type _).trans
      (congrArg₂ (· + ·) rfl ((free H α β).present_input w r))
  have h3 (i) : c i • r ∈ P.ideal := (P.ideal.restrictScalars ℂ).smul_mem _ hr
  have h4 (i) : P.parity (c i • r) = (-1 : ℂ) ^ 0 • c i • r := by
    rw [map_smul, he, pow_zero, one_smul]
  have h5 := (free H α β).eta_classical_limit hH (cotangent_compatible _ _ _) (P.withLoop 0)
    (zero_smul _ _) (density_parity b e hH hW hp) hr he
  have h6 : (free H α β).selfBracket (density b e W) =
      (2 : ℂ) • (free H α β).localClass (charge b e W) := by
    rw [← density_data b e hW hp, MomentumData.selfBracket_density _ hH,
      (data b e hW hp).charge_density (charge_variation b e)]
    rfl
  rw [(free H α β).eta_eq hH (cotangent_compatible _ _ _) (P.withLoop 0) _ X (fun _ => 0)
    (fun i => c i • r) h0 h1 h3 h4 h2, show (P.withLoop 0).hbar = 0 from zero_smul _ _, h6,
    ← smul_tmul', smul_smul, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul] at h5
  rw [(free H α β).eta_eq hH (cotangent_compatible _ _ _) P _ X (fun _ => 0) (fun i => c i • r)
    h0 h1 h3 h4 h2, finiteEta_loop b e hH w.input _ (fun i => w.good i.val) r P.hbar
      (le_max_right _ _), ← h5]

/-- **Gauge theories without topological directions exist if and only if** `𝒬 W` is a total
derivative, up to a constant, and the terms with one loop cancel. -/
theorem holomorphicGauge_iff (hH : 0 < H) {W : Alg (cotangentOdd H 0 (parity α β)) H}
    (hW : W ∈ baseJets H 0 (parity α β)) (hp : Homogeneous _ (H + 0) W) :
    (cotangent H 0 (parity α β)).Consistent (density b e W) ↔
      (cotangent H 0 (parity α β)).localClass (charge b e W) = 0 ∧ loopClass H b e = 0 := by
  refine ⟨fun h => ?_, fun ⟨hQ, hZ⟩ => ⟨hH, cotangent_compatible _ _ _,
    density_parity b e hH hW hp, fun R _ _ P r hr he => Subtype.ext ?_⟩⟩
  · have hQ := gauge_classical b e hW hp h
    have hr := Parameters.coupling_mem (H + 3)
    have h1 := (holomorphicGauge_eta b e hH hW hp _ hr rfl).symm.trans
      (congrArg Subtype.val (h.eta _ hr rfl))
    rw [hQ, zero_tmul, smul_zero, zero_add] at h1
    exact ⟨hQ, zero_of_tmul (parameter_ne_zero H) ((smul_eq_zero.mp h1).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))⟩
  · rw [holomorphicGauge_eta b e hH hW hp, hQ, hZ, zero_tmul, zero_tmul, smul_zero, smul_zero,
      add_zero]
    rfl

end HTProof.Pairing.Examples
end
