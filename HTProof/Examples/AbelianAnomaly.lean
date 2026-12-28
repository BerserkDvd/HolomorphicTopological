module

public import HTProof.Examples.Consistency
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Holomorphic abelian gauge theory with matter

Layer D, statement D6 of `SPEC.md`. Let `T = 0` and `H ≥ 1`. An odd gauge field `c` is coupled to
finitely many fields `X^i` of parities `s_i` and charges `q_i` by the density

  `F = ∑ q_i Ψ_i c X^i`   (`Abelian.density`),

where `Ψ_i` is the momentum of `X^i`. The momentum of `c` does not occur in `F`. Over every
parameter algebra

  `η(F ⊗ r) = (∑ (-1)^(s_i) q_i^(H+1)) Z ⊗ ħ r^(H+1)`   (`abelian_eta`),

where the class `Z` depends neither on the charges nor on the parameters. So `F` defines a theory
if the one-loop anomaly cancels,

  `∑ (-1)^(s_i) q_i^(H+1) = 0`   (`abelian`, and `abelian_uniform` for matter of one parity).

The class `Z` is computed in `AbelianExact.lean`. It is not zero, so the condition is also necessary
(`abelian_iff`). With a topological direction there is no condition, because closed loops do not
contribute (`PairingData.treeLevel_of_charge`).

For a background field `c` this is the charge anomaly of Gwilliam–Williams (arXiv:1810.06534,
Proposition 3.9).

These are the actions of the following theories. The twists themselves are not formalized.

* `H = 2` and even matter: the holomorphic twist of four-dimensional `N=1` gauge theory with gauge
  group `U(1)` and chiral multiplets of charges `q_i`. Up to the sign of `c` the action is that of
  Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, section "Twisted SQCD", without
  superpotential. The condition is `∑ q_i³ = 0`. It holds for one hypermultiplet, with charges
  `1, -1` (`abelian_hypermultiplet`, for every even `H`), and for the chiral theory with charges
  `1, 5, -7, -8, 9` (`abelian_chiral`; the first line of Table 1 in Batra–Dobrescu–Spivak,
  hep-ph/0510181). For these charges `∑ q_i` is zero as well, which is the condition of the mixed
  gravitational anomaly on a curved four-manifold. On flat space it is not needed.
* `H = 1`: `βγ` systems (even matter) and `bc` systems (odd matter) coupled to a `U(1)` gauge
  field. The condition is that the sums of `q_i²` for the two kinds of matter are equal.

If every even field has an odd partner of the same charge, the condition holds in every dimension
(`abelian_pairs`). The free theory is a cotangent theory, so it is nondegenerate
(`cotangent_nondegenerate`).

In the proof eta is a sum over matchings of the letters of `n+1` words `Ψ_i c X^i`. The letters `c`
are never paired, and a connected matching joins words with the same matter field
(`Abelian.word_eq`). The terms with one pair vanish, because two letters `c` without derivatives
are left (`Abelian.tree_zero`). In all other terms the graph is a closed loop through `n+1 = H+1`
words (`Abelian.tree_or_loop`), and all letters `Ψ` and `X` are paired. What is left does not
depend on the matter field, except for the sign of a closed loop, which changes when the parities
of `Ψ` and `X` are reversed (`Abelian.loopSign_not`). The weight of the loop is not needed here.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct
open scoped Classical

namespace Abelian

section Signs

theorem prod_mul_self {α : Type*} (s : Finset α) (f : α → ℂ) (h : ∀ i, f i * f i = 1) :
    (∏ i ∈ s, f i) * ∏ i ∈ s, f i = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => h i

theorem sign_mul_self (P : Prop) [Decidable P] :
    (if P then (-1 : ℂ) else 1) * (if P then (-1 : ℂ) else 1) = 1 := by
  split_ifs <;> norm_num

variable {N : ℕ} {α : Type*} [LinearOrder α]

/-- The sign of the inversions of an injective function, as a product of an antisymmetric function
over the pairs `v < u`. -/
theorem prod_above (g : Fin N → α) (hg : Function.Injective g) :
    (∏ v, ∏ u, if v < u ∧ g u < g v then (-1 : ℂ) else 1) =
      ∏ v, ∏ u ∈ Finset.Ioi v, if g u < g v then (-1 : ℂ) else if g v < g u then 1 else 0 := by
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases h : v < u
  · rcases lt_trichotomy (g u) (g v) with h' | h' | h'
    · simp [h, h']
    · exact absurd (hg h') h.ne'
    · simp [h, h', h'.not_gt]
  · simp [h]

/-- A permutation changes the sign of the inversions by its sign. -/
theorem prod_inversions (σ : Equiv.Perm (Fin N)) (b : Fin N → α) (hb : Function.Injective b) :
    (∏ v, ∏ u, if v < u ∧ b (σ u) < b (σ v) then (-1 : ℂ) else 1) *
      (∏ v, ∏ u, if v < u ∧ b u < b v then (-1 : ℂ) else 1) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  have h := σ.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun v u => if b u < b v then (-1 : ℂ) else if b v < b u then 1 else 0) (by
      intro v u
      rcases lt_trichotomy (b u) (b v) with h' | h' | h'
      · simp [h', h'.not_gt]
      · simp [h']
      · simp [h', h'.not_gt])
  have h' := prod_above (b ∘ σ) (hb.comp σ.injective)
  simp only [Function.comp_apply] at h'
  rw [h', h, ← prod_above b hb, mul_assoc,
    prod_mul_self _ _ fun v => prod_mul_self _ _ fun u => sign_mul_self _, mul_one]

/-- For an injective function the number of pairs in decreasing order, among all ordered pairs,
depends only on the number of points. -/
theorem prod_pairs (g : Fin N → α) (hg : Function.Injective g) :
    (∏ v, ∏ u, if g u < g v then (-1 : ℂ) else 1) =
      ∏ v : Fin N, ∏ u : Fin N, if v < u then (-1 : ℂ) else 1 := by
  rw [← triangles Finset.univ (fun v u : Fin N => if g u < g v then (-1 : ℂ) else 1) (by simp)]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun u _ => ?_
  by_cases h : v < u
  · rcases lt_trichotomy (g u) (g v) with h' | h' | h'
    · simp [h, h', h'.not_gt]
    · exact absurd (hg h') h.ne'
    · simp [h, h', h'.not_gt]
  · simp [h]

/-- The mutual inversions of two injective functions with `b (σ v) = a v`. The first two products
are over the pairs of `a v` with a later `b u`, and of `b v` with a later `a u`. -/
theorem prod_mutual (σ : Equiv.Perm (Fin N)) (a b : Fin N → α) (hb : Function.Injective b)
    (hab : ∀ v, b (σ v) = a v) :
    (∏ v, ∏ u, if v ≤ u ∧ b u < a v then (-1 : ℂ) else 1) *
      (∏ v, ∏ u, if v < u ∧ a u < b v then (-1 : ℂ) else 1) *
        (∏ v, if σ v < v then (-1 : ℂ) else 1) = 1 := by
  have ha : Function.Injective a := fun u v h =>
    σ.injective (hb ((hab u).trans (h.trans (hab v).symm)))
  have h (v u : Fin N) : (if v ≤ u ∧ b u < a v then (-1 : ℂ) else 1) *
      (if u < v ∧ a v < b u then (-1 : ℂ) else 1) = (if b u < a v then (-1 : ℂ) else 1) *
        (if u < v then (-1 : ℂ) else 1) *
          if u = σ v then (if σ v < v then (-1 : ℂ) else 1) else 1 := by
    rcases le_or_gt v u with hv | hv
    · by_cases hu : u = σ v
      · subst hu
        simp [hv, hv.not_gt]
      · simp [hv, hv.not_gt, hu]
    · by_cases hu : u = σ v
      · subst hu
        simp [hv, hv.not_ge, hab]
      · rcases lt_or_gt_of_ne fun h' => hu (hb (h'.trans (hab v).symm)) with h' | h'
        · simp [hv, hv.not_ge, hu, h', h'.not_gt]
        · simp [hv, hv.not_ge, hu, h', h'.not_gt]
  have h1 : (∏ v, ∏ u, if b u < a v then (-1 : ℂ) else 1) =
      ∏ v, ∏ u, if a u < a v then (-1 : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Equiv.prod_comp σ]
    simp only [hab]
  rw [Finset.prod_comm (f := fun v u => if v < u ∧ a u < b v then (-1 : ℂ) else 1)]
  simp only [← Finset.prod_mul_distrib, h]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, prod_pairs a ha, Finset.prod_comm,
    prod_mul_self _ _ fun v => prod_mul_self _ _ fun u => sign_mul_self _, one_mul,
    prod_mul_self _ _ fun v => sign_mul_self _]

end Signs

section Letters

variable (H n : ℕ)

/-- `n+1` words with three letters `0`, `1`, `2` without derivatives. -/
def shape : Fin (n + 1) → JetWord (Fin 3) H := fun _ => jetWord id fun _ => 0

/-- The letters of `n+1` words with three letters. -/
abbrev Place : Type := Fin (JetWord.size (shape H n))

variable {H n}

/-- The word of a letter. -/
abbrev vertex : Place H n → Fin (n + 1) := JetWord.owner (shape H n)

/-- The place of a letter in its word. -/
def kind : Place H n → Fin 3 := JetWord.labels (shape H n)

/-- The letter `k` of the word `v`. -/
def site (v : Fin (n + 1)) (k : Fin 3) : Place H n := JetWord.place (shape H n) v k

theorem vertex_site (v : Fin (n + 1)) (k : Fin 3) : vertex (site v k : Place H n) = v :=
  JetWord.owner_place (shape H n) v k

theorem kind_site (v : Fin (n + 1)) (k : Fin 3) : kind (site v k : Place H n) = k :=
  JetWord.labels_place (shape H n) v k

theorem site_eq (r : Place H n) : site (vertex r) (kind r) = r :=
  (JetWord.index (shape H n)).symm_apply_apply r

theorem site_injective {v u : Fin (n + 1)} {k l : Fin 3} (h : (site v k : Place H n) = site u l) :
    v = u ∧ k = l :=
  ⟨by rw [← vertex_site (H := H) v k, h, vertex_site],
    by rw [← kind_site (H := H) v k, h, kind_site]⟩

theorem place_ext {r t : Place H n} (h : vertex r = vertex t) (h' : kind r = kind t) : r = t := by
  rw [← site_eq r, ← site_eq t, h, h']

theorem site_lt {v u : Fin (n + 1)} {k l : Fin 3} :
    (site v k : Place H n) < site u l ↔ v < u ∨ v = u ∧ k < l := by
  refine (JetWord.index (shape H n)).symm.lt_iff_lt.trans (Sigma.Lex.lt_def.trans ?_)
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact .inl h
    · obtain rfl : v = u := h
      exact .inr ⟨rfl, h'⟩
  · rintro (h | ⟨rfl, h'⟩)
    · exact .inl h
    · exact .inr ⟨rfl, h'⟩

theorem prod_place (f : Place H n → ℂ) : ∏ r, f r = ∏ k, ∏ v, f (site v k) := by
  rw [← Fintype.prod_prod_type']
  refine (Fintype.prod_bijective (fun x : Fin 3 × Fin (n + 1) => (site x.2 x.1 : Place H n))
    ⟨fun x y h => ?_, fun r => ⟨(kind r, vertex r), site_eq r⟩⟩ _ _ fun _ => rfl).symm
  exact Prod.ext (site_injective h).2 (site_injective h).1

/-- The sign of moving the letters `k` past the later letters `l` to the order given by `ρ`. -/
def crossings {M : ℕ} (ρ : Place H n → Fin M) (k l : Fin 3) : ℂ :=
  ∏ v, ∏ u, if (v < u ∨ v = u ∧ k < l) ∧ ρ (site u l) < ρ (site v k) then -1 else 1

theorem crossings_mul_self {M : ℕ} (ρ : Place H n → Fin M) (k l : Fin 3) :
    crossings ρ k l * crossings ρ k l = 1 :=
  prod_mul_self _ _ fun _ => prod_mul_self _ _ fun _ => sign_mul_self _

/-- The Koszul sign of a new order of the letters, when the parity of a letter depends only on its
place in the word. -/
theorem signs_eq {M : ℕ} (ρ : Place H n → Fin M) (o : Fin 3 → Bool) :
    signs (oddPlaces o kind) (grouped vertex) (grouped ρ) =
      ∏ k, ∏ l, if o k = true ∧ o l = true then crossings ρ k l else 1 := by
  have hf (r t : Place H n) : (if r < t then Koszul.flip (grouped vertex r t) (grouped ρ r t)
      else 1) = if r < t ∧ ρ t < ρ r then (-1 : ℂ) else 1 := by
    by_cases h : r < t
    · have h1 : grouped vertex r t :=
        (JetWord.monotone_owner (shape H n) h.le).lt_or_eq.imp id fun h' => ⟨h', h⟩
      by_cases h2 : ρ t < ρ r
      · have h3 : ¬grouped ρ r t := by
          rintro (h' | h')
          · exact h2.not_gt h'
          · exact h2.ne' h'.1
        simp [h, h2, Koszul.flip, h1, h3]
      · have h3 : grouped ρ r t := (not_lt.mp h2).lt_or_eq.imp id fun h' => ⟨h', h⟩
        simp [h, h2, Koszul.flip, h1, h3]
    · simp [h]
  simp only [signs, hf, oddPlaces, Finset.prod_filter]
  rw [prod_place]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [prod_place, kind_site, site_lt]
  by_cases h : o k = true
  · simp only [h, true_and, ↓reduceIte, crossings]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · simp [h]

end Letters

section Loop

variable {H n : ℕ} {p : Matching (vertex : Place H n → Fin (n + 1))}

/-- Every pair of the matching joins a letter `0` to a letter `2`. -/
def Joined (p : Matching (vertex : Place H n → Fin (n + 1))) : Prop :=
  ∀ f ∈ p.val, kind (ofLex f).1 = 0 ∧ kind (ofLex f).2 = 2 ∨
    kind (ofLex f).1 = 2 ∧ kind (ofLex f).2 = 0

namespace Joined

variable (hj : Joined p)

include hj

theorem exists_end {k : Fin 3} (hk : k = 0 ∨ k = 2) (f : Edge _) (hf : f ∈ p.val) :
    ∃ r ∈ ends f, kind r = k := by
  rcases hj f hf with h | h <;> rcases hk with rfl | rfl
  · exact ⟨_, by simp [ends], h.1⟩
  · exact ⟨_, by simp [ends], h.2⟩
  · exact ⟨_, by simp [ends], h.2⟩
  · exact ⟨_, by simp [ends], h.1⟩

theorem card_le : p.val.card ≤ n + 1 := by
  have h := card_pairs_le p (fun r => kind r = 0) Finset.univ (fun f hf => by
      obtain ⟨r, hr, hk⟩ := hj.exists_end (.inl rfl) f hf
      exact ⟨r, hr, hk, Finset.mem_univ _⟩)
    fun i j hw hi hj => place_ext hw (hi.trans hj.symm)
  rwa [Finset.card_univ, Fintype.card_fin] at h

variable (hc : p.val.card = n + 1)

include hc

/-- If there are as many pairs as words, all letters `0` and `2` are paired. -/
theorem kind_unused {r : Place H n} (hr : r ∈ unused p) : kind r = 1 := by
  by_contra h1
  have h := card_pairs_le p (fun t => kind t = kind r) (Finset.univ.erase (vertex r))
    (fun f hf => by
      obtain ⟨t, ht, hk⟩ := hj.exists_end (k := kind r) (by omega) f hf
      refine ⟨t, ht, hk, Finset.mem_erase.mpr ⟨fun hw => ?_, Finset.mem_univ _⟩⟩
      rw [place_ext hw hk] at ht
      exact (Finset.mem_filter.mp hr).2 f hf ht)
    fun i j hw hi hj => place_ext hw (hi.trans hj.symm)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  omega

/-- A matching with as many pairs as words is a permutation `σ` of the words: the letter `0` of the
word `v` is paired with the letter `2` of the word `σ v`. -/
theorem exists_perm : ∃ (σ : Equiv.Perm (Fin (n + 1))) (J : Fin (n + 1) ≃ Fin p.val.card), ∀ v,
    label p (J v) = if σ v < v then toLex (site (σ v) 2, site v 0)
      else toLex (site v 0, site (σ v) 2) := by
  have h (v : Fin (n + 1)) : ∃ u j, label p j =
      if u < v then toLex (site u 2, site v 0) else toLex (site v 0, site u 2) := by
    have hu : (site v 0 : Place H n) ∉ unused p := fun h => by
      have := hj.kind_unused hc h
      rw [kind_site] at this
      exact absurd this (by decide)
    simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    push Not at hu
    obtain ⟨f, hf, hv⟩ := hu
    obtain ⟨j, rfl⟩ := label_surj p f hf
    have ho := p.prop.ordered _ hf
    rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
    have he (r t : Place H n) (hr : r = (ofLex (label p j)).1) (ht : t = (ofLex (label p j)).2) :
        label p j = toLex (r, t) := by rw [hr, ht]; rfl
    rcases hj _ hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr := hv.resolve_right fun h => by
        rw [← h, kind_site] at h2
        exact absurd h2 (by decide)
      have ht : site (vertex (ofLex (label p j)).2) 2 = (ofLex (label p j)).2 := by
        rw [← h2, site_eq]
      refine ⟨_, j, (he _ _ hr ht).trans (ite_eq_right fun h => ?_).symm⟩
      rw [← hr, ← ht, site_lt] at ho
      exact ho.elim h.not_gt fun h' => h.ne' h'.1
    · have ht := hv.resolve_left fun h => by
        rw [← h, kind_site] at h1
        exact absurd h1 (by decide)
      have hr : site (vertex (ofLex (label p j)).1) 2 = (ofLex (label p j)).1 := by
        rw [← h1, site_eq]
      refine ⟨_, j, (he _ _ hr ht).trans (ite_eq_left ?_).symm⟩
      rw [← hr, ← ht, site_lt] at ho
      exact ho.resolve_right fun h' => absurd h'.2 (by decide)
  choose σ J hJ using h
  have he (v : Fin (n + 1)) (r : Place H n) :
      r ∈ ends (label p (J v)) ↔ r = site v 0 ∨ r = site (σ v) 2 := by
    rw [hJ]
    split_ifs <;> simp [ends, or_comm]
  have hi : Function.Injective J := fun v u h =>
    ((he u _).mp (h ▸ (he v _).mpr (.inl rfl))).elim (fun h => (site_injective h).1)
      fun h => absurd (site_injective h).2 (by decide)
  have hs : Function.Injective σ := fun v u h => hi <| by
    by_contra hn
    refine Finset.disjoint_left.mp (p.prop.unique _ (label_mem p (J v)) _ (label_mem p (J u))
      ((label p).injective.ne hn)) ((he v _).mpr (.inr rfl)) ((he u _).mpr (.inr ?_))
    rw [h]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hs), Equiv.ofBijective J
    ((Fintype.bijective_iff_injective_and_card J).mpr ⟨hi, by simp [hc]⟩), hJ⟩

end Joined

theorem prod_edges (J : Fin (n + 1) ≃ Fin p.val.card) (g : Edge (JetWord.size (shape H n)) → ℂ) :
    ∏ f ∈ p.val, g f = ∏ v, g (label p (J v)) := by
  rw [J.prod_comp fun j => g (label p j), ← Finset.prod_coe_sort]
  exact ((p.val.orderIsoOfFin rfl).toEquiv.prod_comp fun f => g f.val).symm

variable {σ : Equiv.Perm (Fin (n + 1))} {J : Fin (n + 1) ≃ Fin p.val.card}

variable (p σ) in
/-- The Wick sign of a closed loop, when the letters `0`, `1`, `2` have the parities `a`, odd, `b`.
A pair in the order `2`, `0` has the coefficient `-1` if `a` and `b` are both even. -/
def loopSign (a b : Bool) : ℂ :=
  signs (oddPlaces ![a, true, b] kind) (grouped vertex) (grouped (rankOf p)) *
    ∏ v, if σ v < v then (if a = true ∨ b = true then (1 : ℂ) else -1) else 1

variable (hJ : ∀ v, label p (J v) = if σ v < v then toLex (site (σ v) 2, site v 0)
    else toLex (site v 0, site (σ v) 2))

include hJ

theorem mem_pair (v : Fin (n + 1)) (r : Place H n) :
    r ∈ ends (label p (J v)) ↔ r = site v 0 ∨ r = site (σ v) 2 := by
  rw [hJ]
  split_ifs <;> simp [ends, or_comm]

theorem edge_ends (v : Fin (n + 1)) :
    (graph p).src (J v) = v ∧ (graph p).tgt (J v) = σ v ∨
      (graph p).src (J v) = σ v ∧ (graph p).tgt (J v) = v := by
  change vertex (ofLex (label p (J v))).1 = _ ∧ vertex (ofLex (label p (J v))).2 = _ ∨
    vertex (ofLex (label p (J v))).1 = _ ∧ vertex (ofLex (label p (J v))).2 = _
  rw [hJ]
  split_ifs
  · exact .inr ⟨vertex_site _ _, vertex_site _ _⟩
  · exact .inl ⟨vertex_site _ _, vertex_site _ _⟩

/-- The permutation of a connected matching is one cycle. -/
theorem sign_cycle (hg : (graph p).Connected) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = -(-1) ^ (n + 1) := by
  have hv (v : Fin (n + 1)) : σ v ≠ v := fun h => (graph p).src_ne_tgt (J v) <| by
    rcases edge_ends hJ v with h' | h' <;> rw [h'.1, h'.2, h]
  have hs (u v : Fin (n + 1)) : σ.SameCycle u v := by
    induction hg u v with
    | refl => exact .refl _ _
    | tail _ h ih =>
      obtain ⟨j, hj⟩ := h
      obtain ⟨v, rfl⟩ := J.surjective j
      rcases edge_ends hJ v with h' | h' <;> rw [h'.1, h'.2] at hj <;>
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using ih
  have hc : σ.IsCycle := ⟨0, hv 0, fun v _ => hs 0 v⟩
  have hu : σ.support = Finset.univ := by
    ext v
    simp [hv v]
  rw [hc.sign, hu, Finset.card_univ, Fintype.card_fin]
  simp

theorem rank_zero (v : Fin (n + 1)) : rankOf p (site v 0) = (J v).castSucc :=
  (rank_fibre p _ _).mpr ((mem_pair hJ _ _).mpr (.inl rfl))

theorem rank_two (v : Fin (n + 1)) : rankOf p (site (σ v) 2) = (J v).castSucc :=
  (rank_fibre p _ _).mpr ((mem_pair hJ _ _).mpr (.inr rfl))

theorem rank_one (v : Fin (n + 1)) : rankOf p (site v 1) = Fin.last _ := by
  refine (Fin.eq_castSucc_or_eq_last (rankOf p (site v 1))).resolve_left ?_
  rintro ⟨j, hj⟩
  obtain ⟨u, rfl⟩ := J.surjective j
  rcases (mem_pair hJ _ _).mp ((rank_fibre p _ _).mp hj) with h | h
  · exact absurd (site_injective h).2 (by decide)
  · exact absurd (site_injective h).2 (by decide)

theorem rank_injective : Function.Injective fun v => rankOf p (site v 2) := by
  intro v u h
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨u, rfl⟩ := σ.surjective u
  simp only [rank_two hJ] at h
  rw [J.injective (Fin.castSucc_injective _ h)]

theorem crossings_one (k : Fin 3) : crossings (rankOf p) k 1 = 1 := by
  refine Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun u _ => ite_eq_right fun h => ?_
  rw [rank_one hJ] at h
  exact (Fin.le_last _).not_gt h.2

/-- The letters `1` are moved behind the pairs. -/
theorem crossings_ghost :
    crossings (rankOf p) 1 0 * crossings (rankOf p) 1 2 = (-1) ^ (n + 1) := by
  have h0 (v : Fin (n + 1)) : rankOf p (site v 0) < Fin.last _ := by
    rw [rank_zero hJ]
    exact Fin.castSucc_lt_last _
  have h2 (v : Fin (n + 1)) : rankOf p (site v 2) < Fin.last _ := by
    obtain ⟨u, rfl⟩ := σ.surjective v
    rw [rank_two hJ]
    exact Fin.castSucc_lt_last _
  have h (v u : Fin (n + 1)) : (if (v < u ∨ v = u ∧ (1 : Fin 3) < 0) ∧
      rankOf p (site u 0) < rankOf p (site v 1) then (-1 : ℂ) else 1) *
      (if (v < u ∨ v = u ∧ (1 : Fin 3) < 2) ∧ rankOf p (site u 2) < rankOf p (site v 1)
        then (-1 : ℂ) else 1) = if v = u then -1 else 1 := by
    rw [rank_one hJ]
    rcases lt_trichotomy v u with h | h | h
    · simp [h, h.ne, h0, h2]
    · simp [h, h2]
    · simp [h.not_gt, h.ne']
  simp only [crossings, ← Finset.prod_mul_distrib, h, Finset.prod_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The orders of the letters `0` and of the letters `2` differ by the permutation. -/
theorem crossings_equal (hg : (graph p).Connected) :
    crossings (rankOf p) 0 0 * crossings (rankOf p) 2 2 = -(-1) ^ (n + 1) := by
  have h := prod_inversions σ _ (rank_injective hJ)
  simp only [rank_two hJ, ← rank_zero hJ] at h
  rw [crossings, crossings]
  simp only [lt_self_iff_false, and_false, or_false]
  rw [h, sign_cycle hJ hg]
  push_cast
  rfl

theorem crossings_mutual :
    crossings (rankOf p) 0 2 * crossings (rankOf p) 2 0 * (∏ v, if σ v < v then (-1 : ℂ) else 1) =
      1 := by
  have h := prod_mutual σ (fun v => rankOf p (site v 0)) _ (rank_injective hJ)
    (fun v => (rank_two hJ v).trans (rank_zero hJ v).symm)
  have h1 (v u : Fin (n + 1)) : (v < u ∨ v = u ∧ (0 : Fin 3) < 2) ↔ v ≤ u := by
    rw [le_iff_lt_or_eq]
    simp
  have h2 (v u : Fin (n + 1)) : (v < u ∨ v = u ∧ (2 : Fin 3) < 0) ↔ v < u := by simp
  simpa only [crossings, h1, h2] using h

/-- **The sign of a closed loop** changes when the parities of the letters `0` and `2` are
reversed. -/
theorem loopSign_not (hg : (graph p).Connected) (a b : Bool) :
    loopSign p σ (!a) (!b) = -loopSign p σ a b := by
  let K := crossings (rankOf p)
  have h1 : K 1 0 * K 1 2 = _ := crossings_ghost hJ
  have h2 : K 0 0 * K 2 2 = _ := crossings_equal hJ hg
  have h3 : K 0 2 * K 2 0 * _ = 1 := crossings_mutual hJ
  have hn : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := negOne_sq _
  have hs (a b : Bool) := signs_eq (rankOf p) ![a, true, b]
  have hq := prod_mul_self Finset.univ _ fun v => sign_mul_self (σ v < v)
  have q0 : K 0 0 * K 0 0 = 1 := crossings_mul_self _ _ _
  have q1 : K 1 0 * K 1 0 = 1 := crossings_mul_self _ _ _
  have e1 : loopSign p σ true true = -loopSign p σ false false := by
    rw [loopSign, loopSign, hs, hs]
    simp only [Fin.prod_univ_three, crossings_one hJ, Matrix.cons_val, and_true, and_false, or_self,
      ↓reduceIte, Bool.false_eq_true, mul_one, one_mul, ite_self, Finset.prod_const_one]
    linear_combination K 0 0 * K 2 2 * K 0 2 * K 2 0 * h1 + (-1) ^ (n + 1) * K 0 2 * K 2 0 * h2 -
      K 0 2 * K 2 0 * hn - (∏ v, if σ v < v then (-1 : ℂ) else 1) * h3 + K 0 2 * K 2 0 * hq
  have e2 : loopSign p σ false true = -loopSign p σ true false := by
    rw [loopSign, loopSign, hs, hs]
    simp only [Fin.prod_univ_three, crossings_one hJ, Matrix.cons_val, and_true, and_false, or_true,
      true_or, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul, ite_self, Finset.prod_const_one]
    linear_combination K 0 0 * K 2 2 * K 0 0 * K 1 0 * h1 + (-1) ^ (n + 1) * K 0 0 * K 1 0 * h2 -
      K 0 0 * K 1 0 * hn - K 1 2 * K 2 2 * (K 1 0 * K 1 0 * q0 + q1)
  cases a <;> cases b
  · exact e1
  · exact (neg_eq_iff_eq_neg.mpr e2).symm
  · exact e2
  · exact (neg_eq_iff_eq_neg.mpr e1).symm

end Loop

section Fields

variable {β : Type} {H n : ℕ}

/-- The gauge field `c` is odd, and the matter field `X^i` has the parity `s i`. -/
def parity (s : β → Bool) : Unit ⊕ β → Bool := Sum.elim (fun _ => true) s

/-- The free theory of the fields `c`, `X^i` and their momenta, without topological directions. -/
abbrev free (H : ℕ) (s : β → Bool) : PairingData ((Unit ⊕ β) ⊕ (Unit ⊕ β)) H 0 :=
  cotangent H 0 (parity s)

/-- The gauge field `c`. -/
def gauge (H : ℕ) (s : β → Bool) : Alg (cotangentOdd H 0 (parity s)) H := jet _ (.inl (.inl ())) 0

/-- The matter field `X^i`. -/
def matter (H : ℕ) (s : β → Bool) (i : β) : Alg (cotangentOdd H 0 (parity s)) H :=
  jet _ (.inl (.inr i)) 0

/-- The momentum `Ψ_i` of `X^i`. -/
def momentum (H : ℕ) (s : β → Bool) (i : β) : Alg (cotangentOdd H 0 (parity s)) H :=
  jet _ (.inr (.inr i)) 0

/-- The density `∑ q_i Ψ_i c X^i`. -/
def density [Fintype β] (H : ℕ) (s : β → Bool) (q : β → ℂ) : Alg (cotangentOdd H 0 (parity s)) H :=
  ∑ i, q i • (momentum H s i * gauge H s * matter H s i)

/-- The letters `Ψ_i`, `c`, `X^i`. -/
def letter (i : β) : Fin 3 → (Unit ⊕ β) ⊕ (Unit ⊕ β) :=
  ![.inr (.inr i), .inl (.inl ()), .inl (.inr i)]

/-- The word `Ψ_i c X^i`. -/
def word (H : ℕ) (i : β) : JetWord ((Unit ⊕ β) ⊕ (Unit ⊕ β)) H := jetWord (letter i) fun _ => 0

/-- The labels of the letters in the words `Ψ_i c X^i`, where `i = e v` in the word `v`. -/
def letters (e : Fin (n + 1) → β) (r : Place H n) : (Unit ⊕ β) ⊕ (Unit ⊕ β) :=
  letter (e (vertex r)) (kind r)

variable (s : β → Bool)

theorem letter_odd (i : β) : (fun k => (free H s).odd (letter i k)) =
    ![s i ^^ decide (Odd (H + 0 - 1)), true, s i] := by
  funext k
  fin_cases k <;> rfl

theorem pair_letter {i j : β} {k l : Fin 3}
    (h : (free H s).pair (letter i k) (letter j l) ≠ 0) :
    i = j ∧ (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0) := by
  fin_cases k <;> fin_cases l <;> simp [letter] at h ⊢
  · exact h
  · exact h.1

theorem pair_forward (i : β) : (free H s).pair (letter i 0) (letter i 2) = 1 := ite_eq_left rfl

theorem pair_backward (hH : 0 < H) (i : β) : (free H s).pair (letter i 2) (letter i 0) =
    if (s i ^^ decide (Odd (H + 0 - 1))) = true ∨ s i = true then 1 else -1 := by
  refine (ite_eq_left rfl).trans ?_
  change (-1 : ℂ) ^ (H + 0) * (if s i = true ∧ (s i ^^ decide (Odd (H + 0 - 1))) = true
    then -1 else 1) = _
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [add_zero, Nat.add_sub_cancel]
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.add_one.neg_one_pow]
    cases s i <;> simp [Nat.not_odd_iff_even.mpr hd]
  · rw [hd.add_one.neg_one_pow]
    cases s i <;> simp [hd]

theorem coeff_site (i : β) (v u : Fin (n + 1)) {k l : Fin 3} (h : k ≠ l) :
    (free H s).fields.coeff (letters fun _ => i) (toLex ((site v k : Place H n), site u l)) =
      (free H s).pair (letter i k) (letter i l) := by
  refine (ite_eq_right fun h' => h (site_injective h').2).trans ?_
  change (free H s).pair (letter i (kind (site v k))) (letter i (kind (site u l))) = _
  rw [kind_site, kind_site]

/-- The Wick factor of a closed loop depends on the matter field only by the sign `(-1)^(s i)`. -/
theorem loop_factor (hH : 0 < H) {p : Matching (vertex : Place H n → Fin (n + 1))} (hj : Joined p)
    (hc : p.val.card = n + 1) (hg : (graph p).Connected) :
    ∃ z : ℂ, ∀ i, wickFactor (oddPlaces (free H s).odd (letters fun _ => i))
      ((free H s).fields.coeff (letters fun _ => i)) p = (-1) ^ (s i).toNat * z := by
  obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
  refine ⟨loopSign p σ (decide (Odd (H + 0 - 1))) false, fun i => ?_⟩
  have h1 : ∏ f ∈ p.val, (free H s).fields.coeff (letters fun _ => i) f = ∏ v, if σ v < v then
      (if (s i ^^ decide (Odd (H + 0 - 1))) = true ∨ s i = true then (1 : ℂ) else -1) else 1 := by
    rw [prod_edges J]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hJ, apply_ite ((free H s).fields.coeff _), coeff_site s i _ _ (by decide),
      coeff_site s i _ _ (by decide), pair_backward s hH, pair_forward]
  have h2 : wickFactor (oddPlaces (free H s).odd (letters fun _ => i))
      ((free H s).fields.coeff (letters fun _ => i)) p =
        loopSign p σ (s i ^^ decide (Odd (H + 0 - 1))) (s i) := by
    rw [wickFactor, loopSign, h1, ← letter_odd]
    rfl
  rw [h2]
  cases s i
  · simp
  · rw [Bool.true_xor, ← Bool.not_false, loopSign_not hJ hg]
    simp

section Contributing

variable {s} {e : Fin (n + 1) → β} {p : Matching (vertex : Place H n → Fin (n + 1))}
  {P : Jets (Place H n) H} (h : (free H s).output (letters e) 1 p P ≠ 0)

include h

/-- A contributing matching pairs the letters `Ψ` with the letters `X`. -/
theorem joined : Joined p := fun f hf =>
  (pair_letter s ((free H s).output_pairs _ _ _ _ h f hf)).2

theorem connected (hH : 0 < H) : (graph p).Connected :=
  ((free H s).output_support _ p P h).1.connected hH
    (Finset.card_pos.mpr ((free H s).output_nonempty _ _ _ _ h))

/-- The words of a contributing matching are equal. -/
theorem word_eq (hH : 0 < H) (v u : Fin (n + 1)) : e v = e u := by
  induction connected h hH v u with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨j, hj⟩ := hs
    have hf := (pair_letter s ((free H s).output_pairs _ _ _ _ h _ (label_mem p j))).1
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans hf
    · exact ih.trans hf.symm

/-- A contributing matching is one pair of two words or a closed loop through `H+1` words. -/
theorem tree_or_loop (hH : 0 < H) : n = 1 ∧ p.val.card = 1 ∨ n = H ∧ p.val.card = n + 1 := by
  have hL := ((free H s).output_support _ p P h).1
  have hb := edge_bound _ (connected h hH)
  rcases Nat.lt_or_ge p.val.card (n + 1) with hl | hl
  · exact .inl (laman_tree (graph p) hH (connected h hH) hL (by unfold loops; omega))
  · have hm : p.val.card = n + 1 := le_antisymm (joined h).card_le hl
    have hg := laman_degree _ hH hL
    rw [hm] at hg
    obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
    refine .inr ⟨?_, hm⟩
    simp only [add_zero, Nat.add_sub_cancel] at hg
    linarith

end Contributing

/-- The term of a matching in the bracket of the words `Ψ_i c X^i` with `i = e v`. -/
def value (e : Fin (n + 1) → β) (p : Matching (vertex : Place H n → Fin (n + 1))) :
    In (free H s).odd H :=
  (free H s).realizeClass (letters e ∘ freeLabel p)
    ((free H s).output (letters e) 1 p (tensorJets (JetWord.jets (shape H n))))

variable {s} in
theorem output_ne {e : Fin (n + 1) → β} {p : Matching (vertex : Place H n → Fin (n + 1))}
    (h : value s e p ≠ 0) :
    (free H s).output (letters e) 1 p (tensorJets (JetWord.jets (shape H n))) ≠ 0 :=
  fun h' => h (by rw [value, h', map_zero])

/-- In a closed loop only letters `c` are left. So its value depends on the matter field only by the
sign `(-1)^(s i)`. -/
theorem value_loop (hH : 0 < H) (p : Matching (vertex : Place H n → Fin (n + 1)))
    (hc : p.val.card = n + 1) :
    ∃ Z : In (free H s).odd H, ∀ i, value s (fun _ => i) p = (-1 : ℂ) ^ (s i).toNat • Z := by
  by_cases h : ∃ i, value s (fun _ => i) p ≠ 0
  · obtain ⟨j, h⟩ := h
    have h := output_ne h
    obtain ⟨z, hz⟩ := loop_factor s hH (joined h) hc (connected h hH)
    have hu (i : β) : letters (fun _ => i) ∘ freeLabel p = fun _ => .inl (.inl ()) := by
      funext r
      change letter i (kind (freeLabel p r)) = _
      rw [freeLabel, (joined h).kind_unused hc ((unused p).orderEmbOfFin_mem rfl r)]
      rfl
    refine ⟨z • (free H s).realizeClass (fun _ => .inl (.inl ()))
      (if p.val.Nonempty ∧ (graph p).Laman H 0 ∧ (unused p).Nonempty then
        diagonal (H + 0) (n + 1) • jetClass _ _ (wickJet p 0
          (tensorJets (JetWord.jets (shape H n)))) else 0), fun i => ?_⟩
    rw [value, hu i, PairingData.output, hz i, one_pow, one_smul]
    split_ifs
    · simp only [map_smul, smul_smul]
      congr 1
      ring
    · simp only [map_zero, smul_zero]
  · push Not at h
    exact ⟨0, fun i => by rw [h, smul_zero]⟩

theorem gauge_parity : Homogeneous (cotangentOdd H 0 (parity s)) 1 (gauge H s) :=
  homogeneous_jet _ _ _

theorem matter_parity (i : β) :
    Homogeneous (cotangentOdd H 0 (parity s)) (s i).toNat (matter H s i) := homogeneous_jet _ _ _

theorem momentum_parity (i : β) : Homogeneous (cotangentOdd H 0 (parity s))
    (s i ^^ decide (Odd (H + 0 - 1))).toNat (momentum H s i) := homogeneous_jet _ _ _

/-- The product of two letters `c`, with anything in between, vanishes. -/
theorem gauge_between (x : Alg (cotangentOdd H 0 (parity s)) H) :
    gauge H s * x * gauge H s = 0 := by
  have h : gauge H s * gauge H s = 0 := by
    have h := homogeneous_commute (gauge_parity s (H := H)) (gauge_parity s)
    rw [mul_one, pow_one, neg_one_smul] at h
    linear_combination (norm := module) (2⁻¹ : ℂ) • h
  rw [homogeneous_move (gauge_parity s) x, mul_assoc, h, mul_zero]

/-- The terms with one pair vanish, because they contain two letters `c`. -/
theorem tree_zero (hH : 0 < H) (e : Fin 2 → β) : (free H s).single (word H ∘ e) = 0 := by
  have he : word H ∘ e =
      ![jetWord (letter (e 0)) fun _ => 0, jetWord (letter (e 1)) fun _ => 0] := by
    funext v
    fin_cases v <;> rfl
  rw [he, PairingData.single_words _ hH]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_)
  by_cases h : (free H s).pair (letter (e 0) k) (letter (e 1) l) = 0
  · rw [h, mul_zero, zero_mul, zero_smul]
  · refine smul_eq_zero_of_right _ ((congrArg _ (?_ : _ = (0 : Alg _ H))).trans (map_zero _))
    rw [add_zero, iterD_zero]
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_letter s h
    · change gauge H s * (matter H s (e 0) * 1) * (momentum H s (e 1) * (gauge H s * 1)) = 0
      rw [mul_one, mul_one, ← mul_assoc, mul_assoc (gauge H s), gauge_between]
    · change momentum H s (e 0) * (gauge H s * 1) * (gauge H s * (matter H s (e 1) * 1)) = 0
      rw [mul_assoc, ← mul_assoc (gauge H s * 1), gauge_between, zero_mul, mul_zero]

/-- The matchings with fewer pairs than words do not contribute. -/
theorem sum_tree (hH : 0 < H) (e : Fin (n + 1) → β) {R : Type} [Ring R] [Algebra ℂ R] (f : ℕ → R) :
    ∑ p : Matching (vertex : Place H n → Fin (n + 1)),
      (if p.val.card = n + 1 then 0 else value s e p ⊗ₜ[ℂ] f p.val.card) = 0 := by
  have h0 (p : Matching (vertex : Place H n → Fin (n + 1))) (hp : ¬p.val.card = n + 1)
      (hp' : ¬(n = 1 ∧ p.val.card = 1)) : value s e p ⊗ₜ[ℂ] f p.val.card = 0 := by
    have hv : value s e p = 0 := by_contra fun hv => (tree_or_loop (output_ne hv) hH).elim hp'
      fun h => hp h.2
    rw [hv, zero_tmul]
  by_cases hn : n = 1
  · subst hn
    have ht : ∑ p : Matching (vertex : Place H 1 → Fin 2),
        (if p.val.card = 1 then value s e p else 0) = 0 := by
      have ht := tree_zero s hH e
      rw [PairingData.single, Finset.sum_filter] at ht
      exact ht
    have ht := congrArg (· ⊗ₜ[ℂ] f 1) ht
    simp only [sum_tmul, zero_tmul] at ht
    refine (Finset.sum_congr rfl fun p _ => ?_).trans ht
    by_cases h1 : p.val.card = 1
    · rw [h1, ite_eq_left rfl, ite_eq_right (by decide)]
    · rw [ite_eq_right h1, zero_tmul]
      by_cases h2 : p.val.card = 1 + 1
      · exact ite_eq_left h2
      · exact (ite_eq_right h2).trans (h0 p h2 fun h => h1 h.2)
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h
    · rfl
    · exact h0 p h fun h => hn h.1

/-- The sum over the closed loops through all words `Ψ_i c X^i` with `i = e v`. -/
def loopTerm (e : Fin (n + 1) → β) : In (free H s).odd H :=
  ∑ p : Matching (vertex : Place H n → Fin (n + 1)), if p.val.card = n + 1 then value s e p else 0

/-- Only closed loops contribute to the brackets of the words `Ψ_i c X^i`. -/
theorem bracket_loop (hH : 0 < H) (e : Fin (n + 1) → β) (t : Fin (n + 1) → ℕ) {R : Type} [Ring R]
    [Algebra ℂ R] (r : Fin (n + 1) → R) (h : R) :
    (free H s).wordBracket hH (word H ∘ e) t r h = loopTerm s e ⊗ₜ[ℂ]
      (h * collect (JetWord.degree (free H s).odd ∘ word H ∘ e) t r Finset.univ) := by
  let c := collect (JetWord.degree (free H s).odd ∘ word H ∘ e) t r Finset.univ
  have hs : (free H s).wordBracket hH (word H ∘ e) t r h =
      ∑ p : Matching (vertex : Place H n → Fin (n + 1)),
        value s e p ⊗ₜ[ℂ] (h ^ loops (n + 1) p.val.card * c) :=
    (free H s).wordBracket_sum hH (word H ∘ e) t r h
  rw [hs, loopTerm, sum_tmul, ← add_zero (∑ p, _ ⊗ₜ[ℂ] (h * _)),
    ← sum_tree s hH e fun m => h ^ loops (n + 1) m * c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [hp, show loops (n + 1) (n + 1) = 1 by unfold loops; omega, pow_one, add_zero]
  · rw [zero_tmul, zero_add]

theorem loopTerm_ne (hH : 0 < H) {e : Fin (n + 1) → β} (h : loopTerm (H := H) s e ≠ 0) :
    n = H ∧ ∀ v, e 0 = e v := by
  obtain ⟨p, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hv with hc
  · exact ⟨(tree_or_loop (output_ne hv) hH).elim (fun h => by omega) And.left,
      word_eq (output_ne hv) hH 0⟩
  · exact absurd rfl hv

/-- The closed loops of the matter field `X^i` are `(-1)^(s i)` times a class which does not depend
on `i`. -/
theorem loopTerm_const (hH : 0 < H) (n : ℕ) : ∃ Z : In (free H s).odd H, (n ≠ H → Z = 0) ∧
    ∀ i, loopTerm s (fun _ : Fin (n + 1) => i) = (-1 : ℂ) ^ (s i).toNat • Z := by
  by_cases hn : n = H
  · choose! Z hZ using value_loop (n := n) s hH
    refine ⟨∑ p : Matching (vertex : Place H n → Fin (n + 1)),
      if p.val.card = n + 1 then Z p else 0, fun h => absurd hn h, fun i => ?_⟩
    rw [loopTerm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact hZ p hp i
    · rw [smul_zero]
  · exact ⟨0, fun _ => rfl, fun i => by
      rw [smul_zero]
      exact by_contra fun h => hn (loopTerm_ne s hH h).1⟩

/-- Equal coefficients of degree zero. -/
theorem collect_const {m : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (f : Fin m → ℕ) (x : R) :
    collect f (fun _ => 0) (fun _ => x) Finset.univ = x ^ m := by
  have h : koszulPairs (fun i j => interchange 0 (f j)) (indices Finset.univ) = 1 := by
    rw [indices, pairs_ofFn]
    simp [interchange]
  rw [collect, h, one_smul, List.map_const', List.prod_replicate, indices, List.length_ofFn,
    Finset.card_univ, Fintype.card_fin]

theorem word_parity (hH : 0 < H) (b : Bool) :
    (-1 : ℂ) ^ ((b ^^ decide (Odd (H + 0 - 1))).toNat + 1 + b.toNat) = (-1) ^ (H + 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  rw [add_zero, Nat.add_sub_cancel]
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.add_one.neg_one_pow]
    cases b <;> norm_num [Nat.not_odd_iff_even.mpr hd]
  · rw [hd.add_one.neg_one_pow]
    cases b <;> simp [hd]

theorem word_degree (hH : 0 < H) (i : β) :
    (-1 : ℂ) ^ (JetWord.degree (free H s).odd (word H i) + 0) = (-1) ^ (H + 0) := by
  rw [← word_parity hH (s i), add_zero]
  congr 1
  refine ((Finset.card_filter _ _).trans (Fin.sum_univ_three _)).trans ?_
  change (if (s i ^^ decide (Odd (H + 0 - 1))) = true then 1 else 0) + 1 +
    (if s i = true then 1 else 0) = _
  cases s i <;> cases decide (Odd (H + 0 - 1)) <;> rfl

section Sum

variable [Fintype β]

theorem density_parity (hH : 0 < H) (q : β → ℂ) :
    Homogeneous (cotangentOdd H 0 (parity s)) (H + 0) (density H s q) :=
  Homogeneous.sum _ fun i _ => ((((momentum_parity s i).mul (gauge_parity s)).mul
    (matter_parity s i)).congr (word_parity hH (s i))).smul _

theorem present_word (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R] (r : R) :
    (free H s).present (word H) (fun i => q i • r) =
      (free H s).localClass (density H s q) ⊗ₜ[ℂ] r := by
  change ∑ i, (free H s).wordClass (word H i) ⊗ₜ[ℂ] (q i • r) = _
  rw [density, map_sum, sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : product (cotangentOdd H 0 (parity s)) (letter i) (fun _ => 0) =
      momentum H s i * gauge H s * matter H s i := by
    change momentum H s i * (gauge H s * (matter H s i * 1)) = _
    rw [mul_one, mul_assoc]
  rw [word, jetWord, PairingData.localClass_word, h, map_smul, tmul_smul, smul_tmul']

/-- The sum of the brackets of `n+1` words, with the charges as coefficients. -/
theorem sum_brackets (hH : 0 < H) (n : ℕ) : ∃ Z : In (free H s).odd H, (n ≠ H → Z = 0) ∧
    ∀ (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R] (r h : R),
      ∑ e : Fin (n + 1) → β, (free H s).wordBracket hH (word H ∘ e) (fun _ => 0)
        (fun v => q (e v) • r) h =
          (∑ i, (-1) ^ (s i).toNat * q i ^ (n + 1)) • Z ⊗ₜ[ℂ] (h * r ^ (n + 1)) := by
  obtain ⟨Z, h0, hZ⟩ := loopTerm_const s hH n
  refine ⟨Z, h0, fun q R _ _ r h => ?_⟩
  simp only [bracket_loop]
  rw [← Fintype.sum_of_injective (fun (i : β) (_ : Fin (n + 1)) => i) Function.const_injective
    (fun i => loopTerm s (fun _ : Fin (n + 1) => i) ⊗ₜ[ℂ] (h * (q i • r) ^ (n + 1))) _
    (fun e he => ?_) fun i => by rw [collect_const], Finset.sum_smul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZ, smul_pow, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul, mul_comm]
  · rw [not_not.mp fun h => he ⟨e 0, funext (loopTerm_ne s hH h).2⟩, zero_tmul]

end Sum

end Fields

end Abelian

variable {β : Type} [Fintype β] {H : ℕ}

/-- **The anomaly of abelian gauge theory** without topological directions. For the density
`F = ∑ q_i Ψ_i c X^i` eta of `F ⊗ r` is `∑ (-1)^(s_i) q_i^(H+1)` times `Z ⊗ ħ r^(H+1)`, with a
class `Z` which depends neither on the charges nor on the parameters. -/
theorem abelian_eta (hH : 0 < H) (s : β → Bool) :
    ∃ Z : In (cotangentOdd H 0 (Abelian.parity s)) H, ∀ (q : β → ℂ) {R : Type} [Ring R]
      [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r),
      ((cotangent H 0 (Abelian.parity s)).eta hH (cotangent_compatible H 0 _) P
        ((cotangent H 0 (Abelian.parity s)).coupling P (Abelian.density_parity s hH q) hr he)).val =
          (∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1)) • Z ⊗ₜ[ℂ] (P.hbar * r ^ (H + 1)) := by
  choose Z h0 hZ using Abelian.sum_brackets s hH
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H - 1, by omega⟩
  refine ⟨((d + 2).factorial : ℂ)⁻¹ • Z (d + 1), fun q R _ _ P r hr he => ?_⟩
  rw [(Abelian.free (d + 1) s).eta_eq hH (cotangent_compatible _ _ _) P _ (Abelian.word (d + 1))
    (fun _ => 0) (fun i => q i • r)
    (P.nil_of_le (le_max_left P.bound (d + 3)))
    (Abelian.word_degree s hH) (fun i => (P.ideal.restrictScalars ℂ).smul_mem _ hr)
    (fun i => by rw [map_smul, he, pow_zero, one_smul]) (Abelian.present_word s q r)]
  have h (k : ℕ) : (Abelian.free (d + 1) s).etaOrder hH P.hbar (Abelian.word (d + 1)) (fun _ => 0)
      (fun i => q i • r) k = ((k + 2).factorial : ℂ)⁻¹ •
        (∑ i, (-1) ^ (s i).toNat * q i ^ (k + 2)) • Z (k + 1) ⊗ₜ[ℂ] (P.hbar * r ^ (k + 2)) :=
    congrArg _ (hZ (k + 1) q r P.hbar)
  rw [PairingData.finiteEta, Finset.sum_eq_single d (fun k _ hk => ?_) fun hd => ?_, h, smul_comm,
    smul_tmul']
  · rw [h, h0 _ (by omega), zero_tmul, smul_zero, smul_zero]
  · exact absurd (Finset.mem_range.mpr (by omega)) hd

/-- **Holomorphic abelian gauge theories.** Let `T = 0`, and let `X^i` be fields of parities `s_i`
and charges `q_i`. If `∑ (-1)^(s_i) q_i^(H+1) = 0`, the density `∑ q_i Ψ_i c X^i` defines a
theory. -/
theorem abelian (hH : 0 < H) (s : β → Bool) (q : β → ℂ)
    (hq : ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0) :
    (cotangent H 0 (Abelian.parity s)).Consistent (Abelian.density H s q) := by
  obtain ⟨Z, hZ⟩ := abelian_eta hH s
  refine ⟨hH, cotangent_compatible _ _ _, Abelian.density_parity s hH q, fun R _ _ P r hr he => ?_⟩
  apply Subtype.ext
  rw [hZ, hq, zero_smul]
  rfl

/-- Matter fields of one parity: the condition is `∑ q_i^(H+1) = 0`. -/
theorem abelian_uniform (hH : 0 < H) (b : Bool) (q : β → ℂ) (hq : ∑ i, q i ^ (H + 1) = 0) :
    (cotangent H 0 (Abelian.parity fun _ => b)).Consistent (Abelian.density H (fun _ => b) q) :=
  abelian hH _ q (by rw [← Finset.mul_sum, hq, mul_zero])

/-- **A charged hypermultiplet.** Two fields of the same parity with charges `1` and `-1` define a
theory in every even dimension `H`. -/
theorem abelian_hypermultiplet (hH : 0 < H) (he : Even H) (b : Bool) :
    (cotangent H 0 (Abelian.parity fun _ => b)).Consistent
      (Abelian.density H (fun _ => b) ![1, -1]) :=
  abelian_uniform hH b _ (by simp [Fin.sum_univ_two, he.add_one.neg_one_pow])

/-- **A chiral theory** for `H = 2`: even fields with charges `1, 5, -7, -8, 9`, because
`1 + 125 + 729 = 343 + 512`. -/
theorem abelian_chiral : (cotangent 2 0 (Abelian.parity fun _ => false)).Consistent
    (Abelian.density 2 (fun _ => false) ![1, 5, -7, -8, 9]) :=
  abelian_uniform two_pos false _ (by norm_num [Fin.sum_univ_five])

/-- **Matter in pairs.** Even fields with any charges, each with an odd partner of the same charge,
define a theory in every dimension. -/
theorem abelian_pairs (hH : 0 < H) (q : β → ℂ) :
    (cotangent H 0 (Abelian.parity (Sum.elim (fun _ : β => false) fun _ : β => true))).Consistent
      (Abelian.density H (Sum.elim (fun _ : β => false) fun _ : β => true) (Sum.elim q q)) :=
  abelian hH _ _ (by simp [Fintype.sum_sum_type])

end HTProof.Pairing.Examples
end
