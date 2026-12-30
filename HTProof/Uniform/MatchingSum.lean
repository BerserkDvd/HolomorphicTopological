module

public import HTProof.Fields.MatchingLoops
public import HTProof.Fields.MatchingPlaces
public import HTProof.Strings.SurfaceGenus
public import HTProof.Uniform.Couplings

/-!
# The sum over the matrix indices for one matching

Layer F, for statement M1 of `SPEC.md`, section 8. Let the letters of the words at the vertices of a graph be
`φ_(a 1), …, φ_(a l)`, and let `σ` map every letter to the next one of its word. A matching `p` of the letters glues
the words to a surface. The remaining letters follow each other along its boundary (`newWords p σ`), and the other
boundary components are the closed index lines (`ClosedLine p σ`).

* `sum_indices`: the sum over all matrix indices. For every pair the row index of each letter has to be the column
  index of the other one. Then every closed line gives the number of the indices of its type as a factor, and what is
  left is the sum over the indices of the remaining letters, in the new words.
* `genus p σ` is the genus of the surface, if each vertex is contracted to a point. By `genus_eq` the powers of `ħ` fit
  together: `ħ^(b₁ + words - vertices) = ħ^(2 genus + new words - 1 + closed lines)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Graph
open Strings.Lines (Typed sizes)
open scoped Classical

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l))

/-- **The new words**: the next remaining letter along the boundary of the surface. -/
def newWords : Perm (Fin (unused p).card) :=
  Lines.next (Surface.boundary (places p) σ) (Surface.rest_injective (places p))

/-- The boundary components without a remaining letter. -/
abbrev ClosedLine := Lines.Closed (Surface.boundary (places p) σ) (Surface.rest_injective (places p))

/-- **The genus** of the surface which is glued along the pairs of the matching. -/
def genus : ℕ := Surface.genus (places p) σ (n + 1)

/-! ## Types of indices -/

variable {ι A I : Type} {q : Types ι A} {a : Fin l → ι}

variable (q a) in
/-- The type of the index of a closed line. -/
def lineType (c : ClosedLine p σ) : A := q.src (a c.1.out)

variable {p σ}

/-- A function has equal values at both ends of all pairs as in the contraction of two matrices if and only if it is
constant along the index lines. -/
theorem constant_iff {Y : Type*} (r : Fin l → Y) :
    Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) r ↔
      ∀ e ∈ p.val, r (ofLex e).1 = r (σ (ofLex e).2) ∧ r (σ (ofLex e).1) = r (ofLex e).2 := by
  rw [Surface.constant_boundary]
  constructor
  · intro h e he
    obtain ⟨v, rfl⟩ := label_surj p e he
    exact h v
  · exact fun h v => h _ (label_mem p v)

variable (h : q.Closed a σ) (ho : ∀ e ∈ p.val, q.src (a (ofLex e).1) = q.tgt (a (ofLex e).2) ∧
  q.tgt (a (ofLex e).1) = q.src (a (ofLex e).2))

include h ho

/-- The type of the index is constant along the lines, if the two letters of every pair have opposite types. -/
theorem constant_types : Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) (q.src ∘ a) :=
  (constant_iff _).mpr fun e he => ⟨((ho e he).1).trans (h _), (h _).symm.trans (ho e he).2⟩

/-- **The new words are closed.** -/
theorem closed_newWords : q.Closed (a ∘ freeLabel p) (newWords p σ) := fun k =>
  (h (freeLabel p k)).trans ((congrArg (fun s => q.src (a s))
    (Surface.boundary_rest (places p) σ k).symm).trans (Lines.apply_next _ _ (constant_types h ho) k))

variable {τ : I → A} [Fintype I]

/-- **M1: the sum over all matrix indices for one matching.** Let the two letters of every pair have opposite types. -/
theorem sum_indices {M : Type*} [AddCommMonoid M] (F : (Fin (unused p).card → Entry q τ) → M) :
    ∑ r : Typed τ (q.src ∘ a), (if ∀ e ∈ p.val, r.1 (ofLex e).1 = r.1 (σ (ofLex e).2) ∧
      r.1 (σ (ofLex e).1) = r.1 (ofLex e).2 then F (entries h r ∘ freeLabel p) else 0) =
        (∏ c : ClosedLine p σ, sizes τ (lineType p σ q a c)) •
          ∑ r : Typed τ (q.src ∘ a ∘ freeLabel p), F (entries (closed_newWords h ho) r) := by
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (Lines.sum_lines (Surface.boundary (places p) σ)
    (Surface.rest_injective (places p)) τ (q.src ∘ a) (constant_types h ho)
      fun r => F (entries (closed_newWords h ho) r))
  by_cases hr : Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) r.1
  · refine (ite_eq_left ((constant_iff r.1).mp hr)).trans (Eq.trans (congrArg F ?_) (ite_eq_left hr).symm)
    funext k
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    exact (congrArg r.1 (Surface.boundary_rest (places p) σ k).symm).trans (Lines.apply_next _ _ hr k)
  · exact (ite_eq_right fun h1 => hr ((constant_iff r.1).mpr h1)).trans (ite_eq_right hr).symm

omit h ho
omit [Fintype I]

/-! ## The genus -/

/-- The vertices of a connected graph are one component. -/
theorem joined_connected (hg : (graph p).Connected) : Nat.card (Quot (Surface.Joined (places p) w)) = 1 := by
  have h₁ {v u : Fin (n + 1)} (h : (graph p).Adj v u) : Surface.Joined (places p) w v u := by
    obtain ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact ⟨Surface.start (places p) d, rfl, by rw [Surface.partner_start]; rfl⟩
    · exact ⟨Surface.finish (places p) d, rfl, by rw [Surface.partner_finish]; rfl⟩
  have h₂ (v u : Fin (n + 1)) : (Quot.mk (Surface.Joined (places p) w) v) = Quot.mk _ u := by
    induction hg v u with
    | refl => rfl
    | tail _ h ih => exact ih.trans (Quot.sound (h₁ h))
  have : Nonempty (Quot (Surface.Joined (places p) w)) := ⟨Quot.mk _ 0⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => by
    obtain ⟨v, rfl⟩ := Quot.exists_rep a
    obtain ⟨u, rfl⟩ := Quot.exists_rep b
    exact h₂ v u⟩, this⟩

/-- **The genus of the surface** of a connected graph, as in `SPEC.md`: twice the genus is the number of the words and
the pairs minus the numbers of the new words, of the closed lines and of `2 (n - 1)` for `n` vertices. -/
theorem genus_count (hσ : ∀ s, w (σ s) = w s) (hw : Function.Surjective w) (hg : (graph p).Connected) :
    2 * n + 2 * genus p σ + cycleCount (newWords p σ) + Fintype.card (ClosedLine p σ) =
      cycleCount σ + p.val.card := by
  have h := Surface.count_eq (places p) σ w hσ hw (joined_connected hg)
  have h1 : cycleCount (Surface.boundary (places p) σ) = cycleCount (newWords p σ) + Fintype.card (ClosedLine p σ) :=
    Lines.cycleCount_eq _ _
  rw [Nat.card_fin, Fintype.card_fin, h1] at h
  change _ + 2 * genus p σ + _ = _ at h
  omega

theorem cycleCount_pos {r : ℕ} (hr : 0 < r) (π : Perm (Fin r)) : 0 < cycleCount π := by
  rw [cycleCount_card]
  have h : Nonempty (Quot fun x y => y = π x) := ⟨Quot.mk _ ⟨0, hr⟩⟩
  exact Nat.card_pos

/-- **The powers of `ħ`.** Let `W v ≥ 1` be the numbers of the words at the vertices. -/
theorem genus_eq {W : Fin (n + 1) → ℕ} (hW : ∀ v, 0 < W v) (hs : cycleCount σ = ∑ v, W v)
    (hσ : ∀ s, w (σ s) = w s) (hw : Function.Surjective w) (hg : (graph p).Connected) (hu : 0 < (unused p).card) :
    loops (n + 1) p.val.card + ∑ v, (W v - 1) =
      2 * genus p σ + (cycleCount (newWords p σ) - 1) + Fintype.card (ClosedLine p σ) := by
  have h1 := genus_count hσ hw hg
  have h2 := edge_bound _ hg
  have h3 := cycleCount_pos hu (newWords p σ)
  have h4 : ∑ v, (W v - 1) + (n + 1) = ∑ v, W v := by
    have h5 : ∑ v, (W v - 1 + 1) = ∑ v, W v := Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hW v)
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h5
  rw [loops]
  omega

end HTProof.Uniform
end
