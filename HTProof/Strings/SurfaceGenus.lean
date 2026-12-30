module

public import HTProof.Analysis.IndexLoops
public import HTProof.Strings.IndexLines

/-!
# Surfaces from words which are joined in pairs

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. The letters of some words are the points of a
finite set `X`, and the words are the cycles of a permutation `σ`. By a bijection `e : X ≃ V ⊕ V ⊕ K` the letters are
divided into the two ends of the pairs `v : V` and the letters `k : K` which remain. If a strip is glued along each
pair, one obtains surfaces. The cycles of the permutation `boundary e σ`, which maps `x` to `σ` of the partner of `x`,
are their boundary components: the new words, and the closed index lines, on which no letter remains.

* `constant_boundary`: a function is constant along the index lines if and only if for every pair the row index of
  each end is the column index of the other one.
* `euler`: divide the words into groups. If the pairs connect the groups to `c` components, then
  `2 groups + boundary components ≤ words + pairs + 2 c`. The proof is that of
  `IndexLoops.card_loops_add_card_words_le`, which is the case without remaining letters where every word is a group.
* `even_count`: the number of the boundary components, the words and the pairs is even.

So the genus of a connected surface is a natural number (`genus`, `count_eq`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Function Module
open IndexLoops (constant finrank_constant difference difference_apply finrank_le_map_add card_constant)
open scoped Classical

/-! ## Cycles and signs -/

theorem sign_cycleCount {r : ℕ} (π : Perm (Fin r)) : (Perm.sign π : ℤ) = (-1) ^ (r + cycleCount π) := by
  induction r with
  | zero => rw [Subsingleton.elim π 1, cycleCount]; simp
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    rw [Perm.decomposeFin.symm_sign, Units.val_mul, ih e]
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleCount_fixed, ite_eq_left rfl]
      push_cast
      ring
    · rw [cycleCount_succ, ite_eq_right (Fin.succ_ne_zero u)]
      push_cast
      ring

/-- The number of the cycles is the number of the classes of `x ∼ π x`. -/
theorem cycleCount_card {r : ℕ} (π : Perm (Fin r)) :
    cycleCount π = Nat.card (Quot fun x y => y = π x) := by
  have h := card_constant (Y := Fin 2) fun x y => y = π x
  rw [Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at h
  refine Nat.pow_right_injective le_rfl ((Lines.card_fixed 2 π).symm.trans (Eq.trans ?_ h))
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f =>
    ⟨fun h x y hy => by rw [hy, h], fun h x => (h x _ rfl).symm⟩)

namespace Surface

variable {X V K : Type} (e : X ≃ V ⊕ V ⊕ K) (σ : Perm X)

/-! ## The boundary -/

variable (V K) in
/-- Exchange the two ends of every pair. -/
def flip : Perm (V ⊕ V ⊕ K) where
  toFun := Sum.elim (.inr ∘ .inl) (Sum.elim .inl (.inr ∘ .inr))
  invFun := Sum.elim (.inr ∘ .inl) (Sum.elim .inl (.inr ∘ .inr))
  left_inv := by rintro (v | v | k) <;> rfl
  right_inv := by rintro (v | v | k) <;> rfl

/-- The partner of a letter. A letter which remains is its own partner. -/
def partner : Perm X := (e.trans (flip V K)).trans e.symm

/-- The two ends of a pair. -/
def start (v : V) : X := e.symm (.inl v)

/-- The two ends of a pair. -/
def finish (v : V) : X := e.symm (.inr (.inl v))

/-- The letters which remain. -/
def rest (k : K) : X := e.symm (.inr (.inr k))

theorem rest_injective : Injective (rest e) := fun _ _ h => Sum.inr_injective (Sum.inr_injective (e.symm.injective h))

@[simp] theorem partner_start (v : V) : partner e (start e v) = finish e v := by simp [partner, start, finish, flip]

@[simp] theorem partner_finish (v : V) : partner e (finish e v) = start e v := by simp [partner, start, finish, flip]

@[simp] theorem partner_rest (k : K) : partner e (rest e k) = rest e k := by simp [partner, rest, flip]

theorem letter_cases {P : X → Prop} (h₁ : ∀ v, P (start e v)) (h₂ : ∀ v, P (finish e v)) (h₃ : ∀ k, P (rest e k))
    (x : X) : P x := by
  obtain ⟨s, rfl⟩ := e.symm.surjective x
  rcases s with v | v | k
  · exact h₁ v
  · exact h₂ v
  · exact h₃ k

theorem partner_partner (x : X) : partner e (partner e x) = x :=
  letter_cases e (P := fun x => partner e (partner e x) = x) (by simp) (by simp) (by simp) x

theorem start_notMem (v : V) : start e v ∉ Set.range (rest e) := by
  rintro ⟨k, h⟩
  exact Sum.inr_ne_inl (e.symm.injective h)

theorem finish_notMem (v : V) : finish e v ∉ Set.range (rest e) := by
  rintro ⟨k, h⟩
  exact Sum.inr_ne_inl (Sum.inr_injective (e.symm.injective h))

/-- **The boundary of the surface.** An index line which arrives at the partner of `x` leaves it for the next letter of
the word. -/
def boundary : Perm X := (partner e).trans σ

theorem boundary_apply (x : X) : boundary e σ x = σ (partner e x) := rfl

theorem boundary_rest (k : K) : boundary e σ (rest e k) = σ (rest e k) := by rw [boundary_apply, partner_rest]

/-- A function `a` is constant along the index lines if for every pair the value of `a` at one end, the row index, is
the value at the letter after the other end, the column index. -/
theorem constant_boundary {Y : Type*} (a : X → Y) : Lines.Constant (boundary e σ) (rest e) a ↔
    ∀ v, a (start e v) = a (σ (finish e v)) ∧ a (σ (start e v)) = a (finish e v) := by
  constructor
  · intro h v
    have h₁ := h _ (start_notMem e v)
    have h₂ := h _ (finish_notMem e v)
    rw [boundary_apply, partner_start] at h₁
    rw [boundary_apply, partner_finish] at h₂
    exact ⟨h₁.symm, h₂⟩
  · intro h
    refine letter_cases e (P := fun x => x ∉ _ → a (boundary e σ x) = a x) (fun v _ => ?_) (fun v _ => ?_)
      fun k hk => absurd ⟨k, rfl⟩ hk
    · rw [boundary_apply, partner_start, (h v).1]
    · rw [boundary_apply, partner_finish, (h v).2]

/-! ## Euler's relation -/

section Euler

variable [Fintype V]

/-- The functions which change their sign for the partner. -/
def odd : Submodule ℝ (X → ℝ) where
  carrier := {b | ∀ x, b (partner e x) = -b x}
  add_mem' ha hb x := by rw [Pi.add_apply, Pi.add_apply, ha x, hb x]; ring
  zero_mem' x := by simp
  smul_mem' c b hb x := by rw [Pi.smul_apply, Pi.smul_apply, hb x, smul_neg]

theorem finrank_odd : finrank ℝ (odd e) ≤ Fintype.card V := by
  let j : odd e →ₗ[ℝ] (V → ℝ) := (LinearMap.funLeft ℝ ℝ (start e)) ∘ₗ (odd e).subtype
  have h : Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun b hb => Subtype.ext (funext fun x => ?_)
    have h₁ (v : V) : b.1 (start e v) = 0 := congrFun hb v
    refine letter_cases e (P := fun x => b.1 x = 0) h₁ (fun v => ?_) (fun k => ?_) x
    · have h₂ := b.2 (start e v)
      rwa [partner_start, h₁, neg_zero] at h₂
    · have h₂ := b.2 (rest e k)
      rw [partner_rest] at h₂
      linarith
  have h₁ := LinearMap.finrank_le_finrank_of_injective h
  rwa [finrank_fintype_fun_eq_card] at h₁

variable [Fintype X]

/-- The relation on the groups which is given by the pairs. -/
def Joined {B : Type} (g : X → B) (b b' : B) : Prop := ∃ x, b = g x ∧ b' = g (partner e x)

/-- **Euler's relation.** Divide the words into groups, by a map `g` which is constant on the words. If the pairs
connect the groups to `c` components, then `2 groups + boundary components ≤ words + pairs + 2 c`. -/
theorem euler {B : Type} [Finite B] (g : X → B) (hg : ∀ x, g (σ x) = g x) (hs : Surjective g) :
    2 * Nat.card B + Nat.card (Quot fun x y => y = boundary e σ x) ≤
      Nat.card (Quot fun x y => y = σ x) + Fintype.card V + 2 * Nat.card (Quot (Joined e g)) := by
  let μ := partner e
  let F := constant fun x y => y = boundary e σ x
  let W := constant fun x y => y = σ x
  let C := constant fun x y => y = σ x ∨ y = μ x
  have hF {f : X → ℝ} (hf : f ∈ F) (x : X) : f (σ x) = f (μ x) := by
    have h := hf (μ x) _ rfl
    rw [boundary_apply, show partner e (μ x) = x from partner_partner e x] at h
    exact h.symm
  have hW {f : X → ℝ} (hf : f ∈ W) (x : X) : f x = f (σ x) := hf _ _ rfl
  -- the functions which are constant on the components of the words
  have h1 : finrank ℝ F ≤ finrank ℝ (F.map (difference σ)) + finrank ℝ C := by
    refine finrank_le_map_add σ F C fun f hf h x y hxy => ?_
    have h2 (x : X) : f (σ x) = f x := sub_eq_zero.mp (congrFun h x)
    rcases hxy with rfl | rfl
    · exact (h2 x).symm
    · exact (h2 x).symm.trans (hF hf x)
  have h2 : finrank ℝ (W.map (difference μ)) + finrank ℝ C ≤ finrank ℝ W := by
    let D := (difference μ).domRestrict W
    have h3 := LinearMap.finrank_range_add_finrank_ker D
    have h4 : LinearMap.range D = W.map (difference μ) := LinearMap.range_domRestrict _ _
    have h5 : finrank ℝ C ≤ finrank ℝ (LinearMap.ker D) := by
      have h6 (f : C) : f.1 ∈ W := fun x y h => f.2 x y (.inl h)
      let j : C →ₗ[ℝ] LinearMap.ker D := LinearMap.codRestrict _ (LinearMap.codRestrict W C.subtype h6) fun f =>
        LinearMap.mem_ker.mpr (funext fun x => sub_eq_zero.mpr (f.2 x _ (.inr rfl)).symm)
      exact LinearMap.finrank_le_finrank_of_injective (f := j) fun f f' h =>
        Subtype.ext (congrArg (fun h : LinearMap.ker D => h.1.1) h)
    rw [← h3, h4]
    omega
  -- the functions of the groups
  let G : Submodule ℝ (X → ℝ) := LinearMap.range (LinearMap.funLeft ℝ ℝ g)
  have hG : finrank ℝ G = Nat.card B := by
    have := Fintype.ofFinite B
    rw [LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective ℝ ℝ g hs),
      finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have h3 : finrank ℝ G ≤ finrank ℝ (G.map (difference μ)) + Nat.card (Quot (Joined e g)) := by
    have := Fintype.ofFinite B
    let C' := (constant (Joined e g)).map (LinearMap.funLeft ℝ ℝ g)
    have h4 : finrank ℝ C' ≤ Nat.card (Quot (Joined e g)) :=
      (Submodule.finrank_map_le _ _).trans (finrank_constant _).le
    refine (finrank_le_map_add μ G C' fun f hf h => ?_).trans (Nat.add_le_add_left h4 _)
    obtain ⟨u, rfl⟩ := hf
    refine ⟨u, ?_, rfl⟩
    rintro b b' ⟨x, rfl, rfl⟩
    exact (sub_eq_zero.mp (congrFun h x)).symm
  have h4 : finrank ℝ (G.map (difference μ)) ≤ finrank ℝ (W.map (difference μ)) := by
    refine Submodule.finrank_mono (Submodule.map_mono ?_)
    rintro _ ⟨u, rfl⟩ x y rfl
    exact congrArg u (hg x).symm
  -- the differences of the two kinds of functions are orthogonal to each other
  have h5 : F.map (difference σ) ≤ odd e := by
    rintro _ ⟨f, hf, rfl⟩ x
    have h6 := hF hf (μ x)
    rw [show μ (μ x) = x from partner_partner e x] at h6
    rw [difference_apply, difference_apply, h6, hF hf x]
    ring
  have h6 : W.map (difference μ) ≤ odd e := by
    rintro _ ⟨f, -, rfl⟩ x
    rw [difference_apply, difference_apply, show μ (partner e x) = x from partner_partner e x]
    ring
  have h7 : F.map (difference σ) ⊓ W.map (difference μ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun b hb => ?_
    obtain ⟨⟨f, hf, hf'⟩, ⟨w, hw, hw'⟩⟩ := hb
    have h8 : ∑ x, b x * w x = 0 := by
      have h9 : ∑ x, f (σ x) * w (σ x) = ∑ x, f x * w x := Equiv.sum_comp σ fun x => f x * w x
      calc ∑ x, b x * w x = ∑ x, (f (σ x) * w (σ x) - f x * w x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← hf', difference_apply, hW hw x]
            ring
        _ = 0 := by rw [Finset.sum_sub_distrib, h9, sub_self]
    have h9 : ∑ x, b x * w (μ x) = 0 := by
      have h10 : ∑ x, b (μ x) * w (μ x) = ∑ x, b x * w x := Equiv.sum_comp μ fun x => b x * w x
      have h11 : ∑ x, b (μ x) * w (μ x) = -∑ x, b x * w (μ x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h5 ⟨f, hf, hf'⟩ x, neg_mul]
      linarith
    have h10 : ∑ x, b x * b x = 0 := by
      calc ∑ x, b x * b x = ∑ x, (b x * w (μ x) - b x * w x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            conv_lhs => rw [← hw']
            rw [← hw', difference_apply]
            ring
        _ = 0 := by rw [Finset.sum_sub_distrib, h8, h9, sub_zero]
    funext x
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (b x)).mp h10 x
      (Finset.mem_univ x))
  have h8 := Submodule.finrank_sup_add_finrank_inf_eq (F.map (difference σ)) (W.map (difference μ))
  rw [h7, finrank_bot, add_zero] at h8
  have h9 := (Submodule.finrank_mono (sup_le h5 h6)).trans (finrank_odd e)
  have h10 := finrank_constant fun x y => y = boundary e σ x
  have h11 := finrank_constant fun x y => y = σ x
  change finrank ℝ F = _ at h10
  change finrank ℝ W = _ at h11
  omega

end Euler

/-! ## The parity and the genus -/

section Genus

variable {l : ℕ} [Fintype V] [Finite K] (e : Fin l ≃ V ⊕ V ⊕ K) (σ : Perm (Fin l))

/-- The number of the cycles of the partner map. -/
theorem cycleCount_partner : cycleCount (partner e) = Fintype.card V + Nat.card K := by
  have := Fintype.ofFinite K
  rw [cycleCount_card, ← Nat.card_eq_fintype_card, ← Nat.card_sum]
  let f : Fin l → V ⊕ K := fun x => Sum.elim .inl (Sum.elim .inl .inr) (e x)
  have hf (x : Fin l) : f (partner e x) = f x :=
    letter_cases e (P := fun x => f (partner e x) = f x) (fun v => by rw [partner_start]; simp [f, start, finish])
      (fun v => by rw [partner_finish]; simp [f, start, finish]) (fun k => by rw [partner_rest]) x
  refine Nat.card_congr ⟨Quot.lift f fun x y h => by rw [h, hf],
    Sum.elim (fun v => Quot.mk _ (start e v)) (fun k => Quot.mk _ (rest e k)), fun q => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := Quot.exists_rep q
    refine letter_cases e (P := fun x => Sum.elim (fun v => Quot.mk _ (start e v)) (fun k => Quot.mk _ (rest e k))
      (f x) = Quot.mk (fun x y => y = partner e x) x) (fun v => ?_) (fun v => ?_) (fun k => ?_) x
    · simp [f, start]
    · have h : f (finish e v) = .inl v := by simp [f, finish]
      rw [h]
      exact Quot.sound (partner_start e v).symm
    · simp [f, rest]
  · rcases s with v | k <;> simp [f, start, rest]

/-- The number of the boundary components, the words and the pairs is even. -/
theorem even_count : Even (cycleCount (boundary e σ) + cycleCount σ + Fintype.card V) := by
  have := Fintype.ofFinite K
  have hl : l = Fintype.card V + (Fintype.card V + Nat.card K) := by
    have h := Fintype.card_congr e
    rwa [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, ← Nat.card_eq_fintype_card (α := K)] at h
  have h : (Perm.sign (boundary e σ) : ℤ) = Perm.sign (partner e) * Perm.sign σ := by
    rw [boundary, Perm.sign_trans, Units.val_mul, mul_comm]
  rw [sign_cycleCount, sign_cycleCount, sign_cycleCount, cycleCount_partner, ← pow_add] at h
  have h₁ : (-1 : ℤ) ^ (cycleCount (boundary e σ) + cycleCount σ + Fintype.card V) = 1 := by
    have h₂ : (-1 : ℤ) ^ (l + cycleCount (boundary e σ)) * (-1) ^ (l + cycleCount σ + Fintype.card V) =
        (-1) ^ (l + (Fintype.card V + Nat.card K) + (l + cycleCount σ)) *
          (-1) ^ (l + cycleCount σ + Fintype.card V) := by
      rw [h]
    rw [← pow_add, ← pow_add] at h₂
    have h₃ (a b : ℕ) (hab : Even (a + b)) : (-1 : ℤ) ^ a = (-1) ^ b := by
      rcases Nat.even_or_odd a with ha | ha
      · rw [ha.neg_one_pow, ((Nat.even_add.mp hab).mp ha).neg_one_pow]
      · rw [ha.neg_one_pow, (Nat.not_even_iff_odd.mp fun hb => Nat.not_even_iff_odd.mpr ha
          ((Nat.even_add.mp hab).mpr hb)).neg_one_pow]
    rw [h₃ _ (l + cycleCount (boundary e σ) + (l + cycleCount σ + Fintype.card V))
      ⟨l + cycleCount (boundary e σ) + cycleCount σ + Fintype.card V, by ring⟩, h₂]
    exact Even.neg_one_pow ⟨4 * Fintype.card V + 2 * Nat.card K + cycleCount σ, by omega⟩
  by_contra h₂
  rw [(Nat.not_even_iff_odd.mp h₂).neg_one_pow] at h₁
  norm_num at h₁

/-- **The genus** of the surface which the pairs make from `n` groups of words, if it is connected: half of
`words + pairs - boundary components`, the number of the pairs which join two words, minus `n - 1`. -/
def genus (n : ℕ) : ℕ := (cycleCount σ + Fintype.card V - cycleCount (boundary e σ)) / 2 + 1 - n

/-- **The genus of a connected surface.** Let the words be divided into groups which are connected by the pairs. Twice
the number of the groups and of the genus and the number of the boundary components are together the number of the words
and the pairs plus two. -/
theorem count_eq {B : Type} [Finite B] (g : Fin l → B) (hg : ∀ x, g (σ x) = g x) (hs : Surjective g)
    (hc : Nat.card (Quot (Joined e g)) = 1) : 2 * Nat.card B + 2 * genus e σ (Nat.card B) +
      cycleCount (boundary e σ) = cycleCount σ + Fintype.card V + 2 := by
  have h := euler e σ g hg hs
  rw [hc, ← cycleCount_card, ← cycleCount_card] at h
  obtain ⟨k, hk⟩ := even_count e σ
  have h₁ : 0 < Nat.card B := by
    have h₂ : Nonempty (Quot (Joined e g)) := (Nat.card_pos_iff.mp (by omega)).1
    exact Nat.card_pos_iff.mpr ⟨h₂.elim fun q => (Quot.exists_rep q).nonempty, inferInstance⟩
  unfold genus
  omega

end Genus

end Surface

end HTProof.Strings
end
