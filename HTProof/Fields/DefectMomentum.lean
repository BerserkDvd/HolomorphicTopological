module

public import HTProof.Fields.DefectCharge
public import HTProof.Fields.PairedFields
public import HTProof.Fields.Cotangent

/-!
# Densities on a defect which are linear in the momenta

Layers F and D, for statement D9 of `SPEC.md`, section 7. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a
density `F`, the defect is `ℂ^h × ℝ^t`, and `d = h+r+t+s`. The defect has fields `Y^α` of any
parities and their momenta `b_α` (`line`). Consider the densities on the defect

  `E = (-1)^(r+s) ∑_α b_α R^α + U`   (`DefectData.density`),

where `R^α` and `U` are polynomials in the jets of the fields `Y` and of the restrictions of the
bulk fields, with their normal derivatives, and do not contain the momenta (`DefectData`). The total
charge `𝒬` (`DefectData.charge`) is the odd derivation which commutes with the derivatives along the
defect, acts on the restrictions of the bulk fields as the vector field of `F`, and has the values
`𝒬 Y^α = R^α` and `𝒬 b_α = 0`.

Suppose that there are two topological directions normal to the defect, or that the fields of the
bulk are of two types which are paired only with each other, no term of `F` has two fields of the
first type, and `E` has none (`TreeCoupled`). Then only graphs with a single edge join the bulk to
the defect in the vector field. If there is a topological direction along the defect, then

  `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x²`   (`DefectData.eta_momentum`),

with the class modulo total derivatives along the defect and constants. Without a topological
direction along the defect, but with `h > 0`, the formula holds in each of two cases: if the `R^α`
lower a height of the fields `Y`, for example if they contain only bulk fields or are zero
(`DefectData.Lowering`), or if the loop parameter is zero (`DefectData.eta_momentum_limit`). The
class is zero if and only if `𝒬 R^α = 0` for all `α` and `𝒬 U` is a total derivative, up to a
constant (`DefectData.class_zero_iff`). The first condition is `𝒬² Y^α = 0`.

In the proof the graphs which join the bulk to the defect give the action of `𝒬` on the bulk fields
(`defectEta_tree`). The theory on the defect gives the classical bracket of `E` with itself. At most
one loop is possible, because every term of `E` has at most one momentum. It vanishes if there is a
topological direction, and there is none if the `R^α` lower a height. The bracket is the action of
`𝒬` on the fields `Y`, up to the sign `(-1)^(h+t)`, which the sign in `E` turns into `(-1)^d`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData
open scoped Classical

variable {ι κ : Type} {h t r s : ℕ}

section Base

variable (G : PairingData ι (h+r) (t+s)) (o : κ → Bool)

/-- The free theory on the defect. Its letters are the restrictions of the bulk fields with their
normal derivatives (`Sum.inl`), the fields `Y^α` with the parities `o α` (`Sum.inr (Sum.inl α)`) and
their momenta `b_α` (`Sum.inr (Sum.inr α)`). Only `Y^α` and `b_α` are paired. -/
abbrev line : PairingData (Label ι (κ ⊕ κ) r) h t := theory G.odd (cotangent h t o) r

/-- The propagator of the fields `Y^α` and their momenta on the defect is graded symmetric. -/
theorem line_compatible : (line G o).fields.Compatible :=
  Intrinsic.compatible G.odd _ (cotangent_compatible h t o) r

/-- The letters of the defect which are not momenta: the restrictions of the bulk fields from `B`,
with their normal derivatives, and the fields `Y^α`. -/
def baseLetters (B : Set ι) : Set (Label ι (κ ⊕ κ) r) :=
  {i | Sum.elim (fun c => c.1 ∈ B) (fun a => a.isLeft = true) i}

/-- The operators on the defect without momenta: the polynomials in the jets of the fields `Y^α` and
of the restrictions of the bulk fields from `B`, with their normal derivatives. -/
def defectBase (B : Set ι) : Subalgebra ℂ (Alg (line G o).odd h) :=
  Algebra.adjoin ℂ {y | ∃ i ∈ baseLetters B, ∃ p, jet (line G o).odd i p = y}

variable {G o} {B : Set ι}

/-- The jets of the letters `c` of the defect which are restrictions of bulk fields from `B` contain
no momenta. -/
theorem defectBase_bulk (c : Jet ι r) (hc : c.1 ∈ B) (p : Fin h → ℕ) :
    jet (line G o).odd (.inl c) p ∈ defectBase G o B :=
  Algebra.subset_adjoin ⟨_, hc, p, rfl⟩

/-- The jets of the fields `Y^α` contain no momenta. -/
theorem defectBase_field (a : κ) (p : Fin h → ℕ) :
    jet (line G o).odd (.inr (.inl a)) p ∈ defectBase G o B :=
  Algebra.subset_adjoin ⟨_, rfl, p, rfl⟩

/-- The operators without momenta for a set `B` of bulk fields are also operators without momenta
for every larger set. -/
theorem defectBase_mono {B' : Set ι} (hB : B ⊆ B') : defectBase G o B ≤ defectBase G o B' := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨i, hi, p, rfl⟩
  refine ⟨i, ?_, p, rfl⟩
  rcases i with c | a
  · exact hB hi
  · exact hi

/-- The operators without momenta are closed under the derivatives along the defect. -/
theorem defectBase_iterD (p : Fin h → ℕ) {x : Alg (line G o).odd h} (hx : x ∈ defectBase G o B) :
    iterD (line G o).odd p x ∈ defectBase G o B := by
  have h1 (c : Fin h) {x : Alg (line G o).odd h} (hx : x ∈ defectBase G o B) :
      (derivatives (line G o).odd h).D c x ∈ defectBase G o B := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, q, rfl⟩ := hx
      rw [step]
      exact Algebra.subset_adjoin ⟨i, hi, _, rfl⟩
    | algebraMap z =>
      rw [derivative_scalar]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivatives.leibniz]
      exact add_mem (mul_mem hx hy') (mul_mem hx' hy)
  induction p using orders_induction with
  | zero => rwa [iterD_zero]
  | step p c ih =>
    rw [iterD_step]
    exact h1 c ih

/-- The operators without momenta are closed under the parity involution and its powers. -/
theorem defectBase_twist (k : ℕ) {x : Alg (line G o).odd h} (hx : x ∈ defectBase G o B) :
    twist (line G o).odd k x ∈ defectBase G o B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, p, rfl⟩ := hx
    rw [twist_homogeneous k (homogeneous_jet _ i p)]
    exact Subalgebra.smul_mem (defectBase G o B) (Algebra.subset_adjoin ⟨i, hi, p, rfl⟩) _
  | algebraMap z =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ z
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The restriction of a polynomial in the jets of the bulk fields from `B` contains no momenta. -/
theorem restrictOp_mem {x : Alg G.odd (h+r)}
    (hx : x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ B, ∃ p, jet G.odd i p = y}) :
    restrictOp G (cotangent h t o) x ∈ defectBase G o B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, p, rfl⟩ := hx
    rw [restrictOp_jet]
    exact defectBase_bulk (i, p ∘ Fin.natAdd h) hi _
  | algebraMap z =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ z
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The derivative of an operator without momenta with respect to a jet of a momentum is zero. -/
theorem partialJet_defectBase (a : κ) (p : Fin h → ℕ) {x : Alg (line G o).odd h}
    (hx : x ∈ defectBase G o B) :
    Operator.partialJet (line G o).odd (.inr (.inr a)) p x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, q, rfl⟩ := hx
    rw [partialJet_jet, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact absurd hi Bool.false_ne_true
  | algebraMap z => exact partialJet_scalar _ _ _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- For `x^α` and `y` without momenta the variational derivative of `∑_α b_α x^α + y` in the
momentum `b_α` is `x^α`. -/
theorem euler_linear [Fintype κ] {x : κ → Alg (line G o).odd h} {y : Alg (line G o).odd h}
    (hx : ∀ a, x a ∈ defectBase G o B) (hy : y ∈ defectBase G o B) (a : κ) :
    Operator.euler (line G o).odd (.inr (.inr a))
      (∑ c, jet (line G o).odd (.inr (.inr c)) 0 * x c + y) = x a := by
  have h1 (c : κ) (p : Fin h → ℕ) : Operator.partialJet (line G o).odd (.inr (.inr a)) p
      (jet (line G o).odd (.inr (.inr c)) 0 * x c) = if c = a ∧ p = 0 then x c else 0 := by
    rw [partialJet_mul, partialJet_defectBase a p (hx c), mul_zero, add_zero, partialJet_jet]
    by_cases hc : c = a
    · by_cases hp : p = 0
      · simp [hc, hp]
      · simp [hc, hp, Ne.symm hp]
    · simp [hc]
  have h2 (p : Fin h → ℕ) : Operator.partialJet (line G o).odd (.inr (.inr a)) p
      (∑ c, jet (line G o).odd (.inr (.inr c)) 0 * x c + y) = if p = 0 then x a else 0 := by
    rw [map_add, map_sum, partialJet_defectBase a p hy, add_zero]
    refine (Finset.sum_congr rfl fun c _ => h1 c p).trans ?_
    by_cases hp : p = 0 <;> simp [hp]
  rw [euler_partial _ _ _ fun p h0 => by rw [h2, ite_eq_right h0], h2, ite_eq_left rfl]

end Base

section Bulk

/-- **The condition for a coupling of the bulk and the defect at tree level**, by graphs with a
single edge (`defectEta_tree`). Either there are two topological directions normal to the defect. Or
there is a type `b` of bulk fields such that only fields of different types are paired, every term
of `F` has at most one field of type `b`, and the fields in `B`, which can occur on the defect, are
not of type `b`. -/
def TreeCoupled (G : PairingData ι (h+r) (t+s)) (F : Alg G.odd (h+r)) (B : Set ι) : Prop :=
  2 ≤ s ∨ ∃ b : ι → Prop, (∀ i j, G.pair i j ≠ 0 → (b i ↔ ¬b j)) ∧
    (F ∈ wordSpan G.odd fun n a => ∀ i j : Fin n, b (a i) → b (a j) → i = j) ∧ ∀ i ∈ B, ¬b i

variable {β : Type} [Fintype β] {q : β → Bool} (M : MomentumData (h+r) (t+s) q)

/-- For a bulk density which is linear in the momenta the momenta are the fields of type `b`. They
must not occur on the defect. -/
theorem treeCoupled_density {B : Set (β ⊕ β)} (hB : B ⊆ Set.range Sum.inl) :
    TreeCoupled (cotangent (h+r) (t+s) q) M.density B := by
  refine .inr ⟨fun i => i.isRight = true, cotangent_ends, M.density_word, fun i hi => ?_⟩
  obtain ⟨a, rfl⟩ := hB hi
  exact Bool.false_ne_true

/-- For a bulk density `∑ b_a Q^a + W` the variation of the field `X^a` is `Q^a`. -/
theorem fieldVariation_density (a : β) :
    (cotangent (h+r) (t+s) q).fieldVariation M.density (.inl a) = M.Q a := by
  rw [fieldVariation, Fintype.sum_sum_type]
  simp only [zero_smul, Finset.sum_const_zero, zero_add, ite_smul, one_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact M.euler_density a

/-- For a bulk density `∑ b_a Q^a + W` the vector field on the operators in the fields `X` is the
charge with `𝒬 X^a = Q^a`. -/
theorem evolution_density (hc : 0 < r+s)
    (hF : Homogeneous (cotangent (h+r) (t+s) q).odd (h+r+(t+s)) M.density)
    {x : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hx : x ∈ baseJets (h+r) (t+s) q) :
    (cotangent (h+r) (t+s) q).evolution ((cotangent (h+r) (t+s) q).fieldVariation M.density)
      ((cotangent (h+r) (t+s) q).fieldVariation_parity (dim_pos hc) hF) x = M.charge x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨a, rfl⟩, p, rfl⟩ := hx
    rw [evolution_jet, M.charge_jet, fieldVariation_density]
  | algebraMap z => rw [evolution_scalar, M.charge_scalar]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [evolution_mul, M.charge_mul, hx, hy]

end Bulk

/-- The data of a density on the defect which is linear in the momenta: characteristics `R^α` and an
operator `U`. They contain the fields `Y^α` and the restrictions of the bulk fields from `B`, but no
momenta. -/
structure DefectData (G : PairingData ι (h+r) (t+s)) (o : κ → Bool) (B : Set ι) where
  R : κ → Alg (line G o).odd h
  U : Alg (line G o).odd h
  baseR : ∀ a, R a ∈ defectBase G o B
  baseU : U ∈ defectBase G o B
  parityR : ∀ a, Homogeneous (line G o).odd ((o a).toNat + 1) (R a)
  parityU : Homogeneous (line G o).odd (h + t) U

namespace DefectData

variable {G : PairingData ι (h+r) (t+s)} {o : κ → Bool} {B : Set ι} (D : DefectData G o B)

section Charge

variable [Fintype ι] {F : Alg G.odd (h+r)} (hc : 0 < r+s)
  (hF : Homogeneous G.odd (h+r+(t+s)) F)

/-- The characteristics of the total charge: those of the bulk density `F` on the restrictions of
the bulk fields, `R^α` on `Y^α` and zero on `b_α`. -/
def characteristic (F : Alg G.odd (h+r)) : Label ι (κ ⊕ κ) r → Alg (line G o).odd h :=
  Sum.elim (fun c => bulkCharacteristic G (cotangent h t o) F (.inl c))
    (Sum.elim D.R fun _ => 0)

include hc hF in
/-- The characteristics have the other parity than the letters. -/
theorem characteristic_parity (i : Label ι (κ ⊕ κ) r) : Homogeneous (line G o).odd
    (((line G o).odd i).toNat + 1) (D.characteristic F i) := by
  rcases i with c | a | a
  · exact bulkCharacteristic_parity G (cotangent h t o) hc hF (.inl c)
  · exact D.parityR a
  · exact Homogeneous.zero

/-- **The total charge** `𝒬` on the operators of the defect: the odd derivation which commutes with
the derivatives along the defect, acts on the restrictions of the bulk fields as the vector field of
the bulk density `F`, and has the values `𝒬 Y^α = R^α` and `𝒬 b_α = 0`. -/
def charge : Alg (line G o).odd h →ₗ[ℂ] Alg (line G o).odd h :=
  (line G o).evolution (D.characteristic F) (D.characteristic_parity hc hF)

/-- The charge of a jet of the restriction of a bulk field: the restriction of the derivatives of
the variation of this field, along the defect and normal to it. -/
theorem charge_bulk (c : Jet ι r) (p : Fin h → ℕ) : D.charge hc hF (jet _ (.inl c) p) =
    restrictOp G (cotangent h t o)
      (iterD G.odd (Fin.append p c.2) (G.fieldVariation F c.1)) :=
  (evolution_jet _ _ _ _ _).trans (restrictOp_iterD G _ p c.2 _).symm

/-- The charge of the restriction of a bulk field, without derivatives, is the restriction of the
variation of this field. -/
theorem charge_letter (i : ι) : D.charge hc hF (jet _ (.inl (i, 0)) 0) =
    restrictOp G (cotangent h t o) (G.fieldVariation F i) := by
  have h0 : (Fin.append 0 0 : Fin (h+r) → ℕ) = 0 := by
    funext a
    induction a using Fin.addCases <;> simp
  rw [charge_bulk, h0, iterD_zero]

/-- The charge of a jet of `Y^α`: the same derivative of `R^α`. -/
theorem charge_field (a : κ) (p : Fin h → ℕ) :
    D.charge hc hF (jet _ (.inr (.inl a)) p) = iterD _ p (D.R a) := evolution_jet _ _ _ _ _

/-- The charge of a jet of the momentum `b_α` is zero. -/
theorem charge_momentum (a : κ) (p : Fin h → ℕ) :
    D.charge hc hF (jet _ (.inr (.inr a)) p) = 0 :=
  (evolution_jet _ _ _ _ _).trans (map_zero _)

/-- The graded Leibniz rule. -/
theorem charge_mul (x y : Alg (line G o).odd h) : D.charge hc hF (x * y) =
    D.charge hc hF x * y + twist _ 1 x * D.charge hc hF y := evolution_mul _ _ _ _ _

/-- The charge of a constant is zero. -/
theorem charge_scalar (z : ℂ) : D.charge hc hF (algebraMap ℂ _ z) = 0 := evolution_scalar _ _ _ _

/-- The charge changes the parity. -/
theorem charge_homogeneous {k : ℕ} {x : Alg (line G o).odd h}
    (hx : Homogeneous (line G o).odd k x) :
    Homogeneous (line G o).odd (k + 1) (D.charge hc hF x) := derivation_homogeneous _ _ _ _ hx

/-- The charge commutes with the derivatives along the defect. -/
theorem charge_iterD (p : Fin h → ℕ) (x : Alg (line G o).odd h) :
    D.charge hc hF (iterD _ p x) = iterD _ p (D.charge hc hF x) := evolution_iterD _ _ _ _ _

/-- The charge of the restriction of a bulk operator is the restriction of its variation. -/
theorem charge_restrict (x : Alg G.odd (h+r)) :
    D.charge hc hF (restrictOp G (cotangent h t o) x) = restrictOp G (cotangent h t o)
      (G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF) x) :=
  evolution_restrict G (cotangent h t o) hc hF (D.characteristic F)
    (D.characteristic_parity hc hF) (fun _ => rfl) x

/-- The charge of an operator without momenta contains no momenta. -/
theorem charge_base {x : Alg (line G o).odd h} (hx : x ∈ defectBase G o B) :
    D.charge hc hF x ∈ defectBase G o Set.univ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, p, rfl⟩ := hx
    rcases i with c | a | a
    · rw [charge_bulk]
      exact restrictOp_mem (adjoin_jets G.odd _)
    · rw [charge_field]
      exact defectBase_iterD p (defectBase_mono (Set.subset_univ B) (D.baseR a))
    · exact absurd hi Bool.false_ne_true
  | algebraMap z =>
    rw [charge_scalar]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [charge_mul]
    have h1 := defectBase_mono (G := G) (o := o) (Set.subset_univ B)
    exact add_mem (mul_mem hx (h1 hy')) (mul_mem (defectBase_twist 1 (h1 hx')) hy)

/-- The class of the total charge of an operator: the charge of the bulk density, and `R^α` times
the variational derivative in `Y^α`. -/
theorem localClass_charge [Fintype κ] (x : Alg (line G o).odd h) :
    (line G o).localClass (D.charge hc hF x) =
      (line G o).localClass (bulkCharge G (cotangent h t o) hc hF x) + ∑ a,
        (line G o).localClass (D.R a * Operator.euler (line G o).odd (.inr (.inl a)) x) := by
  let Q : Label ι (κ ⊕ κ) r → Alg (line G o).odd h :=
    Sum.elim (fun _ => 0) (Sum.elim D.R fun _ => 0)
  have hQ (i : Label ι (κ ⊕ κ) r) :
      Homogeneous (line G o).odd (((line G o).odd i).toNat + 1) (Q i) := by
    rcases i with c | a | a
    · exact Homogeneous.zero
    · exact D.parityR a
    · exact Homogeneous.zero
  have h1 : D.charge hc hF x = bulkCharge G (cotangent h t o) hc hF x +
      (line G o).evolution Q hQ x := by
    induction x using Operator.induction (line G o).odd with
    | c z => rw [charge_scalar, bulkCharge_scalar, evolution_scalar, add_zero]
    | j i p =>
      rw [evolution_jet]
      rcases i with c | a | a
      · rw [charge_bulk, bulkCharge_jet]
        exact ((congrArg _ (map_zero _)).trans (add_zero _)).symm
      · rw [charge_field, bulkCharge_field, zero_add]
        rfl
      · rw [charge_momentum, bulkCharge_field, zero_add]
        exact (map_zero _).symm
    | mul x y hx hy =>
      rw [charge_mul, bulkCharge_mul, evolution_mul, hx, hy, add_mul, mul_add]
      exact add_add_add_comm _ _ _ _
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      exact add_add_add_comm _ _ _ _
  let e : κ ↪ Label ι (κ ⊕ κ) r := ⟨fun a => .inr (.inl a), fun a b hab => by simpa using hab⟩
  rw [h1, map_add, (line G o).localClass_vary_on hQ (Finset.univ.map e) _ x, Finset.sum_map]
  · rfl
  · intro i hi
    rcases i with c | a | a
    · rfl
    · exact absurd (Finset.mem_map_of_mem e (Finset.mem_univ a)) hi
    · rfl

end Charge

section Density

variable [Fintype κ]

/-- **The density on the defect**, `(-1)^(r+s) ∑_α b_α R^α + U`. -/
def density : Alg (line G o).odd h :=
  (-1 : ℂ) ^ (r+s) • ∑ a, jet (line G o).odd (.inr (.inr a)) 0 * D.R a + D.U

/-- The density has the parity of the dimension `h+t` of the defect, if this dimension is
positive. -/
theorem density_parity (hd : 0 < h+t) : Homogeneous (line G o).odd (h + t) D.density := by
  refine Homogeneous.add ((Homogeneous.sum _ fun a _ => ?_).smul _) D.parityU
  refine ((homogeneous_jet _ (.inr (.inr a)) 0).mul (D.parityR a)).congr ?_
  obtain ⟨d, hd'⟩ : ∃ d, h + t = d + 1 := ⟨h + t - 1, by omega⟩
  change (-1 : ℂ) ^ ((o a ^^ decide (Odd (h + t - 1))).toNat + ((o a).toNat + 1)) = _
  rw [hd', Nat.add_sub_cancel, ← add_assoc, pow_succ, pow_succ]
  congr 1
  by_cases h : Odd d
  · rw [h.neg_one_pow]
    cases o a <;> simp [h]
  · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
    cases o a <;> simp [h]

/-- The variational derivative of the density in the momentum `b_α` is `(-1)^(r+s) R^α`. -/
theorem euler_momentum (a : κ) : Operator.euler (line G o).odd (.inr (.inr a)) D.density =
    (-1 : ℂ) ^ (r+s) • D.R a := by
  have h := euler_linear (x := fun a => (-1 : ℂ) ^ (r+s) • D.R a)
    (fun a => Subalgebra.smul_mem _ (D.baseR a) _) D.baseU a
  simp only [mul_smul_comm, ← Finset.smul_sum] at h
  exact h

/-- The classical bracket on the defect of the density with itself is `2 (-1)^(r+s)` times the sum
over `α` of the class of the product of `R^α` with the variational derivative of the density in
`Y^α`. -/
theorem pairedBracket_density (hd : 0 < h+t) :
    (line G o).pairedBracket (Finset.univ.map Function.Embedding.inr) D.density =
      (2 * (-1 : ℂ) ^ (r+s)) • ∑ a, (line G o).localClass
        (D.R a * Operator.euler (line G o).odd (.inr (.inl a)) D.density) := by
  have hs (a c : κ) := (line G o).selfBracket_symm hd (line_compatible G o)
    (D.density_parity hd) (.inr (.inl a)) (.inr (.inr c))
  have hm (a c : κ) : (line G o).pair (.inr (.inr a)) (.inr (.inl c)) •
      (line G o).localClass (Operator.euler (line G o).odd (.inr (.inr a)) D.density *
        Operator.euler (line G o).odd (.inr (.inl c)) D.density) = if a = c then
      (-1 : ℂ) ^ (r+s) • (line G o).localClass
        (D.R a * Operator.euler (line G o).odd (.inr (.inl c)) D.density) else 0 := by
    rw [D.euler_momentum a, smul_mul_assoc, map_smul]
    change (if a = c then (1 : ℂ) else 0) • _ = _
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  have h0 (a c : κ) (x : In (line G o).odd h) :
      (line G o).pair (.inr (.inl a)) (.inr (.inl c)) • x = 0 := zero_smul ℂ x
  have h1 (a c : κ) (x : In (line G o).odd h) :
      (line G o).pair (.inr (.inr a)) (.inr (.inr c)) • x = 0 := zero_smul ℂ x
  rw [pairedBracket, Finset.sum_map]
  simp only [Finset.sum_map, Function.Embedding.inr_apply, Fintype.sum_sum_type, h0, h1,
    Finset.sum_const_zero, zero_add, add_zero, hs, hm, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [← Finset.smul_sum, ← two_smul ℂ, smul_smul]

end Density

section Words

/-- The letter is one of the momenta `b_α` of the defect. -/
def IsMomentum : Label ι (κ ⊕ κ) r → Prop := Sum.elim (fun _ => False) fun a => a.isRight = true

/-- Two paired letters of the defect are a momentum and a letter which is not a momentum. -/
theorem line_ends (i j : Label ι (κ ⊕ κ) r) (hp : (line G o).pair i j ≠ 0) :
    IsMomentum i ↔ ¬IsMomentum j := by
  rcases i with i | i <;> rcases j with j | j
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact cotangent_ends i j hp

/-- The restrictions of the bulk fields and the fields `Y^α` are not momenta. -/
theorem not_isMomentum {i : Label ι (κ ⊕ κ) r} (hi : i ∈ baseLetters B) : ¬IsMomentum i := by
  rcases i with c | a | a
  · exact fun h => h
  · exact Bool.false_ne_true
  · exact absurd hi Bool.false_ne_true

/-- With a topological direction along the defect, words with at most one momentum are at tree
level. -/
theorem treeKind_line (ht : 1 ≤ t) : (line G o).TreeKind fun n a =>
    ∀ i j : Fin n, IsMomentum (a i) → IsMomentum (a j) → i = j :=
  fun _ X hX => (line G o).treeLevel_of_charge X ht IsMomentum line_ends fun r i j => hX r i j

/-- The letters which are lower than `Y^α` for the heights `l`: the restrictions of the bulk fields
and the fields `Y^β` with `l β < l α`. -/
def lowerLetters (l : κ → ℕ) (a : κ) : Set (Label ι (κ ⊕ κ) r) :=
  {i | Sum.elim (fun _ => True) (Sum.elim (fun c => l c < l a) fun _ => False) i}

/-- The characteristics lower a height of the fields of the defect: besides bulk fields `R^α`
contains only fields `Y^β` with `l β < l α`, for some numbers `l`. This is so if the `R^α` contain
only bulk fields, in particular if they are zero. -/
def Lowering : Prop := ∃ l : κ → ℕ, ∀ a, D.R a ∈ Algebra.adjoin ℂ
  {y | ∃ i ∈ lowerLetters l a, ∃ p, jet (line G o).odd i p = y}

/-- The characteristics lower a height if all `R^α` are zero. -/
theorem lowering_zero (h0 : ∀ a, D.R a = 0) : D.Lowering :=
  ⟨fun _ => 0, fun a => by rw [h0 a]; exact zero_mem _⟩

/-- The condition holds if every `R^α` is the restriction of a bulk operator. -/
theorem lowering_restrict {x : κ → Alg G.odd (h+r)}
    (hR : ∀ a, D.R a = restrictOp G (cotangent h t o) (x a)) : D.Lowering := by
  refine ⟨fun _ => 0, fun a => ?_⟩
  rw [hR a]
  induction x a using Operator.induction G.odd with
  | c z =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ z
  | j i p =>
    rw [restrictOp_jet]
    exact Algebra.subset_adjoin ⟨.inl (i, p ∘ Fin.natAdd h), trivial, _, rfl⟩
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- The height of a letter. The field `Y^α` and its momentum have the same height. -/
def height (l : κ → ℕ) : Label ι (κ ⊕ κ) r → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun a => l a + 1) fun a => l a + 1)

/-- In every dimension, words with at most one momentum, which is higher than the other letters,
are at tree level. -/
theorem treeKind_lowering (l : κ → ℕ) : (line G o).TreeKind fun n a =>
    (∀ i j : Fin n, IsMomentum (a i) → IsMomentum (a j) → i = j) ∧
      ∀ i j : Fin n, IsMomentum (a i) → ¬IsMomentum (a j) → height l (a j) < height l (a i) := by
  refine fun _ X hX => (line G o).treeLevel_of_height X IsMomentum line_ends (fun r => (hX r).1)
    (height l) (fun i j hp => ?_) fun r => (hX r).2
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals first
    | exact absurd rfl hp
    | (by_cases hij : i = j
       · rw [hij]
         rfl
       · exact absurd (ite_eq_right hij) hp)

variable [Fintype κ]

/-- Only the fields `Y^α` and their momenta are paired on the defect. -/
theorem paired_fields (e f : Label ι (κ ⊕ κ) r) (hp : (line G o).pair e f ≠ 0) :
    e ∈ Finset.univ.map (Function.Embedding.inr : κ ⊕ κ ↪ Label ι (κ ⊕ κ) r) ∧
      f ∈ Finset.univ.map (Function.Embedding.inr : κ ⊕ κ ↪ Label ι (κ ⊕ κ) r) := by
  rcases e with e | e <;> rcases f with f | f
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact absurd rfl hp
  · exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ e), Finset.mem_map_of_mem _ (Finset.mem_univ f)⟩

/-- The words of the density have at most one momentum, and their bulk fields are from `B`. -/
theorem density_word : D.density ∈ wordSpan (line G o).odd fun n a =>
    (∀ i j : Fin n, IsMomentum (a i) → IsMomentum (a j) → i = j) ∧
      ∀ (i : Fin n) c, a i = .inl c → c.1 ∈ B := by
  have h1 (n : ℕ) (a : Fin n → Label ι (κ ⊕ κ) r) (ha : ∀ i, a i ∈ baseLetters B) (i : Fin n)
      (c : Jet ι r) (hc : a i = .inl c) : c.1 ∈ B := by
    have h := ha i
    rw [hc] at h
    exact h
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)) ?_
  · refine jet_mul_wordSpan _ _ _ (fun n b hb => ⟨?_, ?_⟩) (adjoin_wordSpan _ _ (D.baseR a))
    · have h0 (i : Fin (n + 1))
          (hi : IsMomentum ((Fin.cons (.inr (.inr a)) b : Fin (n + 1) → Label ι (κ ⊕ κ) r) i)) :
          i = 0 := by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact absurd hi (not_isMomentum (hb i))
      exact fun i j hi hj => (h0 i hi).trans (h0 j hj).symm
    · intro i c hc
      induction i using Fin.cases with
      | zero => exact absurd hc (by simp)
      | succ i => exact h1 n b hb i c hc
  · exact wordSpan_mono _ (fun n b hb => ⟨fun i _ hi => absurd hi (not_isMomentum (hb i)),
      h1 n b hb⟩) (adjoin_wordSpan _ _ D.baseU)

/-- The words of the density are at tree level if there is a topological direction along the defect,
or if the characteristics lower a height. -/
theorem density_tree (ht : 1 ≤ t ∨ D.Lowering) : ∃ C, (line G o).TreeKind C ∧
    D.density ∈ wordSpan (line G o).odd C := by
  rcases ht with ht | ⟨l, hl⟩
  · exact ⟨_, treeKind_line ht, wordSpan_mono _ (fun _ _ h => h.1) D.density_word⟩
  · refine ⟨_, treeKind_lowering l, Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun a _ => ?_)) ?_⟩
    · refine jet_mul_wordSpan _ _ _ (fun n b hb => ?_) (adjoin_wordSpan _ _ (hl a))
      have h1 (i : Label ι (κ ⊕ κ) r) (hi : i ∈ lowerLetters l a) :
          ¬IsMomentum i ∧ height l i < l a + 1 := by
        rcases i with c | c | c
        · exact ⟨fun h => h, Nat.succ_pos _⟩
        · exact ⟨Bool.false_ne_true, Nat.succ_lt_succ hi⟩
        · exact hi.elim
      have h0 (i : Fin (n + 1))
          (hi : IsMomentum ((Fin.cons (.inr (.inr a)) b : Fin (n + 1) → Label ι (κ ⊕ κ) r) i)) :
          i = 0 := by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact absurd hi (h1 _ (hb i)).1
      refine ⟨fun i j hi hj => (h0 i hi).trans (h0 j hj).symm, fun i j hi hj => ?_⟩
      rw [h0 i hi]
      induction j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => exact (h1 _ (hb j)).2
    · exact wordSpan_mono _ (fun n b hb => ⟨fun i _ hi => absurd hi (not_isMomentum (hb i)),
        fun i _ hi => absurd hi (not_isMomentum (hb i))⟩) (adjoin_wordSpan _ _ D.baseU)

/-- The density satisfies the hypothesis of `defectEta_tree`. -/
theorem density_charged {F : Alg G.odd (h+r)} (hm : TreeCoupled G F B) :
    2 ≤ s ∨ ∃ b, Charged G (cotangent h t o) F D.density b := by
  refine hm.imp_right fun ⟨b, h1, h2, h3⟩ => ⟨b, h1, h2, ?_⟩
  exact wordSpan_mono _ (fun _ _ h i c hc => h3 _ (h.2 i c hc)) D.density_word

end Words

section Eta

variable [Fintype ι] [Fintype κ] {F : Alg G.odd (h+r)} {R : Type} [Ring R] [Algebra ℂ R]
  (P : Parameters R) {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hd : 0 < h+t)
  (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F) (hG : G.fields.Compatible)
  (hm : TreeCoupled G F B)

include hG hm

/-- If eta of the theory on the defect is the classical bracket, the vector field on the defect is
given by the total charge. -/
theorem defectEta_classical
    (he : ((line G o).eta hd (line_compatible G o) (P.withLoop (loopSign (h+t)))
      ((line G o).coupling (P.withLoop (loopSign (h+t))) (D.density_parity hd) hx hx')).val =
        ((2 : ℂ)⁻¹ * (-1) ^ (h+t)) • (line G o).pairedBracket
          (Finset.univ.map Function.Embedding.inr) D.density ⊗ₜ[ℂ] (x * x)) :
    (defectEta (cotangent_compatible h t o) hd hc (G.coupling P hF hx hx')
      ((line G o).coupling P (D.density_parity hd) hx hx')).val = (-1 : ℂ) ^ (h+r+(t+s)) •
        (line G o).localClass (D.charge hc hF D.density) ⊗ₜ[ℂ] (x * x) := by
  rw [D.pairedBracket_density hd] at he
  refine (defectEta_tree G (cotangent h t o) P hG (cotangent_compatible h t o) hd hc hF
    (D.density_parity hd) (D.density_charged hm) hx hx' hx hx').trans
      ((congrArg _ he).trans ?_)
  rw [D.localClass_charge hc hF, add_tmul, smul_add, ← smul_tmul', smul_smul]
  congr 2
  rw [show h + r + (t + s) = h + t + (r + s) by omega, pow_add (-1 : ℂ) (h + t)]
  ring

/-- **The vector field on the defect for a density which is linear in the momenta.** Let
`TreeCoupled` hold, so that only graphs with a single edge join the bulk to the defect in the vector
field. If there is a topological direction along the defect, or if the characteristics lower a
height, in particular if they are zero, then `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x²`. -/
theorem eta_momentum (ht : 1 ≤ t ∨ D.Lowering) :
    (defectEta (cotangent_compatible h t o) hd hc (G.coupling P hF hx hx')
      ((line G o).coupling P (D.density_parity hd) hx hx')).val = (-1 : ℂ) ^ (h+r+(t+s)) •
        (line G o).localClass (D.charge hc hF D.density) ⊗ₜ[ℂ] (x * x) := by
  obtain ⟨C, hC, hw⟩ := D.density_tree ht
  exact D.defectEta_classical P hx hx' hd hc hF hG hm ((line G o).eta_paired paired_fields hd
    (line_compatible G o) (P.withLoop (loopSign (h+t))) (D.density_parity hd) hx hx' hC hw)

/-- **The vector field for the loop parameter zero.** The formula of `eta_momentum` holds for every
defect of positive dimension. -/
theorem eta_momentum_limit (h0 : P.hbar = 0) :
    (defectEta (cotangent_compatible h t o) hd hc (G.coupling P hF hx hx')
      ((line G o).coupling P (D.density_parity hd) hx hx')).val = (-1 : ℂ) ^ (h+r+(t+s)) •
        (line G o).localClass (D.charge hc hF D.density) ⊗ₜ[ℂ] (x * x) :=
  D.defectEta_classical P hx hx' hd hc hF hG hm ((line G o).eta_paired_limit paired_fields hd
    (line_compatible G o) (P.withLoop (loopSign (h+t))) (D.density_parity hd) hx hx'
      (by change loopSign (h+t) • P.hbar = 0; rw [h0, smul_zero]))

end Eta

section Zero

variable [Fintype ι] [Fintype κ] {F : Alg G.odd (h+r)} (hc : 0 < r+s)
  (hF : Homogeneous G.odd (h+r+(t+s)) F)

/-- The charge of the density is `∑_α ± b_α 𝒬 R^α + 𝒬 U`. -/
theorem charge_density : D.charge hc hF D.density =
    ∑ a, jet (line G o).odd (.inr (.inr a)) 0 *
      (((-1 : ℂ) ^ (r+s) * (-1) ^ ((line G o).odd (.inr (.inr a))).toNat) •
        D.charge hc hF (D.R a)) + D.charge hc hF D.U := by
  rw [density, map_add, map_smul, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [charge_mul, charge_momentum, zero_mul, zero_add, twist_homogeneous 1 (homogeneous_jet _ _ _),
    one_mul, smul_mul_assoc, smul_smul, mul_smul_comm]

/-- The charge of the density is a total derivative, up to a constant, if and only if `𝒬 R^α = 0`
for all `α` and `𝒬 U` is a total derivative, up to a constant. -/
theorem class_zero_iff : (line G o).localClass (D.charge hc hF D.density) = 0 ↔
    (∀ a, D.charge hc hF (D.R a) = 0) ∧ (line G o).localClass (D.charge hc hF D.U) = 0 := by
  have hz (h0 : ∀ a, D.charge hc hF (D.R a) = 0) :
      D.charge hc hF D.density = D.charge hc hF D.U := by
    rw [charge_density, Finset.sum_eq_zero fun a _ => by rw [h0 a, smul_zero, mul_zero], zero_add]
  constructor
  · intro h
    have h0 (a : κ) : D.charge hc hF (D.R a) = 0 := by
      have h1 := (line G o).euler_class (.inr (.inr a)) h
      rw [charge_density] at h1
      have h2 := (euler_linear (fun a => Subalgebra.smul_mem _ (D.charge_base hc hF (D.baseR a)) _)
        (D.charge_base hc hF D.baseU) a).symm.trans h1
      exact (smul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    exact ⟨h0, by rwa [hz h0] at h⟩
  · rintro ⟨h0, h1⟩
    rwa [hz h0]

/-- **The terms with and without momenta of the defect are independent.** Let the operators `y i`
contain no momenta. If the sum of `[𝒬 E] ⊗ z`, for `E = (-1)^(r+s) ∑ b_a R^a + U`, and of the terms
`[y i] ⊗ c i` is zero, then `z = 0` or `𝒬 R^a = 0` for all `a`. -/
theorem charge_zero_of_sum {ν R : Type} [Fintype ν] [Ring R] [Algebra ℂ R]
    {y : ν → Alg (line G o).odd h}
    (hy : ∀ i, y i ∈ defectBase G o B) {z : R} {c : ν → R}
    (h0 : (line G o).localClass (D.charge hc hF D.density) ⊗ₜ[ℂ] z +
      ∑ i, (line G o).localClass (y i) ⊗ₜ[ℂ] c i = 0) :
    z = 0 ∨ ∀ a, D.charge hc hF (D.R a) = 0 := by
  refine or_iff_not_imp_left.mpr fun hz a => ?_
  -- a linear function of the coefficients which has the value one at `z`
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one (K := ℂ) (.singleton (v := id) hz)
  have h1 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h0
  simp only [map_add, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero,
    show f z = 1 from hf z rfl, one_smul] at h1
  -- the variational derivative in the momentum `b_a`
  have h2 := (line G o).euler_class (.inr (.inr a))
    (x := D.charge hc hF D.density + ∑ i, f (c i) • y i)
      (by simpa only [map_add, map_sum, map_smul])
  rw [D.charge_density, add_assoc] at h2
  have h3 := (euler_linear (fun a => Subalgebra.smul_mem _ (D.charge_base hc hF (D.baseR a)) _)
    (add_mem (D.charge_base hc hF D.baseU) (sum_mem fun i _ => Subalgebra.smul_mem _
      (defectBase_mono (Set.subset_univ _) (hy i)) (f (c i)))) a).symm.trans h2
  exact (smul_eq_zero.mp h3).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

end Zero

end DefectData

end HTProof.Pairing.Defect.Intrinsic
end
