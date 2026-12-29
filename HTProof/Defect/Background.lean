module

public import HTProof.Fields.DefectMomentum
public import HTProof.Fields.SourcedAction
public import HTProof.Fields.SourcedLeading
public import HTProof.Fields.SourcedMomentum

/-!
# Couplings of the bulk which depend on the position: the main theorems

Statement D21 of `SPEC.md`. The bulk is `X = ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the defect is
`Y = ℂ^h × ℝ^t`, with `h+t > 0` and `r+s > 0`. The anomaly of chiral fields on a defect is an effect
of loops. If it is the restriction of a suitable operator of the bulk, it is cancelled by adding
this operator to the action of the bulk, with a coefficient which is small compared to the leading
term and depends on the position in the directions normal to the defect. The theorems of this file
also apply to an anomaly without loops, for example that of a matrix factorization.

**How the position enters.** Such a coefficient is a field `e` of the bulk with a source on the
defect. To the free theory one adds a field `f` and its momentum `e`. The density of the bulk gets
the term `e O` with an operator `O`, and the coupling on the defect gets the term `f ⊗ k` with an
even parameter `k`, for example `ħ x` or a complex number. In a graph every `e` is joined to an
`f`. So `e` stands for `k` times the propagator, integrated over the defect. This is `± k ω`, where
`ω` is the propagator of the normal directions `ℂ^r × ℝ^s`, integrated over all times
(`HTProof.integral_source`). In `Fields/SourcedAction.lean` this is proved for the effective action
of the couplings `e O` and `f ⊗ k`, if `O` contains no two letters which are paired. The sign is
`(-1)^((h+t)(r+s-1) + r t)` (`Source.regulated_source`). The form `ω` is

* `-½ sign u` for `(r,s) = (0,1)`: the coefficient of `O` jumps at an interface,
* `-1/z` for `(r,s) = (1,0)`: the coefficient has a pole,
* the field of a monopole for `(r,s) = (1,1)`.

In the same way a source `∂^n f ⊗ k` with normal derivatives gives `± k ∂^n ω`. This is not
formalized.

**The operators.** The fields of the bulk are `X^a` and their momenta `b_a`, and the density
`F = ∑ b_a Q^a + W` is linear in the momenta (`MomentumData`). Let `𝒬` be its charge,
`𝒬 X^a = Q^a`. The operator `O` contains no momenta, and `𝒬 O` is zero or a total derivative along
the defect. More precisely, `O` is the first operator of a descent (`MomentumData.Descent`):
operators `O_I` for the sets `I` of holomorphic directions along the defect, with `O_∅ = O` and
`𝒬 O_I = ∑_j ± ∂_j O_(I ∪ j)`. If `𝒬 O = 0`, use `Descent.ofClosed`. If `h = 1`,
`𝒬 O = ∂ O'` and `𝒬 O' = 0`, use `Descent.ofPair`.
There can be several descents, numbered by a finite set `M`. There is one pair of fields `(e, f)`
for every operator.

**The theorems.** Let `F` define a theory in the bulk.

* `consistent`: the density with the additional terms (`Descent.density`) defines a theory in the
  bulk.
* `solution_iff`, `solve`: let `δ` be a coupling on the defect without momenta of the bulk
  (`NoMomenta`, see `noMomenta_data`, `noMomenta_operator` and `NoMomenta.add`). The couplings
  `bulk` and `defect` with the additional terms are a solution (`Defect.Solution`) if and only if

    `η_Y(F ⊗ x, δ) + (-1)^d ∑_(m,n) [∂^n O_m]_Y ⊗ x k_(m,n) = 0`,

  where `[ ]_Y` is the class of the restriction to the defect. So **an anomaly on the defect which
  is a combination of restrictions of the operators `O_m` and of their normal derivatives is
  cancelled by couplings of the bulk which depend on the position**. All theorems about solutions in
  `Defect/Theory.lean` and `Defect/Operations.lean` apply to these.
* `cancel`: the simplest case. If `η_Y(F ⊗ x, δ) = -(-1)^d ∑_m [O_m]_Y ⊗ x k_m` with even parameters
  `k_m`, the sources `f_m ⊗ k_m` (`plainSources`) give a solution.
* `solution_iff_density`: let the coupling on the defect be `E ⊗ x` with a density
  `E = (-1)^(r+s) ∑ b_α R^α + U` without momenta of the bulk, which is linear in the momenta on the
  defect, and let `t ≥ 1` or let the `R^α` lower a height (`DefectData.Lowering`). With the sources
  `∂^n f_m ⊗ c_(m,n) x` for complex numbers `c_(m,n)` this is a solution for all parameters if and
  only if `𝒬 E + ∑_(m,n) c_(m,n) ∂^n O_m|_Y` is a total derivative along the defect, up to a
  constant.
* `solution_add_iff`: finitely many other terms `O'_i ⊗ k'_i` without momenta, for which `𝒬 O'_i` is
  a total derivative, can be added to the coupling of the bulk without a change of the condition.
  The coefficients `k'_i` are independent of `x`. In the perturbation theory of a gauge theory with
  a constant Chern–Simons level, for example, `k'` is of the order of `x²`.

An example is chiral matter on a surface, with a Chern–Simons term in the bulk:
`Examples/SourcedLevel.lean`. For an interface and one operator `O` the criterion is equivalent to
the one for couplings which are different on the two sides: `Examples/SourcedWall.lean`.

**Every bulk, in the last order.** If the density of the bulk is not linear in momenta, for example
in Chern–Simons theory, there are graphs in which several letters of `e O` are joined. They do not
occur if the coefficient `j` of `e O` has the product zero with all elements of the ideal of `P`.
Then `Pairing.Defect.Intrinsic.solution_leading_iff` is the criterion for every theory in the bulk,
every `O` and every coupling on the defect with coefficients in the ideal
(`Fields/SourcedLeading.lean`). So an anomaly which is a combination of restrictions of operators of
the bulk is cancelled in the lowest order in which it occurs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect.Background

open HTProof.Pairing Operator
open HTProof.Pairing.Defect.Intrinsic
open HTProof.Pairing.Operator.MomentumData (Descent)
open TensorProduct (add_tmul smul_tmul' sum_tmul tmul_smul tmul_zero zero_tmul)
open scoped TensorProduct Classical

variable {κ κ' M R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {q : κ → Bool}
  {A : PairingData κ' h t} {P : Parameters R}

/-- **The coupling `δ` on the defect contains no momenta of the bulk**: it is given by words in the
fields of the defect and in the restrictions of the fields `X^a`. -/
def NoMomenta (δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P) : Prop :=
  ∃ y, Presents (cotangent (h+r) (t+s) q) A P y δ.val ∧
    ∀ k a c, (y.word k).label a = .inl c → c.1.isLeft = true

/-- A density `E` on the defect without momenta of the bulk, with a small coefficient `y`. -/
theorem noMomenta_density {E : Alg (defectTheory (cotangent (h+r) (t+s) q) A).odd h}
    (hE : Homogeneous (defectTheory (cotangent (h+r) (t+s) q) A).odd (h+t) E)
    (h0 : E ∈ wordSpan (defectTheory (cotangent (h+r) (t+s) q) A).odd
      fun n a => ∀ (i : Fin n) c, a i = .inl c → c.1.isLeft = true) {y : R} (hy : y ∈ P.ideal)
    (hy' : P.parity y = y) : NoMomenta
      (.ofSmall ((defectTheory (cotangent (h+r) (t+s) q) A).coupling P hE hy hy')) := by
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family (defectTheory (cotangent (h+r) (t+s) q) A) P
    ((defectTheory (cotangent (h+r) (t+s) q) A).coupling P hE hy hy').prop
      (Wall.density_mem _ hE h0 hy)
  exact ⟨b, .ofPresentation (Family.presentation m0 s0 v0), k0⟩

/-- **A density on the defect which is linear in the momenta there**, `(-1)^(r+s) ∑ b_α R^α + U`
with `R^α` and `U` without momenta of the bulk, with a small coefficient `y`. -/
theorem noMomenta_data {o : κ' → Bool} [Fintype κ']
    (E : DefectData (cotangent (h+r) (t+s) q) o (Set.range Sum.inl)) (hd : 0 < h+t) {y : R}
    (hy : y ∈ P.ideal) (hy' : P.parity y = y) : NoMomenta (A := cotangent h t o)
      (.ofSmall ((line (cotangent (h+r) (t+s) q) o).coupling P (E.density_parity hd) hy hy')) :=
  noMomenta_density _ (wordSpan_mono _ (fun _ _ ha i c hc => by
    obtain ⟨a, ha⟩ := ha.2 i c hc
    rw [← ha]
    rfl) E.density_word) hy hy'

section Restriction

variable {W : Alg (cotangentOdd (h+r) (t+s) q) (h+r)}

/-- The restriction of an operator of the bulk without momenta is a polynomial in the letters of the
fields `X^a`. -/
theorem restrict_adjoin (hW : W ∈ baseJets (h+r) (t+s) q) :
    restrictOp (cotangent (h+r) (t+s) q) A W ∈ Algebra.adjoin ℂ
      {y | ∃ i ∈ {i : Label (κ ⊕ κ) κ' r | ∃ a n, i = .inl (.inl a, n)}, ∃ p,
        jet (defectTheory (cotangent (h+r) (t+s) q) A).odd i p = y} := by
  induction hW using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨a, rfl⟩, p, rfl⟩ := hx
    rw [restrictOp_jet]
    exact Algebra.subset_adjoin ⟨_, ⟨a, _, rfl⟩, _, rfl⟩
  | algebraMap z => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ z
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- It is an operator without fields of the defect. -/
theorem restrict_bulk (hW : W ∈ baseJets (h+r) (t+s) q) : restrictOp (cotangent (h+r) (t+s) q) A W ∈
    bulkOperators (cotangent (h+r) (t+s) q) A := by
  refine Algebra.adjoin_mono ?_ (restrict_adjoin hW)
  rintro _ ⟨_, ⟨a, n, rfl⟩, p, rfl⟩
  exact ⟨_, ⟨_, rfl⟩, p, rfl⟩

/-- **The restriction of an operator of the bulk without momenta**, with an even coefficient `y`
which need not be small, for example a complex number. -/
theorem noMomenta_operator (hW : W ∈ baseJets (h+r) (t+s) q)
    (hp : Homogeneous (cotangentOdd (h+r) (t+s) q) (h+t) W) {y : R} (hy : P.parity y = y) :
    NoMomenta (P := P) (.ofOperator (restrictOp_homogeneous (cotangent (h+r) (t+s) q) A hp)
      (restrict_bulk hW) hy) := by
  obtain ⟨w, hw⟩ := exists_words _ (adjoin_wordSpan _ _ (restrict_adjoin (A := A) hW))
    (restrictOp_homogeneous (cotangent (h+r) (t+s) q) A hp)
  have h1 := presents_words (P := P) (A := A) (G := cotangent (h+r) (t+s) q) w.input
    (fun i => w.coeff i.val) ((defectTheory (cotangent (h+r) (t+s) q) A).degree_input w)
      (fun i j => by obtain ⟨a, n, h⟩ := w.good i.val j; exact Sum.isLeft_iff.mpr ⟨_, h⟩) hy
  refine ⟨_, ⟨h1.homogeneous, h1.small, ?_⟩, fun i j c hc => ?_⟩
  · refine ((defectTheory (cotangent (h+r) (t+s) q) A).present_input w y).trans ?_
    rw [hw]
    rfl
  · obtain ⟨a, n, h⟩ := w.good i.val j
    rw [Sum.inl_injective (hc.symm.trans h)]
    rfl

end Restriction

/-- The sum of two couplings without momenta of the bulk. -/
theorem NoMomenta.add {δ δ' : FiniteCoupling (cotangent (h+r) (t+s) q) A P} (h1 : NoMomenta δ)
    (h2 : NoMomenta δ') : NoMomenta (δ.add δ') := by
  obtain ⟨y, hy, hy'⟩ := h1
  obtain ⟨z, hz, hz'⟩ := h2
  exact ⟨y.add z, hy.add hz, Sum.forall.mpr ⟨hy', hz'⟩⟩

variable [Fintype κ] [Fintype M] {D : MomentumData (h+r) (t+s) q} (X : M → D.Descent)

/-- **The free theory of the bulk with the additional fields** `f_(m,I)` and their momenta
`e_(m,I)`. -/
abbrev theory (_ : M → D.Descent) :=
  sourced M (cotangent (h+r) (t+s) q)

variable (hF : (cotangent (h+r) (t+s) q).Consistent D.density)

include hF in
/-- **The bulk with the additional terms is a theory**, if the bulk without them is one. -/
theorem consistent : (theory X).Consistent (Descent.density X) := Descent.consistent X hF

variable {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hA : A.fields.Compatible)
  (hd : 0 < h+t) (hc : 0 < r+s) (δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P)
  (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n)

/-- **The coupling of the bulk**: the density with the additional terms, with the parameter `x`. -/
abbrev bulk : (theory X).SpaceAt P (h+r+(t+s)) :=
  (theory X).coupling P (consistent X hF).homogeneous hx hx'

/-- **The coupling on the defect**, `δ + ∑_(m,n) ∂^n f_m ⊗ k_(m,n)`. The even parameters `k_(m,n)`
need not be small. -/
abbrev defect : FiniteCoupling (theory X) A P :=
  ((intoSourcedMap M (cotangent (h+r) (t+s) q) A).coupling δ).add (sourceCoupling _ A P k hk)

variable (A) in
/-- **The contribution of the additional terms**, `(-1)^d ∑_(m,n) [∂^n O_m]_Y ⊗ x k_(m,n)`. -/
def inflow (x : R) : In (defectTheory (cotangent (h+r) (t+s) q) A).odd h ⊗[ℂ] R :=
  (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, ∑ n ∈ (k m).support,
    (defectTheory (cotangent (h+r) (t+s) q) A).localClass (restrictOp _ A
      (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n)

/-- **The sources `∑_m f_m ⊗ k_m`** without normal derivatives, as an argument of `defect`. -/
abbrev plainSources (k : M → R) (m : M) : (Fin r → ℕ) →₀ R := .single 0 (k m)

omit [Fintype M] in
/-- They are even if the `k_m` are even. -/
theorem plainSources_even {k : M → R} (hk : ∀ m, P.parity (k m) = k m) (m : M) (n : Fin r → ℕ) :
    P.parity (plainSources k m n) = plainSources k m n :=
  P.parity_single 0 n (hk m)

variable (A) in
omit [Fintype κ] in
/-- **Sources without normal derivatives** contribute `(-1)^d ∑_m [O_m]_Y ⊗ x k_m`. -/
theorem inflow_plainSources (k : M → R) (x : R) : inflow A X (plainSources k) x =
    (-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, (defectTheory (cotangent (h+r) (t+s) q) A).localClass
      (restrictOp _ A ((X m).operator ∅)) ⊗ₜ[ℂ] (x * k m) := by
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  refine (Finsupp.sum_single_index (h := fun n y =>
    (defectTheory (cotangent (h+r) (t+s) q) A).localClass (restrictOp _ A
      (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * y))
        (by rw [mul_zero, tmul_zero])).trans ?_
  rw [show Fin.append (0 : Fin h → ℕ) (0 : Fin r → ℕ) = 0 from
    funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _)), iterD_zero]

variable {δ} (hδ : NoMomenta δ)

include hA hδ

/-- **The criterion.** The couplings with the additional terms are a solution if and only if these
terms cancel the anomaly on the defect of the theory without them. -/
theorem solution_iff : Solution (theory X) A hd hc (consistent X hF).compatible P
      (bulk X hF hx hx') (defect X δ k hk) ↔
    (defectEta (cotangent (h+r) (t+s) q) A hd hc P
      ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val + inflow A X k x = 0 :=
  let ⟨_, hy, hy'⟩ := hδ
  Descent.solution_iff X hF hA hd hc hx hx' hy hy' k hk

/-- **Couplings which depend on the position cancel the anomaly on the defect.** Construct a
solution from the equation of `solution_iff`. -/
theorem solve (h0 : (defectEta (cotangent (h+r) (t+s) q) A hd hc P
      ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val + inflow A X k x = 0) :
    Solution (theory X) A hd hc (consistent X hF).compatible P (bulk X hF hx hx')
      (defect X δ k hk) :=
  (solution_iff X hF hx hx' hA hd hc k hk hδ).mpr h0

/-- **An anomaly which is a combination of restrictions of the operators `O_m` is cancelled.** Let
`η_Y(F ⊗ x, δ) = -(-1)^d ∑_m [O_m]_Y ⊗ x k_m` with even parameters `k_m`. Then the sources
`f_m ⊗ k_m` give a solution. -/
theorem cancel {k : M → R} (hk : ∀ m, P.parity (k m) = k m)
    (h0 : (defectEta (cotangent (h+r) (t+s) q) A hd hc P
      ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val =
        -((-1 : ℂ) ^ (h+r+(t+s)) • ∑ m, (defectTheory (cotangent (h+r) (t+s) q) A).localClass
          (restrictOp _ A ((X m).operator ∅)) ⊗ₜ[ℂ] (x * k m))) :
    Solution (theory X) A hd hc (consistent X hF).compatible P (bulk X hF hx hx')
      (defect X δ (plainSources k) (plainSources_even hk)) :=
  solve X hF hx hx' hA hd hc _ _ hδ (by rw [h0, inflow_plainSources, neg_add_cancel])

/-- **Terms without momenta can be added to the bulk with any small coefficients.** Let `O'_i` be
finitely many densities without momenta, for example a superpotential and a Chern–Simons term, such
that every `𝒬 O'_i` is a total derivative, up to a constant. If `∑_i O'_i ⊗ k'_i` is added to the
coupling of the bulk, the condition for the coupling on the defect and for the sources does not
change. -/
theorem solution_add_iff {ν : Type} [Fintype ν]
    {O : ν → Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hO : ∀ i, O i ∈ baseJets (h+r) (t+s) q)
    (hp : ∀ i, Homogeneous (cotangentOdd (h+r) (t+s) q) (h+r+(t+s)) (O i))
    (hQ : ∀ i, (cotangent (h+r) (t+s) q).localClass (D.charge (O i)) = 0) {k' : ν → R}
    (hk₁ : ∀ i, k' i ∈ P.ideal) (hk₂ : ∀ i, P.parity (k' i) = k' i) :
    Solution (theory X) A hd hc (consistent X hF).compatible P
      (∑ i, (intoSourced M (cotangent (h+r) (t+s) q)).space
          ((cotangent (h+r) (t+s) q).coupling P (hp i) (hk₁ i) (hk₂ i)) + bulk X hF hx hx')
        (defect X δ k hk) ↔
    Solution (theory X) A hd hc (consistent X hF).compatible P (bulk X hF hx hx')
      (defect X δ k hk) :=
  let ⟨_, hy, hy'⟩ := hδ
  (Descent.solution_add_iff hO hp hQ hx hx' hk₁ hk₂ X hF hA hd hc hy hy' k hk).trans
    (solution_iff X hF hx hx' hA hd hc k hk hδ).symm

omit hA hδ

variable (A) in
omit [Fintype κ] in
/-- The sum in `solution_iff_density` for sources without normal derivatives. -/
theorem sum_plainSources (c : M → ℂ) : ∑ m, ∑ n ∈ (plainSources (r := r) c m).support,
    plainSources c m n • restrictOp (cotangent (h+r) (t+s) q) A
      (iterD _ (Fin.append 0 n) ((X m).operator ∅)) =
        ∑ m, c m • restrictOp (cotangent (h+r) (t+s) q) A ((X m).operator ∅) := by
  refine Finset.sum_congr rfl fun m _ => (Finsupp.sum_single_index (h := fun n (z : ℂ) =>
    z • restrictOp (cotangent (h+r) (t+s) q) A (iterD _ (Fin.append 0 n) ((X m).operator ∅)))
      (zero_smul _ _)).trans ?_
  rw [show Fin.append (0 : Fin h → ℕ) (0 : Fin r → ℕ) = 0 from
    funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _)), iterD_zero]

section Density

/-! ### The criterion for densities -/

variable {o : κ' → Bool} [Fintype κ']
  (E : DefectData (cotangent (h+r) (t+s) q) o (Set.range Sum.inl)) (ht : 1 ≤ t ∨ E.Lowering)

include ht in
/-- **The criterion for a density on the defect which is linear in the momenta there.** Let the
density `E = (-1)^(r+s) ∑ b_α R^α + U` contain no momenta of the bulk. Let there be a topological
direction along the defect, or let the `R^α` lower a height, for example let them be zero. Let `𝒬`
be the total charge. The couplings with the additional terms are a solution if and only if

  `[𝒬 E] ⊗ x² + ∑_(m,n) [∂^n O_m]_Y ⊗ x k_(m,n) = 0`. -/
theorem solution_iff_data {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
    (k : M → (Fin r → ℕ) →₀ R) (hk : ∀ m n, P.parity (k m n) = k m n) :
    Solution (theory X) (cotangent h t o) hd hc (consistent X hF).compatible P
      (bulk X hF hx hx') (defect X (.ofSmall ((line (cotangent (h+r) (t+s) q) o).coupling P
        (E.density_parity hd) hx hx')) k hk) ↔
    (line (cotangent (h+r) (t+s) q) o).localClass (E.charge hc hF.homogeneous E.density) ⊗ₜ[ℂ]
        (x * x) + ∑ m, ∑ n ∈ (k m).support,
      (line (cotangent (h+r) (t+s) q) o).localClass (restrictOp _ (cotangent h t o)
        (iterD _ (Fin.append 0 n) ((X m).operator ∅))) ⊗ₜ[ℂ] (x * k m n) = 0 := by
  refine (solution_iff X hF hx hx' (cotangent_compatible h t o) hd hc k hk
    (noMomenta_data E hd hx hx')).trans ?_
  have h1 := (congrArg Subtype.val (FiniteCoupling.eta_ofSmall (cotangent_compatible h t o) hd hc
    ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') _)).trans
      (E.eta_momentum P hx hx' hd hc hF.homogeneous (cotangent_compatible _ _ _)
        (treeCoupled_density D subset_rfl) ht)
  have key (Y S : In (line (cotangent (h+r) (t+s) q) o).odd h ⊗[ℂ] R) :
      (-1 : ℂ) ^ (h+r+(t+s)) • Y + (-1 : ℂ) ^ (h+r+(t+s)) • S = 0 ↔ Y + S = 0 := by
    rw [← smul_add]
    exact smul_eq_zero_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact (Eq.congr_left (congrArg (· + inflow (cotangent h t o) X k x) h1)).trans (key _ _)

/-- The coefficients `c_(m,n) x` of the sources, for complex numbers `c_(m,n)`. -/
def multiples (c : M → (Fin r → ℕ) →₀ ℂ) (x : R) (m : M) : (Fin r → ℕ) →₀ R :=
  (c m).mapRange (· • x) (zero_smul ℂ x)

omit [Fintype M] in
/-- They are even. -/
theorem multiples_even {x : R} (hx' : P.parity x = x) (c : M → (Fin r → ℕ) →₀ ℂ) (m : M)
    (n : Fin r → ℕ) : P.parity (multiples c x m n) = multiples c x m n := by
  rw [multiples, Finsupp.mapRange_apply, map_smul, hx']

include ht in
/-- **The criterion for all parameters.** Let `F`, `E` and `O_m` be as in `solution_iff_data`, and
let `c_(m,n)` be complex numbers. The bulk with the coefficient `x`, and `E ⊗ x` with the sources
`∑ ∂^n f_m ⊗ c_(m,n) x` on the defect, are a solution for all parameter algebras and all small even
`x` if and only if `𝒬 E + ∑_(m,n) c_(m,n) ∂^n O_m|_Y` is a total derivative along the defect, up to
a constant. Without the additional terms this is `DefectData.consistent_iff_class`. For sources
without normal derivatives see `sum_plainSources`. -/
theorem solution_iff_density (c : M → (Fin r → ℕ) →₀ ℂ) :
    (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x), Solution (theory X) (cotangent h t o) hd hc
        (consistent X hF).compatible P (bulk X hF hx hx')
          (defect X (.ofSmall ((line (cotangent (h+r) (t+s) q) o).coupling P (E.density_parity hd)
            hx hx')) (multiples c x) (multiples_even hx' c))) ↔
    (line (cotangent (h+r) (t+s) q) o).localClass (E.charge hc hF.homogeneous E.density +
      ∑ m, ∑ n ∈ (c m).support, c m n • restrictOp _ (cotangent h t o)
        (iterD _ (Fin.append 0 n) ((X m).operator ∅))) = 0 := by
  let L := line (cotangent (h+r) (t+s) q) o
  let y (m : M) (n : Fin r → ℕ) := L.localClass (restrictOp _ (cotangent h t o)
    (iterD _ (Fin.append 0 n) ((X m).operator ∅)))
  have key {R : Type} [Ring R] [Algebra ℂ R] (x : R) :
      ∑ m, ∑ n ∈ (multiples c x m).support, y m n ⊗ₜ[ℂ] (x * multiples c x m n) =
        (∑ m, ∑ n ∈ (c m).support, c m n • y m n) ⊗ₜ[ℂ] (x * x) := by
    rw [sum_tmul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_tmul]
    refine (Finsupp.sum_mapRange_index (h := fun n a => y m n ⊗ₜ[ℂ] (x * a))
      fun n => by rw [mul_zero, tmul_zero]).trans (Finset.sum_congr rfl fun n _ => ?_)
    exact (congrArg (y m n ⊗ₜ[ℂ] ·) (mul_smul_comm _ _ _)).trans
      ((tmul_smul _ _ _).trans (smul_tmul' _ _ _))
  have h1 : L.localClass (E.charge hc hF.homogeneous E.density + ∑ m, ∑ n ∈ (c m).support,
      c m n • restrictOp _ (cotangent h t o) (iterD _ (Fin.append 0 n) ((X m).operator ∅))) =
        L.localClass (E.charge hc hF.homogeneous E.density) +
          ∑ m, ∑ n ∈ (c m).support, c m n • y m n := by
    simp only [map_add, map_sum, map_smul]
    rfl
  constructor
  · intro H
    have h2 := (solution_iff_data X hF hd hc E ht (Parameters.coupling_mem 3) rfl _ _).mp
      (H _ (Parameters.truncated 3) _ (Parameters.coupling_mem 3) rfl)
    rw [h1]
    refine L.class_zero_of_tmul one_ne_zero ((one_smul ℂ _).trans ((add_tmul _ _ _).trans ?_))
    exact (congrArg (_ + ·) (key _).symm).trans h2
  · intro h0 R _ _ P x hx hx'
    refine (solution_iff_data X hF hd hc E ht hx hx' _ _).mpr ?_
    refine (congrArg (_ + ·) (key x)).trans ((add_tmul _ _ _).symm.trans ?_)
    rw [← h1, h0, zero_tmul]

end Density

end HTProof.Defect.Background
end
