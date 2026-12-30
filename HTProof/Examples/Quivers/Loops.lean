module

public import HTProof.Examples.Quivers.Traces
public import HTProof.Fields.GradedProduct
public import HTProof.Fields.OrderedSums
public import HTProof.Analysis.Polarization
public import Mathlib.Data.Matrix.Block

/-!
# The anomaly at one loop of a quiver gauge theory with given sizes

Layer D, for the examples of section 8 of `SPEC.md`. The notation is that of `Traces.lean`. For `T = 0` and `H ≥ 1` the
anomaly at one loop (`loopClass`) is a sum over the labels of `H + 1` ghosts. The coefficients are the differences of
the traces of products on the matter fields and in the adjoint representation, and the fields are the determinant of the
gradients. Modulo total derivatives this determinant is symmetric in the labels (`ghostDet_symmetric`). So the anomaly
depends only on the traces of powers (`sum_ghostDet_congr`), and `trace_power` gives the formula

  `± ∑_k (-1)^(H+1-k) binom(H+1, k) (∑_γ Y_k(γ, γ) - ∑_i Y_k(s i, t i))`   (`loopClass_quiver`).

The sum is over `0 ≤ k ≤ H + 1`, the gauge nodes `γ`, and the arrows `i` from `s i` to `t i`. The interaction
`Y_k(c, d)` is the sum over the permutations `π` of the directions, with the sign of `π`, of
`tr(M_1 ⋯ M_k) tr(N_(k+1) ⋯ N_(H+1))`. Here `M` are the matrices `∂_(π 0) c, …, ∂_(π (H-1)) c, c` of the ghosts at the
node `c`, and `N` the same at the node `d` (`loopPair`, `ghostMatrix`). At a flavour node they are zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator
open Pairing.Examples.GaugeTheory (parity)
open Pairing.Examples.HolomorphicGauge (traceDifference traceDifferenceForm traceDifferenceForm_apply
  traceDifference_diagonal loopClass loopClass_det ghostDet ghostDet_symmetric anomalySign)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

/-! ## Products of matrices -/

section Products

variable {J J' α A : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] [Ring A]

/-- A product of sums of matrices with coefficients in an algebra. -/
theorem trace_expand [Fintype α] [Algebra ℂ A] {n : ℕ} (N : Fin n → α → Matrix J J ℂ) (z : Fin n → α → A) :
    (List.ofFn fun j => ∑ s, (N j s).map (· • z j s)).prod.trace =
      ∑ s : Fin n → α, (List.ofFn fun j => N j (s j)).prod.trace • orderedProduct fun j => z j (s j) := by
  have h {n : ℕ} (N : Fin n → Matrix J J ℂ) (z : Fin n → A) : orderedProduct (fun j => (N j).map (· • z j)) =
      (orderedProduct N).map (· • orderedProduct z) := by
    induction n with
    | zero =>
      ext p q
      simp only [orderedProduct, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      ext p q
      rw [orderedProduct, orderedProduct, orderedProduct, ih, Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.map_apply, Matrix.map_apply, smul_mul_smul_comm]
  rw [← orderedProduct_ofFn, orderedProduct_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h, ← orderedProduct_ofFn, Matrix.trace, Matrix.trace, Finset.sum_smul]
  rfl

variable (J') in
/-- The matrix `A ⊗ 1`. -/
abbrev leftPart (M : Matrix J J A) : Matrix (J × J') (J × J') A := Matrix.blockDiagonal fun _ => M

variable (J) in
/-- The matrix `1 ⊗ B`. -/
abbrev rightPart (M : Matrix J' J' A) : Matrix (J × J') (J × J') A :=
  (Matrix.blockDiagonal fun _ => M).submatrix Prod.swap Prod.swap

/-- The trace of `(P ⊗ 1) (1 ⊗ Q)`. The order of the factors is kept. -/
theorem trace_parts (P : Matrix J J A) (Q : Matrix J' J' A) :
    (leftPart J' P * rightPart J Q).trace = P.trace * Q.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (p, q)]
  · simp [Matrix.blockDiagonal_apply]
  · rintro ⟨p', q'⟩ _ h
    simp only [Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Prod.swap_prod_mk]
    by_cases hq : q = q'
    · by_cases hp : p' = p
      · exact absurd (Prod.ext hp hq.symm) h
      · rw [ite_eq_right hp, mul_zero]
    · rw [ite_eq_right hq, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The trace of a product in which the first `k` factors are `A_j ⊗ 1` and the other ones `1 ⊗ B_j`. -/
theorem trace_split {n k : ℕ} (M : Fin n → Matrix J J A) (N : Fin n → Matrix J' J' A) :
    (List.ofFn fun j : Fin n => if (j : ℕ) < k then leftPart J' (M j) else rightPart J (N j)).prod.trace =
      ((List.ofFn M).take k).prod.trace * ((List.ofFn N).drop k).prod.trace := by
  let f : Fin n → Matrix (J × J') (J × J') A := fun j => if (j : ℕ) < k then leftPart J' (M j) else rightPart J (N j)
  let l : Matrix J J A →+* Matrix (J × J') (J × J') A := (Matrix.blockDiagonalRingHom J J' A).comp (Pi.constRingHom _ _)
  let r : Matrix J' J' A →+* Matrix (J × J') (J × J') A :=
    (Matrix.reindexRingEquiv A (Equiv.prodComm J' J)).toRingHom.comp
      ((Matrix.blockDiagonalRingHom J' J A).comp (Pi.constRingHom _ _))
  have h1 : (List.ofFn f).take k = ((List.ofFn M).take k).map l := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    have hi : i < k := by simp at h; omega
    simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn, f, hi, ite_true]
    rfl
  have h2 : (List.ofFn f).drop k = ((List.ofFn N).drop k).map r := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    have hi : ¬k + i < k := by omega
    simp only [List.getElem_drop, List.getElem_map, List.getElem_ofFn, f, hi, ite_false]
    rfl
  change (List.ofFn f).prod.trace = _
  rw [← List.prod_take_mul_prod_drop (List.ofFn f) k, h1, h2, ← map_list_prod, ← map_list_prod]
  exact trace_parts _ _

/-- The sum over the choices of a term in each factor, for a product as in `trace_split`. -/
theorem sum_split [Fintype α] [Algebra ℂ A] {n k : ℕ} (M : α → Matrix J J ℂ) (N : α → Matrix J' J' ℂ)
    (z : Fin n → α → A) : ∑ s : Fin n → α, (List.ofFn fun j : Fin n =>
        if (j : ℕ) < k then leftPart J' (M (s j)) else rightPart J (N (s j))).prod.trace •
          orderedProduct (fun j => z j (s j)) =
      ((List.ofFn fun j => ∑ t, (M t).map (· • z j t)).take k).prod.trace *
        ((List.ofFn fun j => ∑ t, (N t).map (· • z j t)).drop k).prod.trace := by
  refine (trace_expand (fun (j : Fin n) t => if (j : ℕ) < k then leftPart J' (M t) else rightPart J (N t)) z).symm.trans
    (Eq.trans ?_ (trace_split _ _))
  refine congrArg (fun f : Fin n → Matrix (J × J') (J × J') A => (List.ofFn f).prod.trace) (funext fun j => ?_)
  split_ifs with hj
  · ext ⟨p, q⟩ ⟨p', q'⟩
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.blockDiagonal_apply]
    split_ifs <;> simp
  · ext ⟨p, q⟩ ⟨p', q'⟩
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.blockDiagonal_apply, Matrix.submatrix_apply,
      Prod.swap_prod_mk]
    split_ifs <;> simp

end Products

/-! ## Polarization -/

section Polarization

variable {H : ℕ} {α β L : Type} [Fintype α] [AddCommGroup L] [Module ℂ L]

/-- **Polarization.** The determinants of the gradients of ghosts are symmetric. So a sum over them depends only on the
values of the coefficients, a multilinear form, for equal arguments. -/
theorem sum_ghostDet_congr (b : α → L) {S S' : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (H + 1) => L) ℂ}
    (h : ∀ x, S (fun _ => x) = S' (fun _ => x)) :
    ∑ s : Fin (H + 1) → α, S (b ∘ s) • (ghostDet s : In (Pairing.Examples.HolomorphicGauge.free H α β).odd H) =
      ∑ s : Fin (H + 1) → α, S' (b ∘ s) • ghostDet s := by
  let D := S - S'
  have h1 := (multilinear_diagonal_iff D).mp fun x => sub_eq_zero.mpr (h x)
  let X : In (Pairing.Examples.HolomorphicGauge.free H α β).odd H := ∑ s : Fin (H + 1) → α, D (b ∘ s) • ghostDet s
  have h2 (π : Equiv.Perm (Fin (H + 1))) : X = ∑ s : Fin (H + 1) → α, D ((b ∘ s) ∘ π) • ghostDet s := by
    refine ((Equiv.arrowCongr π.symm (Equiv.refl α)).sum_comp _).symm.trans ?_
    exact Finset.sum_congr rfl fun s _ => congrArg (D ((b ∘ s) ∘ π) • ·) (ghostDet_symmetric s π)
  have h3 : ∑ _π : Equiv.Perm (Fin (H + 1)), X = 0 := by
    rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_smul, h1, zero_smul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h3
  have h4 : X = 0 := (smul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h4]
  exact Finset.sum_congr rfl fun s _ => (sub_smul _ _ _).symm

end Polarization

/-! ## The forms of the nodes -/

variable {Γ F μ : Type} {K : Γ ⊕ F → Type} [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] {a : Types μ (Γ ⊕ F)}

/-- The matrix at a node as a linear map. -/
def nodeLinear (c : Γ ⊕ F) : Gauge K →ₗ[ℂ] Matrix (K c) (K c) ℂ where
  toFun x := node x c
  map_add' x y := by cases c <;> simp [node]
  map_smul' z x := by cases c <;> simp [node]

/-- The matrix `x_c ⊗ 1` as a linear map. -/
def leftLinear (c d : Γ ⊕ F) : Gauge K →ₗ[ℂ] Matrix (K c × K d) (K c × K d) ℂ where
  toFun x := leftPart (K d) (node x c)
  map_add' x y := by
    rw [show node (x + y) c = _ from (nodeLinear c).map_add x y]
    exact Matrix.blockDiagonal_add _ _
  map_smul' z x := by
    rw [show node (z • x) c = _ from (nodeLinear c).map_smul z x]
    exact Matrix.blockDiagonal_smul z fun _ : K d => node x c

/-- The matrix `1 ⊗ x_d` as a linear map. -/
def rightLinear (c d : Γ ⊕ F) : Gauge K →ₗ[ℂ] Matrix (K c × K d) (K c × K d) ℂ where
  toFun x := rightPart (K c) (node x d)
  map_add' x y := by
    rw [show node (x + y) d = _ from (nodeLinear d).map_add x y]
    exact congrArg (Matrix.submatrix · Prod.swap Prod.swap) (Matrix.blockDiagonal_add _ _)
  map_smul' z x := by
    rw [show node (z • x) d = _ from (nodeLinear d).map_smul z x]
    exact congrArg (Matrix.submatrix · Prod.swap Prod.swap) (Matrix.blockDiagonal_smul z fun _ : K c => node x d)

/-- **The product of two traces**: the trace of the first `k` factors at the node `c`, times the trace of the other
factors at the node `d`. -/
def splitForm (n k : ℕ) (c d : Γ ⊕ F) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Gauge K) ℂ :=
  (Matrix.traceLinearMap (K c × K d) ℂ ℂ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ n (Matrix (K c × K d) (K c × K d) ℂ)).compLinearMap fun j =>
      if (j : ℕ) < k then leftLinear c d else rightLinear c d)

/-- The factors of `splitForm`. -/
theorem splitForm_eq (n k : ℕ) (c d : Γ ⊕ F) (x : Fin n → Gauge K) : splitForm n k c d x = (List.ofFn fun j : Fin n =>
    if (j : ℕ) < k then leftPart (K d) (node (x j) c) else rightPart (K c) (node (x j) d)).prod.trace := by
  change Matrix.trace (List.ofFn fun j : Fin n =>
    (if (j : ℕ) < k then leftLinear c d else rightLinear c d) (x j)).prod = _
  refine congrArg (fun f : Fin n → Matrix (K c × K d) (K c × K d) ℂ => (List.ofFn f).prod.trace) (funext fun j => ?_)
  split_ifs <;> rfl

theorem splitForm_apply (n k : ℕ) (c d : Γ ⊕ F) (x : Fin n → Gauge K) : splitForm n k c d x =
    ((List.ofFn fun j => node (x j) c).take k).prod.trace * ((List.ofFn fun j => node (x j) d).drop k).prod.trace := by
  rw [splitForm_eq, trace_split]

/-! ## The anomaly -/

section Anomaly

variable (K a) in
/-- The labels of the ghosts: a gauge node with the row and the column of an entry. -/
abbrev Ghosts : Type := Σ γ : Γ, K (.inl γ) × K (.inl γ)

variable (K a) in
/-- The labels of the components of the matter fields: an arrow with the row and the column of an entry. -/
abbrev Components : Type := Σ i : μ, K (a.src i) × K (a.tgt i)

variable [Fintype Γ] [Fintype μ]

variable (K) in
/-- The matrix units of the gauge algebra. -/
abbrev gaugeBasis : Module.Basis (Ghosts K) ℂ (Gauge K) :=
  Pi.basis fun γ => Matrix.stdBasis ℂ (K (.inl γ)) (K (.inl γ))

variable (K a) in
/-- The matrix units of the matter fields. -/
abbrev fieldBasis : Module.Basis (Components K a) ℂ (Fields K a) :=
  Pi.basis fun i => Matrix.stdBasis ℂ (K (a.src i)) (K (a.tgt i))

variable (H T : ℕ)

variable (K a) in
/-- The free theory of the entries: ghosts, matter fields and their momenta. -/
abbrev Entries : PairingData ((Ghosts K ⊕ Components K a) ⊕ (Ghosts K ⊕ Components K a)) H T :=
  cotangent H T (parity (Ghosts K) (Components K a))

variable {H T}

/-- The matrix at a node with the given entries, for example the ghosts. At a flavour node it is zero. -/
def nodeMatrix {A : Type} [Zero A] (z : Ghosts K → A) : ∀ c, Matrix (K c) (K c) A
  | .inl γ => .of fun p q => z ⟨γ, p, q⟩
  | .inr _ => 0

variable (a) in
/-- **The matrix of the ghosts at a node**, with the derivative of the order `u`. At a flavour node it is zero. -/
abbrev ghostMatrix (u : Fin H → ℕ) : ∀ c, Matrix (K c) (K c) (Alg (Entries K a H T).odd H) :=
  nodeMatrix fun s => jet _ (.inl (.inl s)) u

/-- The derivatives in the determinant of the gradients: the factor `v` has the derivative in the direction `π v`, and
the last factor has none. -/
def gradientOrders (π : Equiv.Perm (Fin H)) : Fin (H + 1) → Fin H → ℕ := Fin.snoc (fun v => Pi.single (π v) 1) 0

variable (K a H) in
/-- **The product of two traces of ghosts**: the sum over `π` of `sign(π) tr(∂_(π 0) c ⋯) tr(⋯ ∂_(π (H-1)) c c)`, with
`k` factors at the node `c` and `H + 1 - k` factors at the node `d`. -/
def loopPair (k : ℕ) (c d : Γ ⊕ F) : In (Entries K a H 0).odd H :=
  (Entries K a H 0).localClass (∑ π : Equiv.Perm (Fin H), ((Equiv.Perm.sign π : ℤ) : ℂ) •
    (((List.ofFn fun j => ghostMatrix (K := K) a (gradientOrders π j) c).take k).prod.trace *
      ((List.ofFn fun j => ghostMatrix (K := K) a (gradientOrders π j) d).drop k).prod.trace))

/-- The entries of the matrix units. -/
theorem gaugeBasis_apply (s : Ghosts K) (γ : Γ) (p q : K (.inl γ)) :
    gaugeBasis K s γ p q = if s = ⟨γ, p, q⟩ then 1 else 0 := by
  rw [← units_repr (gaugeBasis K s γ) (p, q), ← Module.Basis.repr_self_apply (gaugeBasis K) s ⟨γ, p, q⟩,
    Pi.basis_repr]

omit [Fintype μ] in
/-- The matrix at a node in terms of the matrix units. -/
theorem sum_units {A : Type} [Ring A] [Algebra ℂ A] (z : Ghosts K → A) (c : Γ ⊕ F) :
    ∑ s, (node (gaugeBasis K s) c).map (· • z s) = nodeMatrix z c := by
  rcases c with γ | f
  · ext p q
    rw [Matrix.sum_apply]
    change ∑ s, gaugeBasis K s γ p q • z s = _
    simp only [gaugeBasis_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · refine Finset.sum_eq_zero fun s _ => ?_
    ext p q
    exact zero_smul ℂ _

omit [Fintype μ] in
/-- **The sum over the labels of the ghosts** for a product of two traces, with any values `z j s` of the ghosts. -/
theorem sum_labels {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (k : ℕ) (c d : Γ ⊕ F) (z : Fin n → Ghosts K → A) :
    ∑ s : Fin n → Ghosts K, splitForm n k c d (gaugeBasis K ∘ s) • orderedProduct (fun j => z j (s j)) =
      ((List.ofFn fun j => nodeMatrix (z j) c).take k).prod.trace *
        ((List.ofFn fun j => nodeMatrix (z j) d).drop k).prod.trace := by
  rw [Finset.sum_congr rfl fun s _ => congrArg (· • _) (splitForm_eq n k c d (gaugeBasis K ∘ s))]
  refine (sum_split (fun s => node (gaugeBasis K s) c) (fun s => node (gaugeBasis K s) d) z).trans ?_
  rw [show (fun j => ∑ t, (node (gaugeBasis K t) c).map (· • z j t)) = fun j => nodeMatrix (z j) c from
    funext fun j => sum_units _ _, show (fun j => ∑ t, (node (gaugeBasis K t) d).map (· • z j t)) =
      fun j => nodeMatrix (z j) d from funext fun j => sum_units _ _]

omit [Fintype Γ] [Fintype μ] in
theorem gradientDet_eq {ι : Type} (odd : ι → Bool) (g : Fin (H + 1) → ι) : gradientDet odd g =
    ∑ π : Equiv.Perm (Fin H), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      orderedProduct fun j => jet odd (g j) (gradientOrders π j) := by
  refine Finset.sum_congr rfl fun π _ => congrArg (_ • ·) ?_
  rw [← orderedProduct_snoc]
  refine congrArg orderedProduct (funext fun j => ?_)
  refine Fin.lastCases ?_ (fun v => ?_) j
  · rw [Fin.snoc_last, gradientOrders, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, gradientOrders, Fin.snoc_castSucc, Operator.step, zero_add]

omit [Fintype μ] in
/-- **The sum over the labels of the ghosts** for the product of two traces. -/
theorem sum_splitForm (k : ℕ) (c d : Γ ⊕ F) :
    ∑ s, splitForm (H + 1) k c d (gaugeBasis K ∘ s) • (ghostDet s : In (Entries K a H 0).odd H) =
      loopPair K a H k c d := by
  let S (s : Fin (H + 1) → Ghosts K) : ℂ := splitForm (H + 1) k c d (gaugeBasis K ∘ s)
  let D (s : Fin (H + 1) → Ghosts K) : Alg (Entries K a H 0).odd H := gradientDet _ fun v => .inl (.inl (s v))
  have h1 : ∑ s, S s • D s = ∑ π : Equiv.Perm (Fin H), ((Equiv.Perm.sign π : ℤ) : ℂ) •
      (((List.ofFn fun j => ghostMatrix (K := K) a (gradientOrders π j) c).take k).prod.trace *
        ((List.ofFn fun j => ghostMatrix (K := K) a (gradientOrders π j) d).drop k).prod.trace) := by
    simp only [D, gradientDet_eq, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← sum_labels (n := H + 1) k c d fun j t => jet (Entries K a H 0).odd (.inl (.inl t)) (gradientOrders π j),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _
  refine Eq.trans ?_ (congrArg (Entries K a H 0).localClass h1)
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm

variable (K a) in
/-- **The anomaly at one loop of a quiver gauge theory.** The ghosts of a gauge node are a loop at this node, and each
arrow contributes with the opposite sign. -/
theorem loopClass_quiver (hH : 0 < H) : loopClass H (gaugeBasis K) (fieldBasis K a) =
    anomalySign H • ∑ k ∈ Finset.range (H + 2), ((-1) ^ (H + 1 - k) * (H + 1).choose k : ℂ) •
      (∑ γ : Γ, loopPair K a H k (.inl γ) (.inl γ) - ∑ i, loopPair K a H k (a.src i) (a.tgt i)) := by
  let S' : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (H + 1) => Gauge K) ℂ :=
    ∑ k ∈ Finset.range (H + 2), ((-1) ^ (H + 1 - k) * (H + 1).choose k : ℂ) •
      (∑ γ : Γ, splitForm (H + 1) k (.inl γ) (.inl γ) - ∑ i, splitForm (H + 1) k (a.src i) (a.tgt i))
  have h0 (x : Fin (H + 1) → Gauge K) : S' x = ∑ k ∈ Finset.range (H + 2), ((-1) ^ (H + 1 - k) * (H + 1).choose k : ℂ) *
      (∑ γ : Γ, splitForm (H + 1) k (.inl γ) (.inl γ) x - ∑ i, splitForm (H + 1) k (a.src i) (a.tgt i) x) := by
    simp only [S', sum_apply, smul_apply, sub_apply, smul_eq_mul]
  have h1 (x : Gauge K) (k : ℕ) (c d : Γ ⊕ F) (hk : k ≤ H + 1) : splitForm (H + 1) k c d (fun _ => x) =
      (node x c ^ k).trace * (node x d ^ (H + 1 - k)).trace := by
    rw [splitForm_apply, List.ofFn_const, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, List.prod_replicate, Nat.min_eq_left hk]
  have h2 (x : Gauge K) : (-traceDifferenceForm (Fields K a) (H + 1)) (fun _ => x) = S' (fun _ => x) := by
    have h3 : (-traceDifferenceForm (Fields K a) (H + 1)) (fun _ => x) =
        -(LinearMap.trace ℂ (Fields K a) (LieModule.toEnd ℂ (Gauge K) (Fields K a) x ^ (H + 1)) -
          LinearMap.trace ℂ (Gauge K) (LieAlgebra.ad ℂ (Gauge K) x ^ (H + 1))) :=
      congrArg Neg.neg (traceDifference_diagonal (Fields K a) (H + 1) x)
    rw [h3, trace_power, trace_adjoint, h0, neg_sub, Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := μ)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ H + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp only [h1 x k _ _ hk]
    rfl
  rw [loopClass_det _ _ hH]
  refine congrArg (_ • ·) ((sum_ghostDet_congr (gaugeBasis K) h2).trans ?_)
  have h4 (s : Fin (H + 1) → Ghosts K) : S' (gaugeBasis K ∘ s) • (ghostDet s : In (Entries K a H 0).odd H) =
      ∑ k ∈ Finset.range (H + 2), ((-1) ^ (H + 1 - k) * (H + 1).choose k : ℂ) •
        (∑ γ : Γ, splitForm (H + 1) k (.inl γ) (.inl γ) (gaugeBasis K ∘ s) • ghostDet s -
          ∑ i, splitForm (H + 1) k (a.src i) (a.tgt i) (gaugeBasis K ∘ s) • ghostDet s) := by
    rw [h0, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul, sub_smul, Finset.sum_smul, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun s _ => h4 s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (t := Finset.univ (α := μ))]
  simp only [sum_splitForm]

end Anomaly

end HTProof.Uniform.Quiver
end
