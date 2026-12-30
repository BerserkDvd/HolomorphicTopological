module

public import HTProof.Uniform.MesonOperatorMaps

/-!
# The operator on local operators with mesons

Layer D, for statement M4 (c) of `SPEC.md`, section 8, with the mesons of M9. Let `f` be the type of which there is
exactly one index. The local operators are the combinations of products of mesons and closed words without the type `f`
(`mesonOperators`), with nothing divided out. For a uniform coupling `g` with mesons let `Q^f = mesonDifferential g`:
for a product `O` of mesons and closed words `Q^f(O) = Φ(Q(O'))`, where `Q` is the operator of a uniform coupling which
`Φ` maps to `g`, and `O'` is the product in which all mesons of `O` are joined to one closed word.

* `mesonDifferential_mesons`: `Q^f(Φ(y)) = Φ(Q(y))` for every uniform coupling which `Φ` maps to `g` and for all local
  operators `y`. So `Q^f` depends only on `g`, and not on the order in which the mesons are joined.
* `mesonDifferential_operator`: `Q^f(O)` is the image under `Φ` of the sum over the graphs with `O` at the last vertex.
* `mesonDifferential_mem_operators`, `mesonDifferential_mem`: the values are again combinations of products of mesons
  and closed words, with coefficients in the ideal of the parameters.
* `coeff_mesonEta_lift`: `Q^f` is the linear part of `η^f_∞` in the presence of an additional even field `s` without
  pairing, whose rows and columns have a type `a ≠ f`. In the direction `∫ O [s] c` the linear part is `∫ Q^f(O) [s] c`,
  up to a sign.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (degree)
open Pairing.Operator.PairingData (loopSign)
open OddExtension (base coeff)
open scoped Classical

variable {ι A : Type} {odd : ι → Bool} {q : Types ι A} {f : A} {H T : ℕ} {R : Type} [Ring R] [Algebra ℂ R]

/-! ## Local operators with mesons -/

variable (odd q f H) in
/-- **The local operators with mesons**: the combinations of products of mesons and closed words without the type `f`,
as elements of the algebra of cyclic words. The product of zero words is `1`. -/
def mesonOperators : Submodule ℂ (Words odd H) :=
  Submodule.span ℂ (insert 1 {x | ∃ O : TraceWord q H, O.Mesonic f ∧ O.operator odd = x})

theorem mesonOperators_le : mesonOperators odd q f H ≤ localOperators q H odd :=
  Submodule.span_mono (Set.insert_subset_insert fun _ ⟨O, _, h⟩ => ⟨O, h⟩)

/-- The words along a permutation which is cut into mesons are local operators with mesons. -/
theorem traces_mem_mesonOperators {k : ℕ} {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (hf : OneStop (rowsOf q f i) π) (Q : Jets (Fin k) H) : traces odd H i π Q ∈ mesonOperators odd q f H := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add]; exact add_mem hQ hQ'
  | monomial p c =>
    rw [show MvPolynomial.monomial p c = c • MvPolynomial.monomial p (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    cases k with
    | zero => exact .inl ((traces_monomial i π p 1).trans (one_smul ℂ _))
    | succ k =>
      refine .inr ⟨⟨⟨k + 1, Nat.succ_pos k, i, separate p⟩, π, h⟩, hf, ?_⟩
      exact congrArg (traces odd H i π) (tensor_separate p)

/-- The map `Φ` for the product of zero words. -/
theorem toMesonOperators_one (c : Coeff A R) :
    toMesonOperators q f ((1 : Words odd H) ⊗ₜ[ℂ] c) = 1 ⊗ₜ[ℂ] Coeff.fold f c := by
  let i : Fin 0 → ι := Fin.elim0
  let u : Fin 0 → MvPolynomial (Fin H) ℂ := Fin.elim0
  have h : q.Closed i 1 := fun j => j.elim0
  have h1 : withStop (rowsOf q f i) (1 : Perm (Fin 0)) = 0 := Nat.eq_zero_of_not_pos fun h2 => by
    obtain ⟨s⟩ := Fintype.card_pos_iff.mp (withStop_pos.mp h2)
    exact s.1.elim0
  have h2 : cut (rowsOf q f i) (1 : Perm (Fin 0)) = 1 := Equiv.ext fun s => s.elim0
  rw [← traces_empty i 1 u, cutOperators_traces _ _ h, h1, h2, Coeff.loop_zero, one_mul]

/-- The map `Φ` for a product of closed words. -/
theorem TraceWord.toMesonOperators_operator (O : TraceWord q H) (c : Coeff A R) :
    toMesonOperators q f (O.operator odd ⊗ₜ[ℂ] c) =
      (O.cut f).operator odd ⊗ₜ[ℂ] (Coeff.loop (O.flavourWords f - 1) * Coeff.fold f c) :=
  cutOperators_traces _ _ O.closed _ c

/-- **The values of the map `Φ` are local operators with mesons**, with coefficients. -/
theorem toMesonOperators_mem {y : Words odd H ⊗[ℂ] Coeff A R} (hy : y ∈ operatorsWith odd q H R) :
    toMesonOperators q f y ∈ LinearMap.range ((mesonOperators odd q f H).subtype.rTensor (Coeff A R)) :=
  mem_of_operatorsWith (fun k i π h Q c => by
    rw [cutOperators_traces _ _ h]
    exact ⟨⟨_, traces_mem_mesonOperators (closed_same h same_cut) oneStop_cut Q⟩ ⊗ₜ _, rfl⟩) hy

/-- The coefficients stay in the ideal of the parameters. -/
theorem toMesonOperators_mem_ideal (P : Parameters R) {y : Words odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ (Coeff.ideal A P).baseChange (Words odd H)) :
    toMesonOperators q f y ∈ (Coeff.ideal A P).baseChange (Words odd H) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul v c =>
    change (polyTimes (Coeff.fold f c.1)).lTensor _ _ ∈ _
    generalize (exists_cutWords odd q H f (· - 1)).choose v = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul v p =>
      refine Submodule.tmul_mem_baseChange_of_mem v ?_
      exact Coeff.mul_mem_ideal P _ (Coeff.specialize_mem_ideal _ P c.2)

/-! ## The operator -/

section Differential

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

/-- The operator, written in mesons, does not depend on the order in which the mesons are joined. -/
theorem mesonOperators_joined (g : Space q G P (H + T)) {k : ℕ} {i : Fin k → ι} {π π' : Perm (Fin k)}
    (h : q.Closed i π) (hs : SameUpToStops (rowsOf q f i) π π') (hj : Joined (rowsOf q f i) π)
    (hj' : Joined (rowsOf q f i) π') (Q : Jets (Fin k) H) :
    toMesonOperators q f (localDifferential hd hG hq g (traces G.odd H i π Q)) =
      toMesonOperators q f (localDifferential hd hG hq g (traces G.odd H i π' Q)) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => simp only [map_add, hQ, hQ']
  | monomial d z =>
    have h1 : MvPolynomial.monomial d z = z • tensorJets (separate d) := by
      rw [tensor_separate, ← map_smul, smul_eq_mul, mul_one]
    rw [h1]
    simp only [map_smul]
    refine congrArg (z • ·) ?_
    cases k with
    | zero => rw [show π' = π from Equiv.ext fun s => s.elim0]
    | succ k =>
      let O : TraceWord q H := ⟨⟨k + 1, Nat.succ_pos k, i, separate d⟩, π, h⟩
      let O' : TraceWord q H := ⟨⟨k + 1, Nat.succ_pos k, i, separate d⟩, π', closed_same h hs⟩
      have h2 := mesonOperators_congr hd hG hq (rfl : g.mesons f = g.mesons f) (O := O) (O' := O') rfl
        (c := 1) (c' := 1) (map_one _) (map_one _) (by
          rw [O.toMesonOperators_operator, O'.toMesonOperators_operator, show O.flavourWords f - 1 = 0 from
            hj.withStop_sub_one, show O'.flavourWords f - 1 = 0 from hj'.withStop_sub_one]
          refine congrArg (· ⊗ₜ[ℂ] _) (congrArg (fun π => traces G.odd H i π (tensorJets (separate d))) ?_)
          exact hs.cut_congr)
      rwa [LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply] at h2

theorem exists_mesonDifferential (g : MesonSpace q f G P (H + T)) :
    ∃ Q : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R, Q 1 = 0 ∧ ∀ O : TraceWord q H, Q (O.operator G.odd) =
      toMesonOperators q f (localDifferential hd hG hq g.lift ((O.join f).operator G.odd)) := by
  let j {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) := (exists_join (rowsOf q f i) π).choose
  have hj {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k)) := (exists_join (rowsOf q f i) π).choose_spec
  obtain ⟨L, hL⟩ := exists_operatorMap (odd := G.odd) (q := q) (H := H) (M := Words G.odd H ⊗[ℂ] Coeff A R)
    (fun k i π => toMesonOperators q f ∘ₗ localDifferential hd hG hq g.lift ∘ₗ traces G.odd H i (j i π))
    (fun {k k'} i π ρ Q h => by
      change toMesonOperators q f (localDifferential hd hG hq g.lift (traces G.odd H _ _ _)) =
        _ • toMesonOperators q f (localDifferential hd hG hq g.lift (traces G.odd H _ _ _))
      rw [← map_smul, ← map_smul, ← traces_renumber]
      have h1 := (hj i π).1.permCongr ρ
      have h2 := (hj (i ∘ ρ.symm) (ρ.permCongr π)).1
      exact mesonOperators_joined hd hG hq g.lift (closed_same (h.renumber ρ) h2) (h2.symm.trans h1)
        (hj (i ∘ ρ.symm) (ρ.permCongr π)).2 ((hj i π).2.permCongr ρ) _)
  refine ⟨L ∘ₗ withoutConstant H G.odd, by rw [LinearMap.comp_apply, withoutConstant_one, map_zero], fun O => ?_⟩
  rw [LinearMap.comp_apply, TraceWord.operator, withoutConstant_traces O.pos]
  exact hL O

/-- **The operator `Q^f` of a uniform coupling with mesons** on the local operators with mesons. For a product `O` of
mesons and closed words it is `Φ(Q(O'))`, where `O'` is the product in which all mesons of `O` are joined to one closed
word, and `Q` is the operator of a uniform coupling which `Φ` maps to `g`. On words which are not products of mesons and
closed words it has no meaning. -/
def mesonDifferential (g : MesonSpace q f G P (H + T)) : Words G.odd H →ₗ[ℂ] Words G.odd H ⊗[ℂ] Coeff A R :=
  (exists_mesonDifferential hd hG hq g).choose

variable (g : MesonSpace q f G P (H + T))

/-- The value at the product of zero words is zero. -/
theorem mesonDifferential_one : mesonDifferential hd hG hq g 1 = 0 :=
  (exists_mesonDifferential hd hG hq g).choose_spec.1

theorem mesonDifferential_lift (O : TraceWord q H) : mesonDifferential hd hG hq g (O.operator G.odd) =
    toMesonOperators q f (localDifferential hd hG hq g.lift ((O.join f).operator G.odd)) :=
  (exists_mesonDifferential hd hG hq g).choose_spec.2 O

/-- **M4 (c) with mesons: the operators `Q^f` and the map `Φ`.** Let `Q` be the operator of a uniform coupling `g`. Then
`Q^f(Φ(y)) = Φ(Q(y))` for the operator `Q^f` of `Φ(g)` and all local operators `y` with coefficients. Here
`Q(x c) = Q(x) c` for coefficients `c`. -/
theorem mesonDifferential_mesons (g : Space q G P (H + T)) {y : Words G.odd H ⊗[ℂ] Coeff A R}
    (hy : y ∈ operatorsWith G.odd q H R) :
    withCoefficients (mesonDifferential hd hG hq (g.mesons f)) (toMesonOperators q f y) =
      toMesonOperators q f (withCoefficients (localDifferential hd hG hq g) y) := by
  refine eq_on_products hy (F := withCoefficients (mesonDifferential hd hG hq (g.mesons f)) ∘ₗ toMesonOperators q f)
    (F' := toMesonOperators q f ∘ₗ withCoefficients (localDifferential hd hG hq g)) (fun c => ?_) fun O c => ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, toMesonOperators_one, withCoefficients_tmul, withCoefficients_tmul,
      mesonDifferential_one, localDifferential_one, map_zero, map_zero, map_zero]
  · -- a coefficient which gives the same powers of `ħ` if all mesons are joined
    let n := O.flavourWords f - 1
    let b : Coeff A R := Coeff.unfold f (Coeff.loop n)
    have hb : Coeff.fold f b = Coeff.loop n := Coeff.fold_unfold (Coeff.atOne_loop f n)
    have h1 : toMesonOperators q f ((((O.cut f).join f).operator G.odd) ⊗ₜ[ℂ] b) =
        toMesonOperators q f (O.operator G.odd ⊗ₜ[ℂ] 1) := by
      rw [TraceWord.toMesonOperators_operator, TraceWord.toMesonOperators_operator, hb, map_one, mul_one,
        TraceWord.join_flavourWords, Coeff.loop_zero, one_mul, O.cut_mesonic.cut_join]
    have h2 := mesonOperators_congr hd hG hq (g := (g.mesons f).lift) (g' := g) (g.mesons f).lift_mesons
      (O := (O.cut f).join f) (O' := O) rfl (c := b) (c' := 1) (by
        rw [Coeff.parity_specialize, Coeff.parity_loop]) (map_one _) h1
    rw [LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply, cutOperators_mulRight, hb,
      ← mesonDifferential_lift] at h2
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TraceWord.toMesonOperators_operator, withCoefficients_tmul,
      withCoefficients_tmul, cutOperators_mulRight, ← h2, ← LinearMap.lTensor_comp_apply]
    exact congrArg (fun F : Coeff A R →ₗ[ℂ] _ => F.lTensor _ _) (LinearMap.ext fun a => (mul_assoc _ _ _).symm)

/-- **M4 (c) with mesons: the sum over the graphs.** Let `F` be a family of products of mesons and closed words whose
sum is `g`. For a product `O` of mesons and closed words `Q^f(O)` is the image under `Φ` of the sum over the graphs with
`O` at the last vertex, where the mesons at each vertex are joined to one closed word. -/
theorem mesonDifferential_operator {F : TraceFamily q H (Coeff A R)} (hF : F.Good G.odd P (fun _ => False) (H + T))
    (hf : F.Mesonic f) (hg : F.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) (O : TraceWord q H) :
    mesonDifferential hd hG hq g (O.operator G.odd) =
      toMesonOperators q f ((F.join f).localOperator G (loopSign (H + T)) N (O.join f)) := by
  let g' : Space q G P (H + T) := ⟨_, mem_couplings_iff.mpr ⟨F.join f, hF.join, rfl⟩⟩
  have h1 : g.lift.mesons f = g'.mesons f := g.lift_mesons.trans (Subtype.ext (hf.toMesons_join.trans hg).symm)
  have h2 := mesonOperators_congr hd hG hq h1 (O := O.join f) (O' := O.join f) rfl (c := 1) (c' := 1) (map_one _)
    (map_one _) rfl
  rw [LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply, ← mesonDifferential_lift,
    localDifferential_operator hd hG hq g' hF.join rfl hN] at h2
  exact h2

/-- **The values of `Q^f` are local operators with mesons**, with coefficients. -/
theorem mesonDifferential_mem_operators {x : Words G.odd H} (hx : x ∈ mesonOperators G.odd q f H) :
    mesonDifferential hd hG hq g x ∈
      LinearMap.range ((mesonOperators G.odd q f H).subtype.rTensor (Coeff A R)) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx
  | mem x hx =>
    rcases hx with rfl | ⟨O, -, rfl⟩
    · rw [mesonDifferential_one]
      exact zero_mem _
    · rw [mesonDifferential_lift]
      exact toMesonOperators_mem (localDifferential_mem_localOperators hd hG hq (Submodule.subset_span (.inr ⟨_, rfl⟩)))

/-- The coefficients of `Q^f(x)` are in the ideal of the parameters. -/
theorem mesonDifferential_mem {x : Words G.odd H} (hx : x ∈ mesonOperators G.odd q f H) :
    mesonDifferential hd hG hq g x ∈ (Coeff.ideal A P).baseChange (Words G.odd H) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_of_tower_mem _ z hx
  | mem x hx =>
    rcases hx with rfl | ⟨O, -, rfl⟩
    · rw [mesonDifferential_one]
      exact zero_mem _
    · rw [mesonDifferential_lift]
      exact toMesonOperators_mem_ideal P (localDifferential_mem hd hG hq g.lift (Submodule.subset_span (.inr ⟨_, rfl⟩)))

/-! ## The linear part of the vector field -/

variable {g} in
/-- **M4 (c) with mesons: `Q^f` is the linear part of the vector field in the presence of a field `s` without pairing.**
To any theory let an even field `s` be added, which has no pairing, and whose rows and columns have a type `a ≠ f`. Let
`O` be a product of mesons and closed words of the theory. The coefficient of `θ` in the vector field `η^f_∞` at
`g + θ ∫ O [s] c` is `(-1)^(H+T+1)` times `∫ Q^f(O) [s] c`, where `Q^f` is the operator of the coupling `g` of the given
theory. Here `∫` is the class modulo total derivatives, and `θ` is written to the right of all other factors. The
coefficient `c` does not contain `ν_f` and has the right parity. It need not be in the ideal of the parameters. -/
theorem coeff_mesonEta_lift {a : A} (ha : a ≠ f)
    {g' : MesonSpace (addType q a) f (addField G) P.extend (H + T)} {O : TraceWord q H} (hO : O.Mesonic f) {t : ℕ}
    {c : Coeff A R} (h1 : (-1 : ℂ) ^ (O.degree G.odd + t) = (-1) ^ (H + T + 1))
    (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) (h3 : Coeff.atOne f c = c)
    (hg' : g'.val = (Coeff.mapBy (base P.parity).toLinearMap).lTensor _ ((liftInteraction G).rTensor _ g.val) +
      (-1 : ℂ) ^ (H + T + 1) • (Coeff.mapBy (timesTheta P)).lTensor _ (smearAdded G (O.operator G.odd) ⊗ₜ[ℂ] c)) :
    (Coeff.mapBy (coeff P.parity)).lTensor _
        (mesonEta hd (addField_compatible hG) (addField_opposite hq a) g').val =
      (-1 : ℂ) ^ (H + T + 1) • (smearAdded G).rTensor _ ((LinearMap.mulRight ℂ c).lTensor _
        (mesonDifferential hd hG hq g (O.operator G.odd))) := by
  have he : (fun b => b + (if a = f then 1 else 0) - 1) = fun b => b - 1 := by rw [ite_eq_right ha]; rfl
  obtain ⟨z, hz, hz'⟩ := exists_added hd hG hq a g.lift (O.join f) (c := Coeff.unfold f c) h1 (by
    rw [Coeff.parity_specialize, h2, map_smul])
  have h4 : z.mesons f = g' := Subtype.ext (by
    change toMesons (addType q a) f z.val = g'.val
    rw [hz, hg', map_add, map_smul, toMesons_mapBy, toMesons_mapBy, toMesons_lift,
      toMesons_smear a (operator_mem_operatorsWith _ _), he, show toMesons q f g.lift.val = g.val from
        congrArg Subtype.val g.lift_mesons, TraceWord.toMesonOperators_operator, hO.cut_join, O.join_flavourWords,
      Coeff.loop_zero, one_mul, Coeff.fold_unfold h3]
    rfl)
  rw [← h4, mesonEta_mesons, mesonDifferential_lift]
  refine (toMesons_mapBy (q := addType q a) (f := f) (coeff P.parity) _).symm.trans ((congrArg _ hz').trans ?_)
  rw [map_smul, toMesons_smear a (lTensor_mem_operatorsWith _ (localDifferential_mem_localOperators hd hG hq
    (Submodule.subset_span (.inr ⟨_, rfl⟩)))), he, cutOperators_mulRight, Coeff.fold_unfold h3]

end Differential

end HTProof.Uniform
end
