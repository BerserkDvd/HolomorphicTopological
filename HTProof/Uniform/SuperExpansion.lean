module

public import HTProof.Uniform.GenusAction
public import HTProof.Uniform.SuperEta

/-!
# The sums over connected graphs for supermatrices

Layer F, for statement M7 of `SPEC.md`, section 8. For a family of products of closed words the formal sum of Feynman
integrals of `Expansion.lean` is written here with supertraces of the test field in place of the traces
(`TraceFamily.superExpansion`). The coefficients are polynomials in `ħ²` and the `ν_a`. By `expansion_super` the formal
sum for the words in the blocks is the image of this one under the homomorphism `S` of the coefficients, which maps
`ν_a` to the sum of the `(-1)^(ϖ β) ν_β` with `r β = a`.

If parameters `λ_β` are inserted for the `ν_β`, the image under `S` depends only on the sums of the `(-1)^(ϖ β) λ_β`
with `r β = a` (`superParameter`, `partAt_super`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (Typed)
open scoped Classical

variable {ι ν A B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {q : Types ι A} {r : B → A} {ϖ : B → Bool} {H T n : ℕ}

/-! ## The parts by genus and number of traces -/

section Parts

variable {V : Type} [AddCommGroup V] [Module ℂ V] (P : Parameters R)

variable (r ϖ) in
/-- **The sums of parameters which enter in the theory of supermatrices**: the sum of the `(-1)^(ϖ β) λ_β` over the
types `β` with `r β = a`. For `𝔤𝔩(N|M)` and `λ = ħ N` for the even and `ħ M` for the odd type this is `ħ (N - M)`. -/
def superParameter (l : B → {x : R // P.parity x = x}) (a : A) : {x : R // P.parity x = x} :=
  ⟨∑ β with r β = a, paritySign (parityBit (ϖ β)) • (l β).1, by
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [map_smul, (l β).2]⟩

/-- The homomorphism of the variables on polynomials in the `ν_a`. -/
theorem superVariables_rename (f : MvPolynomial A ℂ) : superVariables r ϖ (MvPolynomial.rename some f) =
    MvPolynomial.rename some (MvPolynomial.aeval
      (fun a => ∑ β with r β = a, paritySign (parityBit (ϖ β)) • (MvPolynomial.X β : MvPolynomial B ℂ)) f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f a hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X, superVariables,
      MvPolynomial.aeval_X, Option.elim_some, map_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => ?_)
    rw [map_smul, MvPolynomial.rename_X]

variable (R r ϖ V) in
/-- The homomorphism `S` of the coefficients, for functions of the number of traces. -/
def superWords : (ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] (ℕ →₀ V ⊗[ℂ] Coeff B R) :=
  Finsupp.mapRange.linearMap ((superCoeff R r ϖ).toLinearMap.lTensor V)

/-- The homomorphism `S` on a power of `ħ²` times a polynomial in the `ν_a`. -/
theorem superCoeff_monomial (j : ℕ) (f : MvPolynomial A ℂ) (x : R) :
    superCoeff R r ϖ ((MvPolynomial.X none ^ j * MvPolynomial.rename some f) ⊗ₜ[ℂ] x) =
      (MvPolynomial.X none ^ j * MvPolynomial.rename some (MvPolynomial.aeval (fun a => ∑ β with r β = a,
        paritySign (parityBit (ϖ β)) • (MvPolynomial.X β : MvPolynomial B ℂ)) f)) ⊗ₜ[ℂ] x := by
  rw [superCoeff_tmul, map_mul, map_pow, superVariables_rename]
  refine congrArg (fun z => (z ^ j * _) ⊗ₜ[ℂ] x) ?_
  rw [superVariables, MvPolynomial.aeval_X]
  rfl

/-- The value of the image of a polynomial in the `ν_a`. -/
theorem aeval_superParameter (l : B → {x : R // P.parity x = x}) (f : MvPolynomial A ℂ) :
    MvPolynomial.aeval (boundaryPoint P l) (MvPolynomial.aeval (fun a => ∑ β with r β = a,
      paritySign (parityBit (ϖ β)) • (MvPolynomial.X β : MvPolynomial B ℂ)) f) =
        MvPolynomial.aeval (boundaryPoint P (superParameter r ϖ P l)) f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f a hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_sum]
    refine congrArg (_ * ·) (Subtype.ext ?_)
    refine (map_sum (Subalgebra.center ℂ R).val _ _).trans (Finset.sum_congr rfl fun β _ => ?_)
    rw [map_smul, MvPolynomial.aeval_X]
    rfl

/-- The value at the parameters `λ_β` of a coefficient of a power of `ħ²`, for an image under `S`. -/
theorem genusParts_super (l : B → {x : R // P.parity x = x}) (k : ℕ) (c : Coeff A R) :
    Boundary.at P l (Coeff.genusParts (superCoeff R r ϖ c) k) =
      Boundary.at P (superParameter r ϖ P l) (Coeff.genusParts c k) := by
  let u : Coeff A R →ₗ[ℂ] R := ((Boundary.at P l).toLinearMap.comp ((Finsupp.lapply k).comp
    Coeff.genusParts.toLinearMap)).comp (superCoeff R r ϖ).toLinearMap
  let v : Coeff A R →ₗ[ℂ] R := (Boundary.at P (superParameter r ϖ P l)).toLinearMap.comp ((Finsupp.lapply k).comp
    Coeff.genusParts.toLinearMap)
  have h : u = v := Coeff.ext_genus fun j f x => by
    change Boundary.at P l (Coeff.genusParts (superCoeff R r ϖ ((MvPolynomial.X none ^ j *
      MvPolynomial.rename some f) ⊗ₜ[ℂ] x)) k) = Boundary.at P (superParameter r ϖ P l) (Coeff.genusParts
        ((MvPolynomial.X none ^ j * MvPolynomial.rename some f) ⊗ₜ[ℂ] x) k)
    rw [superCoeff_monomial, Coeff.genusParts_tmul, Coeff.genusParts_tmul, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hj : j = k
    · rw [ite_eq_left hj, ite_eq_left hj, Boundary.at_tmul, Boundary.at_tmul, aeval_superParameter]
    · rw [ite_eq_right hj, ite_eq_right hj, map_zero, map_zero]
  exact LinearMap.congr_fun h c

/-- **The parts of an image under `S`** at the parameters `λ_β` are the parts at the sums `superParameter`. -/
theorem partAt_super (l : B → {x : R // P.parity x = x}) (k b : ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    partAt P l k b (superWords R r ϖ V y) = partAt P (superParameter r ϖ P l) k b y := by
  rw [partAt_apply, partAt_apply]
  change (Boundary.at P l).toLinearMap.lTensor V
    (genusExpansion ((superCoeff R r ϖ).toLinearMap.lTensor V (y b)) k) = _
  generalize y b = z
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, Finsupp.add_apply, h, h']
  | tmul v c =>
    rw [LinearMap.lTensor_tmul, genusExpansion_apply, genusExpansion_apply, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul]
    exact congrArg (v ⊗ₜ[ℂ] ·) (genusParts_super P l k c)

end Parts

/-! ## The terms of the graphs with supertraces -/

section Terms

variable {I μ σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] {τ : I → B} (G : PairingData ι H T)
  {F : PairingData ν H T} {q' : Types ν B} {o : μ → Bool} (e : SuperNames q r ϖ G.odd F.odd q')
  (E : Names q' τ F.odd o) (φ : TestField o H T σ J)

/-- **The term of a matching with supertraces.** It is the term of `surfaceTerm`, where the remaining letters are
evaluated on the test field `φ` for the entries of the supermatrices, in the supertraces of the new words: the sum over
the types of the indices and over the indices, with the signs `traceSign`. -/
def superSurfaceTerm (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : Expansion H T σ (Coeff A R) :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (labels (lists x))) (G.fields.coeff (labels (lists x))) p •
      traceSum (labels (lists x) ∘ freeLabel p) (newWords p (nextAll x)) fun z : Fin _ → Entry q r =>
        traceSign ϖ G.odd (newWords p (nextAll x)) z •
          traceSum (e.name ∘ z) (newWords p (nextAll x)) fun y =>
            φ.edgePolynomial (E.name ∘ y) (freeOwner p) (graph p)
              (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ) hp.2 hp.1
                (differences _ _ _ (arrange p (tensorJets (jets (lists x)))))
  else 0

variable {G}

/-- The integral of a product of closed words without edges, with supertraces. -/
def superVertexSum (X : TraceWord q H) (c : Coeff A R) : Expansion H T σ (Coeff A R) :=
  traceSum X.label X.next fun z : Fin _ → Entry q r => traceSign ϖ G.odd X.next z •
    traceSum (e.name ∘ z) X.next fun y => φ.vertexTerm c ⟨X.len, X.pos, E.name ∘ y, X.jet⟩

/-- **The formal sum over the connected graphs with supertraces**, as a function of the number of the supertraces. -/
def TraceFamily.superExpansion (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    ℕ →₀ Expansion H T σ (Coeff A R) :=
  s 0 • ∑ i, Finsupp.single (f.word i).words (superVertexSum e E φ (f.word i) (f.coeff i)) +
    ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ u : Fin (k + 2) → f.Index,
      ∑ p, Finsupp.single (cycleCount (newWords p (nextAll (f.word ∘ u))))
        (s p.val.card • superSurfaceTerm G e E φ (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p)

/-- **M7 for the terms without edges.** -/
theorem sum_vertexSum (X : TraceWord q H) (c : Coeff A R) : ∑ y : Typed r (q.src ∘ X.label),
    vertexSum E φ (X.super e y) (traceSign ϖ G.odd X.next (entries X.closed y) • superCoeff R r ϖ c) =
      mapSum (superCoeff R r ϖ).toLinearMap (superVertexSum e E φ X c) := by
  rw [superVertexSum, traceSum_closed X.closed, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul]
  refine Eq.trans ?_ (congrArg (_ • ·) (traceSum_map _ _ (mapSum (superCoeff R r ϖ).toLinearMap).toAddMonoidHom
    _).symm)
  rw [← traceSum_smul]
  refine congrArg (traceSum _ _) (funext fun z => ?_)
  change φ.vertexTerm _ _ = _ • mapSum _ (φ.vertexTerm c _)
  rw [vertexTerm_coefficient, vertexTerm_coefficient φ _ c, mapSum_coefficientMap, map_smul]
  rfl

/-- **M7 for the terms of a matching.** The terms of a matching for the words in the blocks, with the signs of the
supertraces, summed over the types of all indices, are the image under `S` of the term with supertraces. -/
theorem sum_surfaceTerm (he : e.Respects) (hq : Opposite q G) (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Coeff A R) (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed r (q.src ∘ (x v).label), surfaceTerm F E φ (fun v => (x v).super e (y v)) t
      (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) p =
        mapSum (superCoeff R r ϖ).toLinearMap (superSurfaceTerm G e E φ x t c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [superSurfaceTerm, dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hp
  let a := labels (lists x)
  let nx := nextAll x
  let U := differences _ _ _ (arrange p (tensorJets (jets (lists x))))
  let C := superCoeff R r ϖ (collect (degree G.odd ∘ lists x) t c Finset.univ)
  -- the formal sum for given remaining entries, as a function of the coefficient
  let S (y : Fin (unused p).card → Entry q' τ) : Expansion H T σ ℂ :=
    φ.edgePolynomial (E.name ∘ y) (freeOwner p) (graph p) (1 : ℂ) hp.2 hp.1 U
  let Φ (z : Fin (unused p).card → Entry q r) : MvPolynomial (Option B) ℂ →ₗ[ℂ] Expansion H T σ (Coeff B R) :=
    ∑ y : {y : Fin (unused p).card → I // ∀ s, τ (y s) = q'.src ((e.name ∘ z) s) ∧
      τ (y (newWords p nx s)) = q'.tgt ((e.name ∘ z) s)},
        (coefficientMap (S fun s => ⟨((e.name ∘ z) s, y.1 s, y.1 (newWords p nx s)), y.2 s⟩)).comp
          ((LinearMap.mulRight ℂ C).comp ((TensorProduct.mk ℂ _ R).flip 1))
  have hΦ (z m) : Φ z m = traceSum (e.name ∘ z) (newWords p nx) fun y => coefficientMap (S y) ((m ⊗ₜ[ℂ] 1) * C) := by
    rw [LinearMap.sum_apply]
    rfl
  let term (b : Fin (JetWord.size (lists x)) → ν) (z : Coeff B R) : Expansion H T σ (Coeff B R) :=
    wickFactor (oddPlaces F.odd b) (F.fields.coeff b) p • traceSum (b ∘ freeLabel p) (newWords p nx) fun y =>
      φ.edgePolynomial (E.name ∘ y) (freeOwner p) (graph p) (surface p nx q' b R * z) hp.2 hp.1 U
  have h1 (y : ∀ v, Typed r (q.src ∘ (x v).label)) : surfaceTerm F E φ (fun v => (x v).super e (y v)) t
      (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) p =
        (∏ v, traceSign ϖ G.odd (x v).next (entries (x v).closed (y v))) •
          (signs (oddPlaces (blockOdd ϖ G.odd) (entries (closed_nextAll x) (joinIndices x y)))
              (grouped (owner (lists x))) (grouped (rankOf p)) *
            ∏ d ∈ p.val, F.pair (e.name (entries (closed_nextAll x) (joinIndices x y) (ofLex d).1))
              (e.name (entries (closed_nextAll x) (joinIndices x y) (ofLex d).2))) •
            Φ (entries (closed_nextAll x) (joinIndices x y) ∘ freeLabel p) (surfacePolynomial p nx (superTypes q r)
              (entries (closed_nextAll x) (joinIndices x y))) := by
    let b := entries (closed_nextAll x) (joinIndices x y)
    refine (dite_eq_left hp).trans ?_
    refine Eq.trans (b := term (e.name ∘ b)
      ((∏ v, traceSign ϖ G.odd (x v).next (entries (x v).closed (y v))) • C)) ?_ ?_
    · refine congrArg₂ term (labels_super e x y) ?_
      refine (collect_super e x y t _).trans ((collect_scalars _ _ _ _).trans ?_)
      exact congrArg (_ • ·) (collect_map _ _ _ _ _).symm
    · have h2 : oddPlaces F.odd (e.name ∘ b) = oddPlaces (blockOdd ϖ G.odd) b :=
        Finset.filter_congr fun s _ => by rw [Function.comp_apply, e.odd_eq]
      have h3 : ∏ d ∈ p.val, F.fields.coeff (e.name ∘ b) d =
          ∏ d ∈ p.val, F.pair (e.name (b (ofLex d).1)) (e.name (b (ofLex d).2)) :=
        Finset.prod_congr rfl fun d hd => ite_eq_right (p.prop.ordered d hd).ne
      have h4 (z : ℂ) : (traceSum ((e.name ∘ b) ∘ freeLabel p) (newWords p nx) fun w =>
          φ.edgePolynomial (E.name ∘ w) (freeOwner p) (graph p) (surfacePolynomial p nx (superTypes q r) b ⊗ₜ[ℂ] 1 *
            z • C) hp.2 hp.1 U) = z • Φ (b ∘ freeLabel p) (surfacePolynomial p nx (superTypes q r) b) := by
        rw [hΦ, ← traceSum_smul]
        refine congrArg (traceSum _ _) (funext fun w => ?_)
        rw [edgePolynomial_coefficient, mul_smul_comm, map_smul]
      dsimp only [term]
      rw [wickFactor, h2, h3, surface_super, h4, smul_comm]
  refine (Finset.sum_congr rfl fun y _ => h1 y).trans ((sum_blocks x p (fun _ => G.pair)
    (fun _ y z => F.pair (e.name y) (e.name z)) (fun _ => he) (fun _ => hq) Φ).trans ?_)
  have h3 : ∏ d ∈ p.val, G.fields.coeff a d = ∏ d ∈ p.val, G.pair (a (ofLex d).1) (a (ofLex d).2) :=
    Finset.prod_congr rfl fun d hd => ite_eq_right (p.prop.ordered d hd).ne
  have h4 : superCoeff R r ϖ (tupleSurface x p R) = superVariables r ϖ (surfacePolynomial p nx q a) ⊗ₜ[ℂ] 1 :=
    superCoeff_tmul _ _ _ _
  rw [superSurfaceTerm, dite_eq_left hp, map_smul, wickFactor, h3]
  refine congrArg (_ • ·) ?_
  refine Eq.trans ?_ (traceSum_map _ _ (mapSum (superCoeff R r ϖ).toLinearMap).toAddMonoidHom _).symm
  refine congrArg (traceSum _ _) (funext fun z => ?_)
  change _ = mapSum _ (_ • traceSum _ _ _)
  rw [map_smul, hΦ]
  refine congrArg (_ • ·) ?_
  refine Eq.trans ?_ (traceSum_map _ _ (mapSum (superCoeff R r ϖ).toLinearMap).toAddMonoidHom _).symm
  refine congrArg (traceSum _ _) (funext fun w => ?_)
  change _ = mapSum _ (φ.edgePolynomial _ _ _ _ _ _ _)
  rw [edgePolynomial_coefficient, mapSum_coefficientMap, AlgHom.toLinearMap_apply, map_mul (superCoeff R r ϖ), h4]

/-- **M7 for the formal sums over the graphs.** The formal sum for the words in the blocks is the image under `S` of
the formal sum with supertraces. -/
theorem TraceFamily.expansion_super (he : e.Respects) (hq : Opposite q G) (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ)
    (N : ℕ) : (f.super e).expansion E φ s N =
      Finsupp.mapRange.linearMap (mapSum (superCoeff R r ϖ).toLinearMap) (f.superExpansion e E φ s N) := by
  have hs (b : ℕ) (y : Expansion H T σ (Coeff A R)) :
      Finsupp.mapRange.linearMap (mapSum (superCoeff R r ϖ).toLinearMap) (Finsupp.single b y) =
        Finsupp.single b (mapSum (superCoeff R r ϖ).toLinearMap y) :=
    Finsupp.mapRange_single (hf := map_zero (mapSum (superCoeff R r ϖ).toLinearMap))
  rw [TraceFamily.expansion, TraceFamily.superExpansion, map_add, map_smul, map_sum, map_sum]
  refine congrArg₂ (· + ·) (congrArg (s 0 • ·) ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hs, ← sum_vertexSum]
    exact Eq.trans rfl (map_sum (Finsupp.lsingle (R := ℂ) (M := Expansion H T σ (Coeff B R)) (f.word i).words)
      (fun y => vertexSum E φ ((f.word i).super e y) (traceSign ϖ G.odd (f.word i).next (entries (f.word i).closed y) •
        superCoeff R r ϖ (f.coeff i))) Finset.univ).symm
  · rw [map_smul, map_sum]
    refine congrArg (_ • ·) ?_
    refine (sum_tuples (S := fun i => Typed r (q.src ∘ (f.word i).label)) fun u => ∑ p, Finsupp.single
      (cycleCount (newWords p (nextAll ((f.super e).word ∘ u)))) (s p.val.card • surfaceTerm F E φ
        ((f.super e).word ∘ u) ((f.super e).parity ∘ u) ((f.super e).coeff ∘ u) p)).trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    let term (y : ∀ v, Typed r (q.src ∘ (f.word (u v)).label)) (p : Matching (owner (lists (f.word ∘ u)))) :
        ℕ →₀ Expansion H T σ (Coeff B R) := Finsupp.single (cycleCount (newWords p (nextAll (f.word ∘ u))))
      (s p.val.card • surfaceTerm F E φ (fun v => (f.word (u v)).super e (y v)) (f.parity ∘ u)
        (fun v => traceSign ϖ G.odd (f.word (u v)).next (entries (f.word (u v)).closed (y v)) •
          superCoeff R r ϖ (f.coeff (u v))) p)
    refine Eq.trans (b := ∑ y, ∑ p, term y p) rfl (Finset.sum_comm.trans ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hs, map_smul, ← sum_surfaceTerm e E φ he hq (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u) p, Finset.smul_sum]
    exact (map_sum (Finsupp.lsingle (R := ℂ) (M := Expansion H T σ (Coeff B R)) _) _ _).symm

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- The values of the graphs commute with the homomorphism `S` of the coefficients. -/
theorem evaluateSum_super {D : Type} (v : ∀ {S : Type} [Ring S] [Algebra ℂ S], (D →₀ Response σ S) →ₗ[ℂ] Response σ S)
    (hv : ∀ {S S' : Type} [Ring S] [Algebra ℂ S] [Ring S'] [Algebra ℂ S'] (u : S →ₗ[ℂ] S') (y : D →₀ Response σ S),
      v (mapSum u y) = u.lTensor _ (v y)) (y : ℕ →₀ D →₀ Response σ (Coeff A R)) :
    evaluateSum v (Finsupp.mapRange.linearMap (mapSum (superCoeff R r ϖ).toLinearMap) y) =
      superWords R r ϖ (Grassmann σ) (evaluateSum v y) := by
  refine Finsupp.ext fun b => ?_
  exact hv (superCoeff R r ϖ).toLinearMap (y b)

end Terms

end HTProof.Uniform
end
