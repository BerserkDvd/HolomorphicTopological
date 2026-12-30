module

public import HTProof.Uniform.SuperMatching

/-!
# The vector field for supermatrices

Layer D, statement M7 of `SPEC.md`, section 8. Let `S(g)` be the uniform coupling of the blocks of supermatrices for a
uniform coupling `g`, written with supertraces (`Space.super`). By `eta_super` the vector field of the theory of the
blocks at `S(g)` is `S(η_∞(g))`. So if `η_∞(g) = 0`, the values of `S(g)` are theories for all finite sets of indices
(`solution_super`). For `𝔤𝔩(N|M)` these are the theories for all `N` and `M`.

The proof is for one matching of the letters. In the theory of the blocks its terms are summed over the types of all
indices (`sum_blocks`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Pairing.Operator.JetWord (owner labels jets degree place)
open Strings.Lines (Typed)
open scoped Classical

variable {ι ν A B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {q : Types ι A} {r : B → A} {ϖ : B → Bool} {H T n : ℕ}

/-! ## Coefficients with signs -/

omit [Fintype B] in
/-- Complex factors of the coefficients can be written in front of the product. -/
theorem collect_scalars {S : Type} [Ring S] [Algebra ℂ S] (f t : Fin n → ℕ) (z : Fin n → ℂ) (c : Fin n → S) :
    collect f t (fun v => z v • c v) Finset.univ = (∏ v, z v) • collect f t c Finset.univ := by
  have h (l : List (Fin n)) : (l.map fun v => z v • c v).prod = (l.map z).prod • (l.map c).prod := by
    induction l with
    | nil => simp
    | cons v l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, smul_mul_smul_comm]
  rw [collect, collect, h, indices_prod, smul_comm]

/-! ## One matching -/

section Term

variable {odd : ι → Bool} {o : ν → Bool} {q' : Types ν B} (e : SuperNames q r ϖ odd o q')
  (x : Fin (n + 1) → TraceWord q H) (y : ∀ v, Typed r (q.src ∘ (x v).label))

omit [Fintype B] in
/-- The blocks of the letters at all vertices. -/
theorem labels_super : labels (lists fun v => (x v).super e (y v)) =
    e.name ∘ entries (closed_nextAll x) (joinIndices x y) := by
  funext s
  refine place_cases x (P := fun s => labels (lists fun v => (x v).super e (y v)) s =
    e.name (entries (closed_nextAll x) (joinIndices x y) s)) (fun v j => ?_) s
  refine (JetWord.labels_place (lists fun v => (x v).super e (y v)) v j).trans (congrArg e.name (Subtype.ext ?_))
  change ((x v).label j, (y v).1 j, (y v).1 ((x v).next j)) = (labels (lists x) (place (lists x) v j),
    (joinIndices x y).1 (place (lists x) v j), (joinIndices x y).1 (nextAll x (place (lists x) v j)))
  rw [nextAll_place, JetWord.labels_place, joinIndices_place, joinIndices_place]

omit [Fintype B] in
/-- The parities of the products of words in the blocks are those of the products of words. -/
theorem collect_super {S : Type} [Ring S] [Algebra ℂ S] (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → S) :
    collect (degree o ∘ lists fun v => (x v).super e (y v)) t c Finset.univ =
      collect (degree odd ∘ lists x) t c Finset.univ :=
  collect_congr (fun v _ => by
    rw [← paritySign_cast, ← paritySign_cast]
    exact congrArg paritySign ((x v).super_degree e (y v))) fun _ _ => .inr rfl

omit [Fintype B] in
/-- The weight of the surface for the names of the blocks. -/
theorem surface_super {l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l)) (b : Fin l → Entry q r) :
    surface p σ q' (e.name ∘ b) R = surfacePolynomial p σ (superTypes q r) b ⊗ₜ[ℂ] 1 := by
  rw [surface]
  refine congrArg (fun z => (_ * z) ⊗ₜ[ℂ] _) (Finset.prod_congr rfl fun c _ => ?_)
  exact congrArg (fun β => MvPolynomial.X (some β)) (e.src_eq _)

end Term

/-- The operator of a matching without the pairings and without the sign of Koszul. -/
def bareShape {l : ℕ} {w : Fin l → Fin (n + 1)} (T : ℕ) (p : Matching w) (P : Jets (Fin l) H) :
    JetClass (unused p).card H :=
  if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
    diagonal (H + T) (n + 1) • jetClass _ _ (wickJet p T P)
  else 0

omit [Fintype B] in
theorem output_bareShape (G : PairingData ι H T) {l : ℕ} {w : Fin l → Fin (n + 1)} (a : Fin l → ι) (ε : ℂ)
    (p : Matching w) (P : Jets (Fin l) H) : G.output a ε p P =
      (signs (oddPlaces G.odd a) (grouped w) (grouped (rankOf p)) *
        ∏ d ∈ p.val, G.pair (a (ofLex d).1) (a (ofLex d).2)) • ε ^ loops (n + 1) p.val.card • bareShape T p P := by
  rw [output_shape, shape, bareShape]
  split_ifs
  · simp only [smul_smul]
    congr 1
    ring
  · simp only [smul_zero]

section Bracket

variable {G : PairingData ι H T} {F : PairingData ν H T} {q' : Types ν B}

/-- The names of the blocks respect the pairings: the pairing of two blocks in the theory `F` is that of the supertrace
of a product of two matrices. -/
def SuperNames.Respects (e : SuperNames q r ϖ G.odd F.odd q') : Prop :=
  ∀ y z, F.pair (e.name y) (e.name z) =
    if y.1.2.1 = z.1.2.2 ∧ y.1.2.2 = z.1.2.1 then blockSign ϖ G.odd y z * G.pair y.1.1 z.1.1 else 0

omit [Fintype B] in
theorem SuperNames.self_respects (G : PairingData ι H T) :
    (SuperNames.self (q := q) (r := r) ϖ G).Respects (F := G.supermatrices q r ϖ) := fun _ _ => rfl

variable (e : SuperNames q r ϖ G.odd F.odd q') (he : e.Respects) (hq : Opposite q G) (ε : ℂ)
  (x : Fin (n + 1) → TraceWord q H) (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff A R)
include he hq

/-- **M7 for one matching.** The terms of a matching in the brackets of the words in the blocks, with the signs of the
supertraces, summed over the types of all indices, are the image of the term of the matching under `S`. -/
theorem bracketTerm_super (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed r (q.src ∘ (x v).label), bracketTerm F ε (fun v => (x v).super e (y v)) t
      (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) p =
        superMap R e (bracketTerm G ε x t c p) := by
  let a := labels (lists x)
  let σ := nextAll x
  let Q := tensorJets (jets (lists x))
  let C := superCoeff R r ϖ (collect (degree G.odd ∘ lists x) t c Finset.univ)
  let K := ε ^ loops (n + 1) p.val.card • bareShape T p Q
  -- the term of the matching for the remaining blocks and the polynomial of the surface
  let Φ (z : Fin (unused p).card → Entry q r) :
      MvPolynomial (Option B) ℂ →ₗ[ℂ] Classes F.odd H ⊗[ℂ] Coeff B R :=
    (TensorProduct.mk ℂ _ _ (traceClass F.odd H (e.name ∘ z) (newWords p σ) K)).comp
      ((LinearMap.mulRight ℂ C).comp ((TensorProduct.mk ℂ _ R).flip 1))
  let term (b : Fin (JetWord.size (lists x)) → ν) (z : Coeff B R) : Classes F.odd H ⊗[ℂ] Coeff B R :=
    traceClass F.odd H (b ∘ freeLabel p) (newWords p σ) (F.output b ε p Q) ⊗ₜ[ℂ] (surface p σ q' b R * z)
  have h1 (y : ∀ v, Typed r (q.src ∘ (x v).label)) : bracketTerm F ε (fun v => (x v).super e (y v)) t
      (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) p =
        (∏ v, traceSign ϖ G.odd (x v).next (entries (x v).closed (y v))) •
          (signs (oddPlaces (blockOdd ϖ G.odd) (entries (closed_nextAll x) (joinIndices x y)))
              (grouped (owner (lists x))) (grouped (rankOf p)) *
            ∏ d ∈ p.val, F.pair (e.name (entries (closed_nextAll x) (joinIndices x y) (ofLex d).1))
              (e.name (entries (closed_nextAll x) (joinIndices x y) (ofLex d).2))) •
            Φ (entries (closed_nextAll x) (joinIndices x y) ∘ freeLabel p) (surfacePolynomial p σ (superTypes q r)
              (entries (closed_nextAll x) (joinIndices x y))) := by
    let b := entries (closed_nextAll x) (joinIndices x y)
    refine Eq.trans (b := term (e.name ∘ b)
      ((∏ v, traceSign ϖ G.odd (x v).next (entries (x v).closed (y v))) • C)) ?_ ?_
    · refine congrArg₂ term (labels_super e x y) ?_
      refine (collect_super e x y t _).trans ((collect_scalars _ _ _ _).trans ?_)
      exact congrArg (_ • ·) (collect_map _ _ _ _ _).symm
    · have h2 : oddPlaces F.odd (e.name ∘ b) = oddPlaces (blockOdd ϖ G.odd) b :=
        Finset.filter_congr fun s _ => by rw [Function.comp_apply, e.odd_eq]
      dsimp only [term]
      rw [output_bareShape, h2, surface_super, map_smul, mul_smul_comm, tmul_smul, ← smul_tmul']
      rfl
  refine (Finset.sum_congr rfl fun y _ => h1 y).trans ((sum_blocks x p (fun _ => G.pair)
    (fun _ y z => F.pair (e.name y) (e.name z)) (fun _ => he) (fun _ => hq) Φ).trans ?_)
  rw [bracketTerm, output_bareShape, map_smul, ← smul_tmul', map_smul]
  by_cases hz : ∏ d ∈ p.val, G.pair (a (ofLex d).1) (a (ofLex d).2) = 0
  · have h2 : signs (oddPlaces G.odd a) (grouped (owner (lists x))) (grouped (rankOf p)) *
      ∏ d ∈ p.val, G.pair (a (ofLex d).1) (a (ofLex d).2) = 0 := by rw [hz, mul_zero]
    exact (congrArg (· • _) h2).trans ((zero_smul ℂ _).trans ((congrArg (· • _) h2).trans (zero_smul ℂ _)).symm)
  refine congrArg (_ • ·) ?_
  rw [superMap, TensorProduct.map_tmul]
  change _ = superClass H e (traceClass G.odd H (a ∘ freeLabel p) (newWords p σ) K) ⊗ₜ[ℂ] superCoeff R r ϖ _
  by_cases hk : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  swap
  · have hK : K = 0 := by rw [show K = _ • bareShape T p Q from rfl, bareShape, ite_eq_right hk, smul_zero]
    rw [hK, map_zero, map_zero, zero_tmul]
    refine Finset.sum_eq_zero fun z _ => smul_eq_zero_of_right _ ?_
    change traceClass F.odd H _ _ K ⊗ₜ[ℂ] _ = 0
    rw [hK, map_zero, zero_tmul]
  have hc := closed_newWords (closed_nextAll x) fun d hd => hq _ _ (Finset.prod_ne_zero_iff.mp hz d hd)
  have h2 : superCoeff R r ϖ (tupleSurface x p R) = superVariables r ϖ (surfacePolynomial p σ q a) ⊗ₜ[ℂ] 1 :=
    superCoeff_tmul _ _ _ _
  rw [superClass_trace e (Finset.card_pos.mpr hk.2.2) hc, map_mul, h2, traceSum, traceSum, sum_tmul]
  exact Finset.sum_congr rfl fun z _ => smul_tmul' _ _ _

/-- **M7 for the brackets.** -/
theorem bracket_super : ∑ y : ∀ v, Typed r (q.src ∘ (x v).label), bracket F ε (fun v => (x v).super e (y v)) t
    (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) =
      superMap R e (bracket G ε x t c) := by
  let term (y : ∀ v, Typed r (q.src ∘ (x v).label)) (p : Matching (owner (lists x))) :
      Classes F.odd H ⊗[ℂ] Coeff B R := bracketTerm F ε (fun v => (x v).super e (y v)) t
    (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) p
  have h1 (y : ∀ v, Typed r (q.src ∘ (x v).label)) : bracket F ε (fun v => (x v).super e (y v)) t
      (fun v => traceSign ϖ G.odd (x v).next (entries (x v).closed (y v)) • superCoeff R r ϖ (c v)) =
        ∑ p, term y p := rfl
  refine (Finset.sum_congr rfl fun y _ => h1 y).trans (Finset.sum_comm.trans ?_)
  rw [bracket, map_sum]
  exact Finset.sum_congr rfl fun p _ => bracketTerm_super e he hq ε x t c p

omit x t c in
/-- **M7 for families of words.** The sum over the graphs for the words in the blocks is the image under `S` of the sum
over the graphs. -/
theorem TraceFamily.eta_super (f : TraceFamily q H (Coeff A R)) (N : ℕ) :
    (f.super e).eta F ε N = superMap R e (f.eta G ε N) := by
  rw [TraceFamily.eta, TraceFamily.eta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) ?_
  refine (sum_tuples (S := fun i => Typed r (q.src ∘ (f.word i).label)) fun u =>
    bracket F ε ((f.super e).word ∘ u) ((f.super e).parity ∘ u) ((f.super e).coeff ∘ u)).trans ?_
  exact Finset.sum_congr rfl fun u _ => bracket_super e he hq ε (f.word ∘ u) (f.parity ∘ u) (f.coeff ∘ u)

end Bracket

/-! ## Uniform couplings -/

variable {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

variable (r ϖ) in
/-- **M7: the vector field for couplings written with supertraces.** The vector field of the theory of the blocks at
`S(g)` is `S(η_∞(g))`. -/
theorem eta_super (g : Space q G P (H + T)) :
    eta hd (super_compatible ϖ hG) (super_opposite ϖ) (g.super r ϖ) = (eta hd hG hq g).super r ϖ := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  have h1 : (f.super (SuperNames.self (r := r) ϖ G)).sum (G.supermatrices q r ϖ).odd = (g.super r ϖ).val :=
    (f.sum_super _).trans (congrArg _ hg)
  refine Subtype.ext ?_
  rw [eta_eq hd _ _ _ (hf.super (SuperNames.self ϖ G) fun _ h => h) h1 P.nil,
    TraceFamily.eta_super _ (SuperNames.self_respects G) hq]
  exact congrArg _ (eta_eq hd hG hq g hf hg P.nil).symm

theorem Space.super_zero {d : ℕ} : (0 : Space q G P d).super r ϖ = 0 := Subtype.ext (map_zero _)

variable (r ϖ) in
/-- **M7: theories of supermatrices of all sizes.** Let `g` be a uniform coupling with `η_∞(g) = 0`. Then the values of
`S(g)`, the coupling written with supertraces, are theories for all finite sets of indices, whose types `τ` are even or
odd, and for all even `ħ`. -/
theorem solution_super {g : Space q G P (H + T)} (h : eta hd hG hq g = 0) {I : Type} [Fintype I] (τ : I → B) (ħ : R)
    (he : P.parity ħ = ħ) : Bulk.Solution ((G.supermatrices q r ϖ).matrices (superTypes q r) τ) hd
      (matrices_compatible (superTypes q r) τ (super_compatible ϖ hG)) (P.atLoop ħ he)
        ((g.super r ϖ).ev τ ħ he) := by
  refine (solution_iff hd (super_compatible ϖ hG) (super_opposite ϖ) _).mp ?_ I τ ħ he
  rw [eta_super r ϖ hd hG hq, h, Space.super_zero]

end HTProof.Uniform
end
