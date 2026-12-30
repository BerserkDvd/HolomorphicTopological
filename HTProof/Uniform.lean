module

public import HTProof.Uniform.AddedField
public import HTProof.Uniform.DefectGenusOrder
public import HTProof.Uniform.DefectMaster
public import HTProof.Uniform.DefectOrdered
public import HTProof.Uniform.DefectPlanarLimit
public import HTProof.Uniform.DefectSpectators
public import HTProof.Uniform.LoopNumbers
public import HTProof.Uniform.MesonDefectOrders
public import HTProof.Uniform.MesonDefectSurfaces
public import HTProof.Uniform.MesonOperatorSquare
public import HTProof.Uniform.MesonSpectators
public import HTProof.Uniform.SingletDefectGenus
public import HTProof.Uniform.SingletDefectSource
public import HTProof.Uniform.SingletDefectSurfaces
public import HTProof.Uniform.SingletMesonDefectEta
public import HTProof.Uniform.SingletOperators
public import HTProof.Uniform.SuperDefectAction
public import HTProof.Uniform.SuperDefectMesons
public import HTProof.Uniform.SuperDefectSinglets
public import HTProof.Uniform.Walls

/-!
# One theory for all sizes of the matrices

Layer D, for section 8 of `SPEC.md`. The theorems are available with `import HTProof.Uniform`. The fields `φ_i` of a
free theory `G` become matrices, whose indices have types `a ∈ A`. The interactions are combinations of products of
traces. They are written with cyclic words in place of the traces, so that one coupling `g` stands for the couplings for
all sizes of the matrices.

**Definitions.**

* `q : Types ι A` gives the types `q.src i` of the rows and `q.tgt i` of the columns of the field `φ_i`. Only fields
  with opposite types are paired, `Opposite q G`. For one type of indices this is always true.
* `G.matrices q τ` is the theory of the matrix entries, for a finite set `I` of indices with the types `τ : I → A`
  (`Uniform/Matrices.lean`). There are `sizes τ a` indices of the type `a`.
* `Coeff A R` is the algebra of the polynomials in `ħ²` and the `ν_a` over the algebra `R` of parameters
  (`Uniform/Coefficients.lean`). The variable `ν_a` stands for the empty word, that is, for the trace of the unit matrix
  of the type `a`.
* `Space q G P d` is the space of the interactions of the parity `d`: sums of products of closed words with coefficients
  in `Coeff A R` over the ideal of `P`, modulo total derivatives. The uniform couplings are those with `d = H + T`. On a
  defect they are `DefectSpace q q' G A P` (`Uniform/Eta.lean`, `DefectEta.lean`). The words, the combinations of
  products of closed words, and the types of the letters on a defect are in `Words.lean`, `Couplings.lean` and
  `DefectFields.lean`.
* `g.ev τ ħ he` is the value of `g`, a coupling of `G.matrices q τ` for the even loop parameter `ħ`. A product of `b`
  words with the coefficient `c` becomes `ħ^(b-1)` times the product of the traces, and in `c` the variable `ν_a`
  becomes `ħ N_a` (`value_words` in `Uniform/Values.lean`). On a defect it is `δ.ev τ ħ he`.
* `eta hd hG hq g` and `defectEta hd hc hA hq hq' g δ` are the vector fields `η_∞` and `η_(Y,∞)`.
* `g.actionAt φ L λ k b` and `defectActionAt g δ φ ψ L λ k b` are the parts of the effective action of the genus `k`
  with `b` traces, where `λ_a` is in the place of `ν_a`. The parts of the left side of the master equation are
  `g.anomalyAt φ L λ k b` and `defectAnomalyAt g δ φ ψ L λ k b`.

**Theorems.** The names in parentheses are those for a theory with one defect, statement M6.

* M1, the sum over the matrix indices for one matching: `sum_indices`, `genus_count`, `genus_eq`. With the operator of
  the graph and with the coefficients it is `value_bracket` (`value_defectTerm`).
* M2, the vector field: `eta_ev` and `eta_unique` (`defectEta_ev`, `defectEta_unique`). It is the sum over the graphs
  for every presentation by words, `eta_eq` (`defectEta_eq`, `defectEta_eq_ordered`). Its square is zero, `eta_square`
  (`defectEta_square`). Its zeros are the couplings which define a theory for all sizes, `solution_iff`
  (`defectSolution_iff`).
* M3, the effective action: `action_ev_genus` (`defectAction_ev_genus`), and with a cutoff `regulated_ev_genus`
  (`defectRegulated_ev_genus`). Statements D2 to D4 for each genus and number of traces are `tendsto_actionAt`,
  `tendsto_anomalyAt`, `actionAt_small`, `anomalyAt_variation` and `eta_eq_zero_iff_anomalyAt`
  (`tendsto_defectActionAt`, `tendsto_defectAnomalyAt`, `defectActionAt_small`, `defectAnomalyAt_variation`,
  `defectEta_eq_zero_iff_anomalyAt`). The planar limit is `tends_action`, `tends_anomaly` (`tends_defectAction`,
  `tends_defectAnomaly`): for test fields in a block of a fixed size, `N → ∞` and `ħ = λ/(N + 1)`, the effective action
  tends to its part with genus zero and one trace.
* M4 (a), genus by genus: `eta_genus_zero`, `planarDerivative_hasDerivAt`, `eta_genus`, `eta_eq_zero_iff_genus`
  (`defectEta_genus_zero`, `planarDefectDerivative_hasDerivAt`, `defectEta_genus`, `defectEta_eq_zero_iff_genus`).
* M4 (b), spectators: `activeWords_le` (`activeWords_le_defect`, `activeWords_le_single`). For a graph with several
  vertices on the defect the bound can fail at a vertex in the bulk, `exists_bulk_vertex`. The integrals of these
  examples are zero if a topological direction is normal to the defect. If there are at least two such directions, the
  bound holds for all terms of the vector field: for the graphs with vertices of both kinds by
  `activeWords_le_of_defectTerm`, and for those with all vertices on the defect by `activeWords_le`.
* M4 (c), local operators. `localDifferential hd hG hq g` is the operator `Q` of `g` on the local operators, with
  nothing divided out. It is the sum over the graphs with the local operator at one vertex, for every presentation of
  `g` by words (`localDifferential_operator`). In genus zero it is an odd derivation of the algebra of cyclic words
  (`localDifferential_genus_zero`). It is the BRST operator: add to the theory an even field `s` without pairing. The
  linear part of the vector field in the direction `∫ s O` is `∫ s Q(O)` (`coeff_eta_lift`), and the same is true in the
  theories of the matrix entries of all sizes (`variation_lift`). If `η_∞(g) = 0`, then `Q` squares to zero
  (`localDifferential_square`). For couplings which are a small even parameter times a sum of single traces with
  complex coefficients, `localDifferential_traces` gives the possible numbers of traces and of factors `ν_a` for each
  number of loops.
* M5, the values determine a uniform coupling: `Space.ext_ev` (`DefectSpace.ext_ev`).
* D13, a wall between two couplings `g₀` and `g₁` of the bulk with the same free fields. Choose some of the fields, for
  example the momenta, such that the other fields are not paired with each other. If each term of `g₀` contains at most
  one of the chosen fields, and the terms of `g₁ - g₀` and of the coupling `δ` of the wall contain none of them, the
  vector field on the coupling of the wall is `wallEta g₀ g₁ δ`, the restriction of `g₁ - g₀` up to a sign plus
  `η_(Y,∞)(g₀, δ)` (`wallEta_ev`). Its zeros, with those of `η_∞` in the bulk, are the walls which define a theory for
  all sizes (`wallSolution_iff`).
* In examples the entries of the matrices have other names. The values of the vector fields for these names are
  `TraceFamily.Good.eta_value` in the bulk, `defectEta_value` and `wallEta_value`.
* M7, supermatrices. The types of the indices are divided into even and odd types, by maps `r : B → A` and
  `ϖ : B → Bool`. The theory `G.supermatrices q r ϖ` has the blocks of the fields `φ_i` as its fields, and `g.super r ϖ`
  is the coupling `S(g)`, in which every word is replaced by its supertrace (`superMap_words`). The vector field at
  `S(g)` is `S(η_∞(g))` (`eta_super`). So a zero `g` gives theories for supermatrices of all sizes (`solution_super`). A
  closed index line has the value `ħ (N - M)` for `𝔤𝔩(N|M)` (`value_superCoeff_empty`, `superSize_gl`), and only this
  number enters the effective action (`actionAt_super_congr`, `anomalyAt_super_congr`, `superParameter_gl`). With a
  defect these are `defectEta_super`, `defectSolution_super`, `defectActionAt_super_congr` and
  `defectAnomalyAt_super_congr`.
* M8, fields without indices. The fields of a type `o` with one index are the singlets (`SingletType q o`), words of one
  letter. Uniform couplings with singlets are `SingletSpace q o G P d`, on a defect `SingletDefectSpace q q' o G A P`.
  The value `g.ev τ κ hκ` has the factor `κ²` for a trace, `κ` for a singlet and `1/κ²` in front, where `κ² = ħ`, and no
  negative power of `κ` (`singletValue_product`). For one matching the powers add up (`exponent_matching`). The vector
  fields `singletEta g` and `singletDefectEta g δ` are `η_∞` and `η_(Y,∞)` at `ν_o = 1`. The following statements hold
  with these changes, again with the names for a defect in parentheses.
  - M2 and M5: `singletEta_ev`, `singletEta_unique`, `singletEta_eq`, `singletEta_square`, `singletSolution_iff`,
    `SingletSpace.ext_ev` (`singletDefectEta_ev`, `singletDefectEta_unique`, `singletDefectEta_eq`,
    `singletDefectEta_eq_ordered`, `singletDefectEta_square`, `singletDefectSolution_iff`, `SingletDefectSpace.ext_ev`).
  - M3 with D2 to D4, for each genus, number of words, number of singlets and power of the `ν_a`:
    `singletAction_ev_parts`, `singletRegulated_ev_parts`, `tendsto_actionPart`, `tendsto_anomalyPart`,
    `actionPart_small`, `anomalyPart_variation`, `singletEta_eq_zero_iff_parts` (`singletDefectAction_ev_parts`,
    `singletDefectRegulated_ev_parts`, `tendsto_singletDefectActionPart`, `tendsto_singletDefectAnomalyPart`,
    `singletDefectActionPart_small`, `singletDefectAnomalyPart_variation`, `singletDefectEta_eq_zero_iff_parts`).
  - M4: `singletEta_genus_zero`, `singletPlanarDerivative_hasDerivAt`, `singletEta_genus`,
    `singletEta_eq_zero_iff_genus`, `singlet_spectators` (`singletDefectEta_genus_zero`,
    `singletPlanarDefectDerivative_hasDerivAt`, `singletDefectEta_genus`, `singletDefectEta_eq_zero_iff_genus`,
    `singlet_spectators_defect`, `singlet_spectators_single`, `singlet_spectators_defectTerm`), and for local operators
    `singletDifferential_operator`, `singletDifferential_genus_zero`, `coeff_singletEta_lift`, `singletVariation_lift`,
    `singletDifferential_square`.
  - The source `[s] ⊗ ν_a` of a singlet on a stack of `N_a` branes has the value `κ N_a s`, and it can have a finite
    coefficient (`singletSource_mem`, `singletSource_ev`).
  - With M7, supermatrices together with singlets: `singletEta_super`, `singletSolution_super`
    (`singletDefectEta_super`, `singletDefectSolution_super`).
* M9, fundamental fields and mesons. Let `f` be a type with exactly one index. The fundamental fields are the matrices
  with one type `f`, and a flavour is a part of the label of the field. A closed word in which exactly one letter has
  rows of the type `f` is a meson, for example `q̄ w q`. Uniform couplings with mesons are `MesonSpace q f G P d`, on a
  defect `MesonDefectSpace q q' f G A P`. Here the first variable of `Coeff A R` is `ħ` and not `ħ²`. All mesons of a
  product together have the factor `ħ` of one trace in the value `g.ev τ ħ he` (`mesonValue_product`). The map `Φ` of
  `SPEC.md`, which cuts the words into mesons, is `Space.mesons f` (`DefectSpace.mesons f`). It is surjective
  (`mesons_surjective`, `defectMesons_surjective`), and it does not change the values (`Space.mesons_ev`,
  `DefectSpace.mesons_ev`). The vector fields are `mesonEta g` and `mesonDefectEta g δ`. The following statements hold
  with these changes, again with the names for a defect in parentheses.
  - M2 and M5: `mesonEta_ev`, `mesonEta_unique`, `mesonEta_mesons`, `mesonEta_eq`, `mesonEta_square`,
    `mesonSolution_iff`, `MesonSpace.ext_ev` (`mesonDefectEta_ev`, `mesonDefectEta_unique`, `mesonDefectEta_mesons`,
    `mesonDefectEta_eq`, `mesonDefectEta_eq_ordered`, `mesonDefectEta_square`, `mesonDefectSolution_iff`,
    `MesonDefectSpace.ext_ev`). For one graph see `toMesons_bracketTerm` (`toMesons_defectTerm`). The powers of `ħ` add
    up (`mesonOrder_matching`).
  - M3 with D2 to D4, for each power of `ħ`, number of words, number of mesons and power of the `ν_a`:
    `mesonAction_ev_parts`, `mesonRegulated_ev_parts`, `tendsto_mesonActionPart`, `tendsto_mesonAnomalyPart`,
    `mesonActionPart_small`, `mesonAnomalyPart_variation`, `mesonEta_eq_zero_iff_parts` (`mesonDefectAction_ev_parts`,
    `mesonDefectRegulated_ev_parts`, `tendsto_mesonDefectActionPart`, `tendsto_mesonDefectAnomalyPart`,
    `mesonDefectActionPart_small`, `mesonDefectAnomalyPart_variation`, `mesonDefectEta_eq_zero_iff_parts`).
  - M4: `mesonEta_order_zero`, `leadingDerivative_hasDerivAt`, `mesonEta_order`, `mesonEta_eq_zero_iff_order`,
    `meson_spectators`, `meson_spectators_order_zero` (`mesonDefectEta_order_zero`,
    `leadingDefectDerivative_hasDerivAt`, `mesonDefectEta_order`, `mesonDefectEta_eq_zero_iff_order`,
    `meson_spectators_defect`, `meson_spectators_single`, `meson_spectators_defectTerm`), and for local operators
    `mesonDifferential_mesons`, `mesonDifferential_operator`, `coeff_mesonEta_lift`, `mesonVariation_lift`,
    `mesonDifferential_square`. Here the rows and columns of the additional field `s` have a type `a ≠ f`. It is not
    stated that the operator is a derivation in the order zero, because the powers of `ħ` can change in products with
    further mesons.
  - With M7, supermatrices with fundamental fields: `mesonEta_super`, `mesonSolution_super` (`mesonDefectEta_super`,
    `mesonDefectSolution_super`).
  - With M8, singlets and mesons for two types with one index each: `singletMesonValue_product`,
    `singletMesons_surjective`, `SingletSpace.mesons_ev`, `singletMesonEta_ev`, `singletMesonEta_unique`,
    `singletMesonEta_mesons`, `singletMesonEta_eq`, `singletMesonEta_square`, `singletMesonSolution_iff`,
    `SingletMesonSpace.ext_ev` (`singletDefectMesons_surjective`, `SingletDefectSpace.mesons_ev`,
    `singletMesonDefectEta_ev`, `singletMesonDefectEta_unique`, `singletMesonDefectEta_mesons`,
    `singletMesonDefectEta_eq`, `singletMesonDefectEta_square`, `singletMesonDefectSolution_iff`,
    `SingletMesonDefectSpace.ext_ev`). The bound of M4 (b) is again `meson_spectators`, with a defect
    `meson_spectators_defect`, `meson_spectators_single` and `meson_spectators_defectTerm`, because a singlet is a word
    without the type `f`.

The proofs use the theorems of `HTProof.Bulk` and `HTProof.Defect` for the theory of the matrix entries, for each finite
set of indices, together with M1 and M5. No integral is computed or estimated here. Examples for all `N` at once are
Chern–Simons theory of `𝔤𝔩_N` in `Examples/UniformChernSimons.lean` and, with loops, quiver gauge theories in
`Examples/Quivers/`: the anomaly on `ℂ^H` and the exact condition on the quiver in `Anomaly.lean`, theories which
satisfy it in `Theories.lean`, the BRST differential for each number of loops in `LocalOperators.lean`, quarks with one
index of the flavour type in `Mesons.lean`, chiral matter on a surface in `SurfaceTheory.lean` and `Levels.lean`, and
interfaces at which the Chern–Simons level jumps in `Interface.lean`. A gauge field of `𝔲(1)` which couples to `N × N`
matrices is in `Examples/UniformPhoton.lean`.
-/
