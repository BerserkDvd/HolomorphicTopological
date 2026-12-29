# Examples with one defect

This note belongs to D8, D9, D12, D13, D21 and D22 of [SPEC.md](../SPEC.md). Each line of the tables is a theorem. The names are in the namespace
`HTProof.Pairing.Examples`, except for the general criteria: `Oriented.…` is in `HTProof.Pairing.Defect`, `DefectData.…`, `FiniteCoupling.…`, `TreeCoupled` and
`defectEta_tree` are in `HTProof.Pairing.Defect.Intrinsic`, and `Defect.Background.…` is in `HTProof`. The modules are in the folder [Examples](../HTProof/Examples): `GaugeDefect`, `ChernSimonsDefect`, `ChiralDefect`,
`LocalOperator`, `FiniteDefect`, `GaugeInterface`, `SourcedLevel`, `SourcedWall`, `ConvertedChernSimons`, `SuperpotentialWall`, `SuperpotentialFactorization` and `LandauGinzburgWall`. Their headers say more. The criteria behind
the tables are in `DefectBasic` and `DefectPoint`. For the use of the theorems see the [guide](Defects.md).

For all dimensions of the bulk and of the defect with `h+t ≥ 1` there is a theory with a nonzero interaction on the defect: a gauge theory of the Heisenberg algebra with matter in
the adjoint representation in the bulk and on the defect (`DefectExamples.coverage` in the [client project](../scripts/DefectExamples/DefectExamples/Dimensions.lean)).

The bulk is `ℂ^(h+r) × ℝ^(t+s)` and the
defect `ℂ^h × ℝ^t`, with `r+s ≥ 1`. The density is `F` in the bulk and `E` on the defect. They define a theory if over every parameter algebra, for every even formal
parameter `x`, `F ⊗ x` and `E ⊗ x` satisfy the two equations `η = 0` and `η_Y = 0` of D8 (`HTProof.Pairing.Defect.Intrinsic.Consistent`). Without fields on the defect the parameters of
`F` and `E` are independent (`HTProof.Pairing.Defect.Oriented.Consistent`). The remarks on the word "theory" in the [other list](Examples.md) apply here too: "iff" is about the densities themselves, and corrections of higher order in `x` are not considered. The names of physical theories are not formalized.

Everywhere `F` defines a theory in the bulk. The Lie algebra `L`, with basis `b_a`, and its representations are finite-dimensional, `c = ∑ c^a b_a` is the ghost or gauge
field, `𝒬 c = ½ [c,c]` and `𝒬 X = [c,X]`. The fields `Y^i` of the defect are even or odd and have momenta `b_i`. The representations and the matrices `ρ` and `σ_n`
preserve these parities, `Str` is the trace over the even `Y^i` minus the trace over the odd ones, and `±` is `(-1)^(r+s)`. "BF" is the gauge theory
`F = ½ b[c,c] + b[c,X] + W` with matter `X` in a representation `V`, always even, and any term `W(c,X)`. "CS" is a theory of Chern–Simons type, `F = ⅙ B([c,c],c)` with a
nondegenerate symmetric invariant form `B` and `H+T` odd, and here always `s ≥ 2`. "iff" marks an equivalence; the other conditions are sufficient.

## A topological direction along the defect, `t ≥ 1`

| `F` | `E` | Condition | Theorem |
| --- | --- | --- | --- |
| BF, CS | `± b[c,Y]`, `Y` in any representation `M` | none | `gaugeDefect_matter`, `gaugeDefect_wilsonLine`, `gaugeDefect_wilsonLine_superpotential`; `chernSimonsDefect_matter`, `chernSimons_wilsonLine` |
| BF, CS | `± ∑ b_i ρ(c)^i_j Y^j` with arbitrary matrices `ρ(b_a)` | iff `ρ` is a representation. For `z ρ_M` with nonabelian image: `z = 0` or `z = 1` | `gaugeDefect_iff`, `gaugeDefect_scaled_iff`; `chernSimonsDefect_iff`, `chernSimonsDefect_scaled_iff` |
| BF, CS | the same `+ λ(c)`, `h+t` odd | iff `ρ` is a representation and `λ([L,L]) = 0` | `gaugeDefect_character_iff`; `chernSimonsDefect_character_iff` |
| BF, CS | the same `+ w(X,Y) + ½ ∑ K_z(c, ∂_z c)`, `h+t` even, only even `Y` in `w`, `z` along the defect. For CS `w(Y)` | `ρ` a representation, `w` and `K_z` invariant. If all `Y` are even: iff, with the symmetric parts of `K_z` | `gaugeDefect_potential`, `gaugeDefect_potential_iff`; `chernSimonsDefect_potential`, `chernSimonsDefect_potential_iff` |
| BF, CS | `± ∑ b_i (ρ(c) + N(X))^i_j Y^j`, `N` exchanges parities. For CS `N` is constant | iff `ρ` is a representation, `N` is equivariant and `N² = 0` | `gaugeDefect_complex_iff`; `chernSimonsDefect_complex_iff` |
| BF, CS | `± ∑ b_i A^i_j Y^j` with `A = ∑_n σ_n(∂^n c)/n!`, a finite sum over multi-indices `n` in the `h+r` holomorphic directions of the bulk | iff `x z^n ↦ σ_n(x)` is a representation of `L[z_1,…,z_(h+r)]` | `gaugeDefect_taylor_iff`, `gaugeDefect_derivative_iff`; `chernSimonsDefect_taylor_iff` |
| BF, CS | `± ∑ b_i A^i_j Y^j` with any bulk operators `A^i_j` in the jets of `c` and `X`, for CS of `c`, of the parity `1 + o_i + o_j` | iff `𝒬 A = A²` (with signs if there are odd `Y`) | `gaugeDefect_maurerCartan_iff`; `chernSimonsDefect_maurerCartan_iff`; any bulk with `TreeCoupled`: `GaugeDefect.MatrixData.consistent_iff` |
| `W(X)`, no gauge field | `± ∑ b_i N(X)^i_j Y^j`, `N(X)` a matrix of polynomials which exchanges parities | iff `N² = 0`, for every `W` | `superpotentialDefect_complex_iff` |
| BF, CS | `± ∑ b_i c^a V_a^i(Y) + ∑ c^a u_a(Y)`, even `Y`, any polynomials `V_a^i` and `u_a`; `u = 0` if `h+t` is even | iff the vector fields `V_x = ∑ V_x^i ∂_i` are an action of `L`, `V_[x,y] = -[V_x,V_y]`, and `u_[x,y] = V_y u_x - V_x u_y` | `gaugeDefect_action_iff`; `chernSimonsDefect_action_iff`; `gl_(n+1)` acting on `ℙ^n` with a parameter: `chernSimonsDefect_projective` |

Interpretation, not formalized: for `(h,t) = (0,1)` the fields `Y` and their momenta are a quantum mechanics on the line. For
`± b[c,Y]` it is the sum of the Wilson lines in all symmetric powers of the dual of `M`, for odd `Y` the exterior powers, with
the action of `L` shifted by a multiple of the character `Tr_M`. A single Wilson line in `M` is not obtained.

## Holomorphic defects, `t = 0`

The bulk is BF, CS, or any theory with a gauge field and the condition `TreeCoupled` below. The
fields on `ℂ^h` are even in `M₀` and odd in `M₁`, and `E = ± b[c,Y]`.

| Defect | Condition | Theorem |
| --- | --- | --- |
| `ℂ`: `βγ` systems in `M₀` and `bc` systems in `M₁` | iff `Tr_(M₀)(xy) = Tr_(M₁)(xy)` for all `x, y ∈ L` | `chiralMatter_iff`; BF: `gauge_chiralMatter_iff`; CS: `chernSimons_chiralMatter` |
| `ℂ` in four-dimensional Chern–Simons theory of `gl_n`, `N₀` `βγ` and `N₁` `bc` systems in the fundamental representation | iff `N₀ = N₁` | `chernSimons_chiralFlavors` |
| `ℂ`, one-dimensional `L`, charges `q_j`, parities `o_j` | iff `∑ (-1)^(o_j) q_j² = 0` | `chiralCharges_iff` |
| `ℂ`, any matrices `ρ` and an additional term `U` without momenta | iff `ρ` is a representation, `Str(ρ(x)ρ(y)) = 0` and `𝒬U` is a total derivative, up to a constant. The anomaly is `-½ ∑ Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ħ x²` | `chiralDefect_iff`, `chiralDefect_eta` |
| `ℂ^h` | `Tr_(M₀)(x_0⋯x_h) - Tr_(M₁)(x_0⋯x_h)` changes its sign if the order is reversed. For `h = 2`: `Tr_(M₀)(x³) = Tr_(M₁)(x³)`. Always for `M₀ = M₁`, and for `h` even if `M₀`, `M₁` are self-dual | `holomorphicMatter`, `holomorphicMatter_cubic`, `holomorphicMatter_pair`, `holomorphicMatter_selfdual` |
| `ℂ^h`, bulk BF, `Y` in a nilpotent representation, all even or all odd | none, in a suitable basis | `exists_gaugeDefect_nilpotent` |

## Defects without fields of their own

Here `E` is a polynomial in the letters of the bulk, restricted to the defect. It is the density of an interaction on the defect. If the
defect is a point, this interaction is the operator `E` modulo constants. `E` can contain ghosts without derivatives. In arXiv:2306.01039,
section 3.1, interactions can contain them, but not the local operators of a gauge theory. The theorems are in the namespace
`LocalOperator`. For `h+t ≥ 1` the table holds also with every even `y`, for example every complex number, in place of the formal parameter
of `E` (D12, `FiniteCoupling.consistent_iff_small`; for `f(X)` `FiniteDefect.gauge_function`).

| `F` | `E` | Condition | Theorem |
| --- | --- | --- | --- |
| BF, CS | any even operator `O` without momenta, at a point | iff `𝒬 O = 0` | `gauge_point`, `chernSimons_point` |
| BF | `f(X)`, `h+t` even, for example at a point | iff `f` is invariant; for adjoint matter for example `tr X^k` | `gauge_function`, `gauge_trace`, `gl_trace` |
| BF, CS | `½ ω(c,c)`, `ω` antisymmetric, `h+t` even | iff `ω` is a cocycle | `gauge_twoForm`, `chernSimons_twoForm` |
| BF, CS | `λ(c)`, `h+t` odd, for example on a line | iff `λ([L,L]) = 0` | `gauge_character`, `chernSimons_character` |
| BF | `K(∂_z c, ∂_w c)`, `h+t` even; `(H,T) = (2,0)`, at a point: the gaugino bilinear | `K` invariant | `gauge_bilinear`, `superYangMills_bilinear` |
| BF, CS | `B(c,[c,c])`, `h+t` odd | `B` invariant | `gauge_threeForm`, `chernSimons_threeForm` |
| Poisson sigma models, `H+T` even, `s ≥ 2` | `f(X)`, `h+t` even | iff `{f, X^i} = 0`; for a symplectic space: `f` constant | `poisson_function`, `poisson_symplectic` |

## Couplings of the bulk which depend on the position

A term `e O` of the bulk, with a source `f ⊗ k` of the field `e` on the defect, with `h+t ≥ 1` (D21). In the graphs `e` stands for `(-1)^((h+t)(r+s-1)+rt) k` times the propagator of the normal
directions: a step for `(r,s) = (0,1)`, `-1/z` for `(1,0)`, the field of a monopole for `(1,1)`. This value of `e` is proved for these two terms alone.

| Bulk | Defect | Condition | Theorem |
| --- | --- | --- | --- |
| `F` linear in the momenta, `O` without momenta, `𝒬 O = 0` or a total derivative along the defect, with operators `O_I` as in D21 | any `δ` without momenta of the bulk | iff `η_Y(F ⊗ x, δ) + (-1)^(H+T) [O]_Y ⊗ x k = 0`, with the restriction `[O]_Y` to the defect | `Defect.Background.solution_iff` |
| the same, `(r,s) = (0,1)` | the same | iff `F ⊗ x + ½ O ⊗ x k` for `u < 0` and `F ⊗ x - ½ O ⊗ x k` for `u > 0` is a theory with the interface `δ` | `SourcedWall.solution_wall_iff` |
| BF on `ℂ^(1+r) × ℝ^s`, `O = ½ K(c, ∂c)` with a symmetric invariant form `K` and `∂` along the defect | `ℂ`, `± ∑ b_i ρ(c)^i_j Y^j` | iff `K x k = ± Str(ρ ρ) ħ x²` and, if `x² ≠ 0`, `ρ` is a representation. For `gl_n`, `N₀` `βγ` and `N₁` `bc` systems in `ℂ^n` and all parameters, with `k = ħ x`: iff `K = ± (N₀ - N₁) tr(y z)` | `SourcedLevel.solution_iff`, `SourcedLevel.solution_gl` |
| the same with a constant level, `½ K₁(c, ∂c) ⊗ k₁` with a symmetric invariant form `K₁`. On `ℂ²` without matter D22 writes four-dimensional Chern–Simons theory in this form | the same | the same, for all `k₁`. On `ℂ²` the level has a pole at the chiral matter | `SourcedLevel.solution_add_iff`, `SourcedLevel.solution_pole`; `ChernSimons.converted_density` |

## Facts which organize the tables

- **Single edges.** Let `s ≥ 2`; or let the bulk fields be paired only with their momenta, with at most one momentum
  in each term of `F` and none in `E` (`TreeCoupled`). Then the bulk enters `η_Y` only by the derivation `{F, ·}` (D9,
  `defectEta_tree`). Without fields on the defect: a theory iff `{F, E}` is a total derivative along the defect up to a
  constant (`Oriented.consistent_iff`), at a point iff `𝒬 E = 0` (`Oriented.consistent_point`).
- **Classical theories.** In these two cases let `E = ± ∑ b_i R^i + U`, without the momenta `b_i` of the defect in `R^i`
  and `U`, and let `𝒬` be the total charge, `𝒬 Y^i = R^i`. For `t ≥ 1` this is a theory iff `𝒬 R^i = 0` and `𝒬 U` is a
  total derivative along the defect up to a constant (`DefectData.consistent_iff`). For `t = 0` both are necessary
  (`DefectData.classical`), and sufficient if the `R^i` lower a height of the `Y`, for example if they contain no `Y`.
- **CS and BF.** Let `s ≥ 2`, `t ≥ 1`, and let `E` be linear in the momenta, with only the field `c` of the bulk. It
  defines a theory with CS iff it does with BF for the same `L` (`ChernSimonsDefect.consistent_gauge`).

## Densities which do not define a theory

- `gl_n`, `n ≥ 2`, matter in `ℂ^n` on a line, bulk BF or Chern–Simons theory on `ℝ³`: with the coupling `z ≠ 0,1` (`gaugeDefect_gl_iff`,
  `chernSimons_wilsonLine_gl_iff`), or with `z = 1` and a term `Tr(q c)`, `q` not scalar (`gaugeDefect_gl_trace_iff`, `chernSimons_wilsonLine_gl_trace_iff`).
- `t ≥ 1`, one even and one odd `Y`, `N` with the off-diagonal entries `f(X)`, `g(X)`, `f g ≠ 0`: `superpotentialDefect_factorization_iff`.
- On `ℂ`, constant level: one `βγ` system in `ℂ^n`, CS of `gl_n` (`chernSimons_chiral_single`); one charged field, `dim L = 1` (`chiralCharge_single`).
- At a point, BF of `gl_n` with adjoint matter, `T ≥ 1`: `X^{ij}` and `tr(c) c^{ij}`, `i ≠ j`: `LocalOperator.gl_entry`, `gl_twoForm`.

## Interfaces

Here `(r,s) = (0,1)`, and the interface `ℂ^h × ℝ^t`, `p = h+t ≥ 1`, is at `u = 0`. The coupling of the bulk is `g₀` for `u < 0` and `g₁` for `u > 0`, with the same free
fields on both sides (D13). "iff" says when the couplings define a theory (`HTProof.Pairing.Defect.Intrinsic.Wall.IsTheory`).

**Counterterms which jump.** `F` is linear in the momenta and defines a theory in the bulk, `O₀` and `O₁` contain no momenta, and `x` and `k` are independent parameters.
`δ` is any coupling on the interface without momenta of the bulk, and `[O]_Y` is the class of the restriction of `O` to the interface.

| `g₀`, `g₁` | Interface | Condition | Theorem |
| --- | --- | --- | --- |
| `F ⊗ x + O₀ ⊗ k`, `F ⊗ x + O₁ ⊗ k` | any `δ` | iff `[𝒬 O₀] ⊗ x k = [𝒬 O₁] ⊗ x k = 0` and `(-1)^p [O₁ - O₀]_Y ⊗ k + η_Y(F ⊗ x, δ) = 0` | `GaugeInterface.isTheory_jump_iff` |
| on `ℂ × ℝ`, `F = ½ b[c,c] + b[c,X] + W`, `O_i = ½ K_i(c, ∂c)` with symmetric invariant forms `K_i` | `-∑ b_i ρ(c)^i_j Y^j ⊗ x` | iff `(K₁ - K₀) k = Str(ρ ρ) ħ x²`, and `x² = 0` or `ρ` is a representation. For all parameters and `k = ħ x²`: iff `ρ` is a representation and `K₁ - K₀ = Str(ρ ρ)` | `gaugeInterface_iff`, `gaugeInterface_all_iff`, `gaugeInterface_matter_iff` |
| the same for `gl_n`, levels `k_i tr(y z) + l_i tr(y) tr(z)` in units of `ħ x²` | `N₀` `βγ` and `N₁` `bc` systems in `ℂ^n` | iff `k₀ - k₁ = N₁ - N₀` and `l₀ = l₁`. For `n = 1` it is assumed that `l₀ = l₁` | `gaugeInterface_gl_iff` |

The theorems of the last two rows are in the namespace `GaugeInterface`.

**Superpotentials.** The bulk has fields `X^i` with momenta, and `g₀ = W₀(X) ⊗ y²`, `g₁ = W₁(X) ⊗ y²` with superpotentials `W₀` and `W₁` without momenta. On the
interface there are fields `Y^a` with momenta `b_a`. The parameter `y` is nilpotent. In the last two rows the density in the table is multiplied by `y`, and `y² ≠ 0`.

| Interface | Condition | Theorem |
| --- | --- | --- |
| any `δ` without momenta of the bulk | iff `(-1)^p [W₁ - W₀]_Y ⊗ y² + η_Y(0, δ) = 0` | `SuperpotentialWall.isTheory_potential_iff`; for any unpaired fields `HTProof.Pairing.Defect.Intrinsic.Wall.isTheory_unpaired` |
| `∑ J_a(X) Y^a - ∑ b_a E^a(X)`, any parities, also with derivatives | iff `W₁ - W₀ = ∑ (-1)^(p+q_a) J_a E^a`, up to a total derivative and a constant, where `q_a` is the parity of `Y^a` | `SuperpotentialWall.factorization_square_iff` |
| the same for polynomials in even `X`, odd `Y^a`, `p` odd | iff `W₁ - W₀ = ∑ J_a E^a` up to a constant. Examples: `0` and `X^n = X^k X^(n-k)`; `X₀^n` and `X₁^n` with `E = X₁ - X₀`; `w(X)` and `w(X')` for every polynomial `w` | `LandauGinzburgWall.fermionWall_iff`, `monomialWall`, `powerWall`, `exists_diagonalWall` |

The free fields of both theories are defined on all of space. If one superpotential is zero, the condition has the same form as the algebraic condition for a boundary
condition of the other theory. But a theory on a half space is not considered.

## Not covered

- Lines along a topological direction of four-dimensional Chern–Simons theory (`s = 1`), chiral and antichiral surfaces in
  it at the same time, and other theories of the type CS with `s ≤ 1`. That the condition for `ℂ^h`, `h ≥ 2`, is necessary.
- Densities which are not linear in the momenta of the defect, and fields paired with themselves, such as fermions on
  a line. Momenta of the bulk in `E` for `s ≤ 1`.
- At a point: fields on the point, odd operators, products at different points, the cohomology of the `O` with `𝒬 O = 0`.
- Several defects, curved defects, defects and interfaces at which the fields of the bulk jump, an action for matrices on
  a line, and equivalences between densities.

## Sources

Most of these conditions are known in physics or in special cases, and the references say more than the tables, for example about the operators on the
defects. What is added here are proofs for sums over all graphs, for all dimensions in the tables, with an equivalence where the tables say "iff".

- *The equation for matter on a line:* Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Line Defects"), Paquette–Williams (arXiv:2110.10257, Lemma 3.1), Gaiotto–Oh
  (arXiv:1907.06495, appendices A and B) and Dimofte–Niu–Py (arXiv:2508.11749, section 3). Paquette–Williams show that `ρ(c)` solves it if and only if `ρ` is a
  representation (section 3.2), and for fermions on a line in a classical bulk that couplings to the derivatives of `c` are the representations of `L[[z]]`
  (section 7.3). In four-dimensional Chern–Simons theory, which has `s = 1` for lines, these are the classical Wilson lines of Costello–Witten–Yamazaki
  (arXiv:1709.09993, section 3.3). There an anomaly at two loops can restrict the representations (section 8). These lines are not covered here.
- *Chern–Simons theory with fermions on a line in `ℝ^3`:* Costello–Francis–Gwilliam (arXiv:2602.12412, Proposition 6.7 and Corollary 6.8) prove for semisimple `L` that
  every quantization of the bulk extends to the coupled system in an essentially unique way, with a factorization algebra of observables. The uniqueness is stated before by
  Paquette–Williams (section 5.1).
- *Fields on a line and Wilson lines:* Gomis–Passerini (hep-th/0604007, section 4). *Complexes of Wilson lines:* Herbst–Hori–Page (arXiv:0803.2045, section 5.3).
- *Chiral fields on a surface:* Costello (arXiv:1610.04144, section 12) computes the anomaly of chiral fermions on a surface in a five-dimensional noncommutative gauge theory,
  where a background of the gauge field of the bulk, that of a 't Hooft operator on the surface, cancels it. Khan (arXiv:2209.07387, sections 2.2 and 3.2) computes the anomaly for holomorphic surfaces in four-dimensional Chern–Simons theory, and
  cancels it at the critical level by curvature. Here the space is flat, so a constant level has to vanish. For surfaces along the topological plane Gaiotto–Lee–Wu
  (arXiv:2003.06694, section "The 4d Chern-Simons construction") cure the anomaly by a pole of the one-form. Chiral and antichiral surfaces in the same theory, as in Costello–Yamazaki
  (arXiv:1908.02289), are not covered.
- *The jump of the level:* Gadde–Gukov–Putrov (arXiv:1306.4320, section 4.3) state the condition for chiral matter in representations on a wall between two Chern–Simons
  levels. Costello (arXiv:1610.04144, section 11.6, as an argument of Gaiotto), Gaiotto–Rapčák (arXiv:1703.00982, section 4) and Gaiotto–Zeng (arXiv:2603.08783, section 2.1)
  state that the level jumps at an interface by the level of the currents on it. The rules for the anomalies of boundary conditions, from which one can read off the same count, are in Dimofte–Gaiotto–Paquette (arXiv:1712.07654, sections 2.4, 2.5 and 5.1) and
  Costello–Dimofte–Gaiotto (arXiv:2005.00083, section 6.1).
- *Superpotentials:* matrix factorizations as boundary conditions of Landau–Ginzburg theories are in Kapustin–Li (hep-th/0210296, section 7), after a proposal of
  Kontsevich, in Brunner–Herbst–Lerche–Scheuner (hep-th/0305133, section 2) and Lazaroiu (hep-th/0312286). Brunner–Roggenkamp (arXiv:0707.0922, section 3.3) describe the
  defects between two such theories by factorizations of the difference of the superpotentials. For `ℂ × ℝ` see Gadde–Gukov–Putrov (arXiv:1306.4320, section 4.1),
  Dimofte–Gaiotto–Paquette (arXiv:1712.07654, section 2.3) and Costello–Dimofte–Gaiotto (arXiv:2005.00083, section 5.2).
