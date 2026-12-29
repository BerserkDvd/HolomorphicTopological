module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
/-!
# Forms as functions with values in a Grassmann algebra

Layer A of `SPEC.md`: no graph and no field appears here.

A differential form in a fixed finite set of differentials is a function with values in the
Grassmann algebra on odd generators, one for each differential. The wedge product is the
pointwise product, so a product over an ordered family is an ordinary ordered product. The
differential is defined from a constant complex frame, which assigns to each odd generator the
direction in which the coefficients are differentiated.
-/

@[expose] public section

namespace HTProof

/-- The Grassmann algebra on odd generators indexed by `J`. -/
abbrev Grassmann (J : Type*) : Type _ := ExteriorAlgebra ℂ (J → ℂ)

namespace Grassmann

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- The odd generator with index `j`. -/
noncomputable def θ (j : J) : Grassmann J :=
  ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))

omit [Fintype J] in
/-- An odd generator squares to zero. -/
theorem θ_mul_self (j : J) : θ j * θ j = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- The basis of monomials. The monomial of a finite set of indices is the product of its
generators in increasing order. -/
noncomputable def monomial : Module.Basis (Finset J) ℂ (Grassmann J) :=
  (Pi.basisFun ℂ J).ExteriorAlgebra

/-- The coefficient of the monomial of `I`. -/
noncomputable def coeff (I : Finset J) : Grassmann J →ₗ[ℂ] ℂ :=
  monomial.coord I

/-- The expansion of an ordered product in the monomials. -/
theorem prod_ofFn_expand {p : ℕ} (v : Fin p → Grassmann J) : (List.ofFn v).prod =
    ∑ S : Fin p → Finset J,
      (∏ i, coeff (S i) (v i)) • (List.ofFn fun i => monomial (S i)).prod := by
  have h (i : Fin p) : v i = ∑ S, coeff S (v i) • monomial S := (monomial.sum_repr (v i)).symm
  have h1 := (MultilinearMap.mkPiAlgebraFin ℂ p (Grassmann J)).map_sum
    fun i S => coeff S (v i) • monomial S
  simp only [← h] at h1
  rw [← MultilinearMap.mkPiAlgebraFin_apply (R := ℂ)]
  refine h1.trans (Finset.sum_congr rfl fun S _ => ?_)
  rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

/-- Contraction with the generator `j`: the odd derivative with respect to `θ j`, acting from
the left. -/
noncomputable def contract (j : J) : Grassmann J →ₗ[ℂ] Grassmann J :=
  CliffordAlgebra.contractLeft (LinearMap.proj j)

end Grassmann

/-- A form on `E` in the differentials indexed by `J`. -/
abbrev Form (E : Type*) (J : Type*) : Type _ := E → Grassmann J

/-- A constant complex frame: for each odd generator, the real and imaginary parts of the
complex direction along which coefficients are differentiated. -/
structure Frame (E : Type*) (J : Type*) where
  /-- The real part of the direction of `j`. -/
  re : J → E
  /-- The imaginary part of the direction of `j`. -/
  im : J → E

namespace Frame

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a function along the complex direction of `j`. -/
noncomputable def deriv (F : Frame E J) (j : J) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℝ f x (F.re j) + Complex.I * fderiv ℝ f x (F.im j)

end Frame

namespace Form

variable {E J : Type*} [LinearOrder J] [Fintype J]

/-- The function as a form of degree zero. -/
def ofFun (f : E → ℂ) : Form E J :=
  fun x => algebraMap ℂ (Grassmann J) (f x)

/-- The coefficient function of the monomial of `I`. -/
noncomputable def coeff (I : Finset J) (ω : Form E J) : E → ℂ :=
  fun x => Grassmann.coeff I (ω x)

/-- The form with the given coefficient functions. -/
noncomputable def ofCoeff (c : Finset J → E → ℂ) : Form E J :=
  fun x => ∑ I, c I x • Grassmann.monomial I

/-- Apply an operator on functions to every coefficient function. -/
noncomputable def mapCoeff (D : (E → ℂ) → (E → ℂ)) (ω : Form E J) : Form E J :=
  ofCoeff fun I => D (coeff I ω)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential along the generators in `s`: the sum over `j ∈ s` of `θ j` times the
derivative of the coefficients along the direction of `j`. -/
noncomputable def dOn (F : Frame E J) (s : Finset J) (ω : Form E J) : Form E J :=
  fun x => ∑ j ∈ s, Grassmann.θ j * mapCoeff (F.deriv j) ω x

/-- The differential along all generators. -/
noncomputable def d (F : Frame E J) (ω : Form E J) : Form E J :=
  dOn F Finset.univ ω

end Form

end HTProof
