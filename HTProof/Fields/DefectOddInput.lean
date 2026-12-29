module

public import HTProof.Fields.DefectActionDescent

/-!
# Shifting a coupling by an odd parameter

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). The parameters are extended by an
odd `θ` with `θ² = 0`. A coupling `a` and an element `b` of the other parity give the coupling
`a + θ b` over the extended parameters. It is presented by the words of `a` and those of `b`, with
`θ` in the coefficients of the latter (`shift`). The following theorems compute coefficients of `θ`,
where `θ` is written on the right.

* `linear_shift`: for the integral of the coupling.
* `extract`, `last_coefficient`: for the sum over the matchings of given words, if only the
  coefficient of the last word contains `θ`.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : Λ} (hL : 0 < L)

open OddExtension

section
variable {H T : ℕ} {A : PairingData ι H T}
  {a : A.SpaceAt P (H+T)} {b : A.SpaceAt P (H+T+1)}
  (X : Presentation A P (H+T) a) (V : Presentation A P (H+T+1) b)

/-- **The presentation of the coupling `a + θ b`** by the words of `a` and of `b`. -/
def shift : Presentation A P.extend (H+T) (A.shiftCoupling P a b) where
  Index := X.Index ⊕ V.Index
  finite := inferInstance
  word := Sum.elim X.word V.word
  parity := PairingData.shiftedDegree X.parity V.parity
  coeff := A.extendCoeff P X.coeff V.word V.coeff
  degree_eq := A.shift_parity X.word X.parity V.word V.parity X.degree_eq V.degree_eq
  mem := A.extendCoeff_mem P X.coeff V.word V.coeff X.mem
  homogeneous := A.extendCoeff_eigen P X.parity X.coeff V.word V.parity V.coeff
    X.homogeneous V.homogeneous
  presents := by
    rw [A.present_extend,X.presents,V.presents]
    rfl

include X V in
/-- The coefficient of `θ` in the integral of `a + θ b` is the integral of `b`, up to the sign for
moving `θ` to the right. -/
theorem linear_shift (ψ : TestField A.odd H T σ J) :
    (coeff P.parity).lTensor _ ((A.integratedClass ψ).rTensor _
      (A.shiftCoupling P a b).val) =
      (-1 : ℂ)^(H+T+1) • (A.integratedClass ψ).rTensor _ b.val := by
  rw [← (shift X V).presents,← V.presents,A.interaction_present,A.interaction_present]
  exact A.interaction_shift ψ P X.word X.coeff V.word V.parity V.coeff V.degree_eq V.homogeneous

/-- An interaction with coefficients in a power of the ideal has a presentation with such
coefficients. -/
theorem deep_presentation {d m : ℕ} (b : A.SpaceAt P d)
    (hb : b.val ∈ couplings P.parity A.odd H (P.ideal^(m+1)) d) :
    ∃ V : Presentation A P d b, ∀ i, V.coeff i ∈ P.ideal^(m+1) := by
  obtain ⟨β,f,X,v,c,hp,hc,ht,hg⟩ := A.coupling_presentation P.parity (P.ideal^(m+1)) _
    P.invol (map_ideal_power _ P.stable _) hb
  exact ⟨⟨β,f,X,v,c,hp,fun i => Ideal.pow_le_self m.succ_ne_zero (hc i),ht,hg⟩,hc⟩

end

variable (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R) (D : Finset (Fin (n+1)))

/-- The coefficient of `θ` in the amplitude of the words `x v` is the amplitude with the coefficient
of `θ` in its coefficient `b`. -/
theorem extract (b : Ext P.parity) :
    (coeff P.parity).lTensor _ (Marked.amplitude G φ P.extend.hbar L D b
      (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))) =
      Marked.amplitude G φ P.hbar L D (coeff P.parity b) (JetWord.owner x)
        (JetWord.labels x) (tensorJets (jets x)) := by
  rw [Marked.amplitude,Marked.amplitude,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Marked.matchingAmplitude_eq,Marked.matchingAmplitude_eq]
  split
  · have he (k : ℕ) : coeff P.parity (P.extend.hbar ^ k * b) =
        P.hbar ^ k * coeff P.parity b := by
      change coeff P.parity (base P.parity P.hbar ^ k * b) = _
      rw [← map_pow,coeff_mul,body_base,coeff_base,zero_mul,add_zero]
    rw [map_smul,LinearMap.lTensor_tmul,he]
  · rw [map_zero]

/-- **The coefficient of `θ` if only the last word contains it.** The words `x v` and `y` are at the
vertices, `θ` is in front of `y`, and `y` has the coefficient `a`. The sign for moving `θ` to the
right is `(-1)^d` for the total parity `d` of `y` and `a`. -/
theorem last_coefficient (D : Finset (Fin (n+1+1))) (y : JetWord ι (h+r)) (j d : ℕ) (a : R)
    (hp : (-1 : ℂ)^(degree G.odd y + j) = (-1 : ℂ)^d)
    (ha : P.parity a = (-1 : ℂ)^j • a) (v : ℕ) :
    (coeff P.parity).lTensor _ (Marked.evaluate G φ P.extend.hbar L D (finalWord x y)
      (finalWord u v) (finalWord (base P.parity ∘ c)
        ((-1 : ℂ)^degree G.odd y • (gen P.parity * base P.parity a)))) =
      (-1 : ℂ)^d • Marked.evaluate G φ P.hbar L D (finalWord x y) (finalWord u j)
        (finalWord c a) := by
  rw [Marked.evaluate,Marked.evaluate,final_comp,collect_final_any,collect_final_any,
    ← collect_map,extract,map_smul,coeff_mul,coeff_base,zero_mul,add_zero,body_base,
    map_smul,coeff_mul,coeff_base,body_base,mul_zero,zero_add,← pair_gen,coeff_pair,one_mul,
    ha,smul_smul,← pow_add,hp,mul_smul_comm,smul_comm,Marked.amplitude_smul]

end HTProof.Pairing.Defect.Oriented
end
