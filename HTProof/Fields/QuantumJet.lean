module

public import HTProof.Fields.LinearPart
public import HTProof.Fields.QuantumAffineTest
public import HTProof.Fields.QuantumFamilies

/-!
# The first order of a natural function of the couplings

Layer D, for statement D5 of `SPEC.md`, section 5. Let `F` be a natural function of the couplings
(`Quantum.Family`) and `J` an ideal of parameters with square zero. For a perturbation `x` of the
coupling `g` with coefficients in `J` the difference `F(g+x) - F(g)` is `jet G g J F x`.

* It is linear in `x` (`jet`), also over the even parameters (`jet_even`), and it is in `J`
  (`jet_mem`).
* It satisfies the Leibniz rule for the product of two functions (`jet_mul`).

The proof uses `affine`: a natural function respects the affine relation of `QuantumAffineTest.lean`
between four couplings.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open OddExtension Operator Operator.PairingData TensorProduct Infinitesimals

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

variable (g : G.SpaceAt P (H+T)) (J : Infinitesimals P) (F : Family G)

open AffineTest AffineTest.Corner

/-- The coefficient of the first perturbation in the four couplings of `affine`: `0, 1, 0, 1`. -/
def leftWeight : Corner → R
  | first | result => 1
  | _ => 0

/-- The coefficient of the second perturbation in the four couplings of `affine`: `0, 0, 1, r`. -/
def rightWeight (r : R) : Corner → R
  | second => 1
  | result => r
  | _ => 0

/-- **A natural function respects the affine relation.** Let the couplings `x` and `y` differ from
`g` by elements with coefficients in `J`, and let `z = x + r (y - g)` with an even parameter `r`.
Then the values of `F` at `g`, `x`, `y` and `z` satisfy the same relation. -/
theorem affine (x y z : G.SpaceAt P (H+T))
    (hx : x.val - g.val ∈ couplings P.parity G.odd H J.ideal (H+T))
    (hy : y.val - g.val ∈ couplings P.parity G.odd H J.ideal (H+T))
    (r : R) (he : P.parity r = r)
    (hz : z.val = x.val + (LinearMap.mulLeft ℂ r).lTensor _ (y.val - g.val)) :
    J.Affine r (atPoint P g F) (atPoint P x F) (atPoint P y F) (atPoint P z F) := by
  obtain ⟨A,_,U,u,a,hu,ha,eu,gu⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨B,_,V,v,b,hv,hb,ev,gv⟩ :=
    G.coupling_presentation P.parity J.ideal _ P.invol J.stable hx
  obtain ⟨C,_,W,w,c,hw,hc,ew,gw⟩ :=
    G.coupling_presentation P.parity J.ideal _ P.invol J.stable hy
  let X := Sum.elim U (Sum.elim V W)
  let t := Sum.elim u (Sum.elim v w)
  let f : A ⊕ B ⊕ C → Corner → R := Sum.elim (fun i _ => a i)
    (Sum.elim (fun i k => leftWeight k * b i) (fun i k => rightWeight r k * c i))
  have hm (i) : f i ∈ square J he := by
    change J.Affine r (f i origin) (f i first) (f i second) (f i result)
    rcases i with i|i|i
    · exact J.const _ _
    · simp only [f,Sum.elim_inr,Sum.elim_inl,leftWeight,one_mul,zero_mul]
      exact ⟨by simpa using hb i,by simp,by simp⟩
    · simp only [f,Sum.elim_inr,rightWeight,one_mul,zero_mul]
      exact ⟨by simp,by simpa using hc i,by simp⟩
  let d : A ⊕ B ⊕ C → ↥(square J he) := fun i => ⟨f i,hm i⟩
  have hi (i) : d i ∈ (params J he).ideal := by
    intro k
    rcases i with i|i|i
    · exact ha i
    · exact J.le (Ideal.mul_mem_left _ _ (hb i))
    · exact J.le (Ideal.mul_mem_left _ _ (hc i))
  have ht (i) : (params J he).parity (d i) = (-1 : ℂ)^t i • d i := by
    apply Subtype.ext
    funext k
    change P.parity (f i k) = (-1 : ℂ)^t i • f i k
    rcases i with i|i|i
    · exact eu i
    · cases k <;> simp [f,t,leftWeight,ev]
    · cases k <;> simp [f,t,rightWeight,he,ew]
  have hp (i) : (-1 : ℂ)^(JetWord.degree G.odd (X i) + t i) = (-1 : ℂ)^(H+T) := by
    rcases i with i|i|i
    · exact hu i
    · exact hv i
    · exact hw i
  let l : G.SpaceAt (params J he) (H+T) := ⟨G.present X d,
    G.present_mem X t d _ _ hp hi ht⟩
  have evl (k : Corner) (s : G.SpaceAt P (H+T))
      (hs : s.val = g.val + ((LinearMap.mulLeft ℂ (leftWeight k : R)).lTensor _ (x.val - g.val) +
        (LinearMap.mulLeft ℂ (rightWeight r k)).lTensor _ (y.val - g.val))) :
      (atPoint (params J he) l F).val k = atPoint P s F := by
    have ht' : transport G (AffineTest.project J he k) l = s := by
      apply Subtype.ext
      change (AffineTest.project J he k).alg.toLinearMap.lTensor _ (G.present X d) = _
      rw [G.present_map,hs,← gv,← gw,← gu]
      simp only [present,Fintype.sum_sum_type,map_sum,LinearMap.lTensor_tmul]
      rfl
    exact (natural F (AffineTest.project J he k) l).trans (by rw [ht'])
  rw [← evl origin g (by simp [leftWeight,rightWeight]),
    ← evl first x (by simp [leftWeight,rightWeight]),
    ← evl second y (by simp [leftWeight,rightWeight]),
    ← evl result z (by rw [hz]; simp [leftWeight,rightWeight,← add_assoc])]
  exact (atPoint (params J he) l F).prop

/-- The multiplication of the coefficients by a complex number is the scalar multiplication. -/
theorem tensor_scalar (c : ℂ) (x : In G.odd H ⊗[ℂ] R) :
    (LinearMap.mulLeft ℂ (algebraMap ℂ R c)).lTensor _ x = c • x :=
  G.scalar_apply c x

/-- **The first order of the natural function `F` at `g`**: the difference `F(g+x) - F(g)` as a
linear function of the perturbation `x` with coefficients in the ideal `J` with square zero. -/
def jet : G.Direction J (H+T) →ₗ[ℂ] R where
  toFun x := atPoint P (G.perturb g J x) F - atPoint P g F
  map_add' x y := by
    have he := (affine G g J F (G.perturb g J x) (G.perturb g J y)
      (G.perturb g J (x+y)) (by rw [perturb_sub]; exact x.prop)
      (by rw [perturb_sub]; exact y.prop) 1 (map_one _)
      (by rw [perturb_sub]; simp [perturb,add_assoc])).value
    rw [he,one_mul]
    abel
  map_smul' c x := by
    have he := (affine G g J F g (G.perturb g J x) (G.perturb g J (c • x))
      (by simp) (by rw [perturb_sub]; exact x.prop) (algebraMap ℂ R c) (P.parity.commutes _)
      (by rw [perturb_sub,tensor_scalar]; rfl)).value
    rw [he,add_sub_cancel_left,← Algebra.smul_def]
    rfl

/-- The value of `jet` is the difference `F(g+x) - F(g)`. -/
theorem jet_apply (x : G.Direction J (H+T)) :
    jet G g J F x = atPoint P (G.perturb g J x) F - atPoint P g F := rfl

/-- The first order of `F` is linear over the even parameters. -/
theorem jet_even (r : R) (hr : P.parity r = r) (x y : G.Direction J (H+T))
    (hy : y.val = (LinearMap.mulLeft ℂ r).lTensor _ x.val) :
    jet G g J F y = r * jet G g J F x := by
  have h := (affine G g J F g (G.perturb g J x) (G.perturb g J y)
    (by simp) (by rw [perturb_sub]; exact x.prop) r hr
    (by rw [perturb_sub,← hy]; rfl)).value
  rw [jet_apply,jet_apply,h,add_sub_cancel_left]

/-- The first order of `F` has values in the ideal `J`. -/
theorem jet_mem (x : G.Direction J (H+T)) : jet G g J F x ∈ J.ideal :=
  (affine G g J F (G.perturb g J x) g (G.perturb g J x) (by rw [perturb_sub]; exact x.prop)
    (by simp) 1 (map_one _) (by simp)).left

/-- The Leibniz rule for the product of two natural functions. -/
theorem jet_mul (K : Family G) (x : G.Direction J (H+T)) :
    jet G g J (F*K) x = jet G g J F x * atPoint P g K + atPoint P g F * jet G g J K x := by
  have he := J.square _ (jet_mem G g J F x) _ (jet_mem G g J K x)
  simp only [jet_apply,map_mul] at he ⊢
  rw [sub_mul,mul_sub,mul_sub] at he
  rw [sub_mul,mul_sub]
  exact sub_eq_zero.mp (by convert he using 1; abel)

end HTProof.Pairing.Quantum
end
