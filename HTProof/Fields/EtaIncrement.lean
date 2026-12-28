module

public import HTProof.Fields.AffineEta

/-!
# Eta on a square-zero neighborhood

Layer D, D5. Take simultaneous homogeneous presentations of the
base and the two increments. Use zero coefficients for absent
summands so the four Taylor evaluations share precisely the same
words, signs and truncation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

variable (J : Infinitesimals P)

theorem eta_affine (g x y z : G.SpaceAt P (H+T))
    (hx : x.val - g.val ∈ couplings P.parity G.odd H J.ideal (H+T))
    (hy : y.val - g.val ∈ couplings P.parity G.odd H J.ideal (H+T))
    (r : R) (hr : ∀ a, Commute r a) (he : P.parity r = r)
    (hz : z.val = x.val + (LinearMap.mulLeft ℂ r).lTensor _ (y.val - g.val)) :
    (G.eta hd hG P x).val - (G.eta hd hG P g).val ∈
      couplings P.parity G.odd H J.ideal (H+T+1) ∧
    (G.eta hd hG P z).val = (G.eta hd hG P x).val +
      (LinearMap.mulLeft ℂ r).lTensor _ ((G.eta hd hG P y).val - (G.eta hd hG P g).val) := by
  obtain ⟨A,_,U,u,a,hu,ha,eu,gu⟩ :=
    G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨B,_,V,v,b,hv,hb,ev,gv⟩ :=
    G.coupling_presentation P.parity J.ideal _ P.invol J.stable hx
  obtain ⟨C,_,W,w,c,hw,hc,ew,gw⟩ :=
    G.coupling_presentation P.parity J.ideal _ P.invol J.stable hy
  let X := Sum.elim U (Sum.elim V W)
  let t := Sum.elim u (Sum.elim v w)
  let f := fun (p q : R) => Sum.elim a (Sum.elim (fun i => p*b i) (fun j => q*c j))
  have eqn (p q : R) (ep : P.parity p = p) (eq : P.parity q = q) (s : G.SpaceAt P (H+T))
      (hs : s.val = g.val + ((LinearMap.mulLeft ℂ p).lTensor _ (x.val - g.val) +
        (LinearMap.mulLeft ℂ q).lTensor _ (y.val - g.val))) :
      (G.eta hd hG P s).val = G.finiteEta hd P.hbar X t (f p q) P.bound := by
    refine G.eta_eq hd hG P s X t _ P.nil ?_ ?_ ?_ ?_
    · rintro (i|i|i)
      · exact hu i
      · exact hv i
      · exact hw i
    · rintro (i|i|i)
      · exact ha i
      · exact J.le (Ideal.mul_mem_left _ _ (hb i))
      · exact J.le (Ideal.mul_mem_left _ _ (hc i))
    · rintro (i|i|i)
      · exact eu i
      · change P.parity (p*b i) = (-1 : ℂ)^v i • (p*b i)
        rw [map_mul,ep,ev,mul_smul_comm]
      · change P.parity (q*c i) = (-1 : ℂ)^w i • (q*c i)
        rw [map_mul,eq,ew,mul_smul_comm]
    · rw [hs,← gv,← gw,← gu]
      simp only [present,Fintype.sum_sum_type,map_sum,LinearMap.lTensor_tmul]
      rfl
  have eg := eqn 0 0 (map_zero _) (map_zero _) g (by simp)
  have ex := eqn 1 0 (map_one _) (map_zero _) x (by simp)
  have ey := eqn 0 1 (map_zero _) (map_one _) y (by simp)
  have ez := eqn 1 r (map_one _) he z (by rw [hz]; simp [← add_assoc])
  rw [ez,ex,ey,eg]
  refine G.affine_finiteEta hd J r hr X t _ _ _ _ ?_ P.bound ?_
  · rintro (i|i|i)
    · exact J.const r (a i)
    · simp only [f,Sum.elim_inr,Sum.elim_inl,zero_mul,one_mul]
      exact ⟨by simpa using hb i,by simp,by simp⟩
    · simp only [f,Sum.elim_inr,zero_mul,one_mul]
      exact ⟨by simp,by simpa using hc i,by simp⟩
  · rw [← ex,← eg]
    exact sub_mem (G.eta hd hG P x).prop (G.eta hd hG P g).prop

end Operator.PairingData

end HTProof.Pairing
end
