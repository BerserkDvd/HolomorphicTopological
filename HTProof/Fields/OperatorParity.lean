module

public import HTProof.Fields.PairingData

/-!
# Field parity on local operators and on interactions

Layer F, statement F2. The sign on odd generators extends to an
involution on the algebra of local operators (`reflectFields`). It
does not change constants, and it commutes with all total derivatives.
It therefore acts on the space `In` of interactions (`reflectIn`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open scoped Classical

variable {ι : Type} (odd : ι → Bool) {H T : ℕ}

def fieldSign (i : ι) : ℂ := if odd i = true then -1 else 1

def reflectFields (H : ℕ) : Alg odd H →ₐ[ℂ] Alg odd H :=
  lift odd (fun i p => fieldSign odd i • jet odd i p) (by
    intro i j p q
    rw [smul_mul_assoc,mul_smul_comm,commute,smul_mul_assoc,mul_smul_comm,
      smul_comm (fieldSign odd j) (fieldSign odd i),smul_comm (exchange odd i j),
      smul_comm (exchange odd i j)])

theorem reflect_jet (i : ι) (p : Fin H → ℕ) :
    reflectFields odd H (jet odd i p) = fieldSign odd i • jet odd i p := by
  rw [reflectFields,lift_jet]

theorem reflect_twice (x : Alg odd H) : reflectFields odd H (reflectFields odd H x) = x := by
  induction x using induction odd with
  | c z => rw [AlgHom.commutes,AlgHom.commutes]
  | j i p =>
    rw [reflect_jet,map_smul,reflect_jet,smul_smul]
    unfold fieldSign
    split <;> simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem reflect_derivative (a : Fin H) (x : Alg odd H) :
    reflectFields odd H ((derivatives odd H).D a x) =
      (derivatives odd H).D a (reflectFields odd H x) := by
  induction x using induction odd with
  | c z => rw [AlgHom.commutes,derivative_scalar,map_zero]
  | j i p => rw [step,reflect_jet,reflect_jet,map_smul,step]
  | mul x y hx hy => simp only [Derivatives.leibniz,map_add,map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

def reflectOp (H : ℕ) : Op odd H →ₗ[ℂ] Op odd H :=
  (remove odd H).comp ((reflectFields odd H).toLinearMap.comp (positive odd H).subtype)

theorem reflect_remove (x : Alg odd H) :
    reflectOp odd H (remove odd H x) = remove odd H (reflectFields odd H x) := by
  change remove odd H (reflectFields odd H (remove odd H x).val) = _
  rw [remove_val,map_sub,AlgHom.commutes,map_sub,remove_scalar,sub_zero]

def reflectIn (H : ℕ) : In odd H →ₗ[ℂ] In odd H :=
  (totalsOp odd H).mapQ (totalsOp odd H) (reflectOp odd H) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x,rfl⟩
    change remove odd H (reflectFields odd H ((derivatives odd H).D a x.val)) ∈ totalsOp odd H
    rw [reflect_derivative,remove_derivative]
    exact Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range (partialOp odd a) from ⟨_,rfl⟩))

theorem reflectIn_mk (x : Op odd H) :
    reflectIn odd H ((totalsOp odd H).mkQ x) = (totalsOp odd H).mkQ (reflectOp odd H x) := rfl

theorem reflectIn_twice (x : In odd H) : reflectIn odd H (reflectIn odd H x) = x := by
  obtain ⟨y,rfl⟩ := (totalsOp odd H).mkQ_surjective x
  rw [reflectIn_mk,reflectIn_mk]
  have h : reflectOp odd H y = remove odd H (reflectFields odd H y.val) := rfl
  rw [h,reflect_remove,reflect_twice,remove_positive]

namespace PairingData

variable (G : PairingData ι H T)

theorem reflect_localClass (x : Alg G.odd H) :
    reflectIn G.odd H (G.localClass x) = G.localClass (reflectFields G.odd H x) := by
  change reflectIn G.odd H ((totalsOp G.odd H).mkQ (remove G.odd H x)) = _
  rw [reflectIn_mk, reflect_remove]
  rfl

end PairingData
end HTProof.Pairing.Operator
end
