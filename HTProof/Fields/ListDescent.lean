module

public import HTProof.Fields.JetProducts

/-!
# Linear evaluation of lists of jets

Layer F, statement F2. A rule on lists compatible with adjacent
signed exchanges gives a linear map on the operator algebra. Act on
the space of all such rules by appending a letter to the argument.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

variable {ι M : Type} [AddCommGroup M] [Module ℂ M] {H : ℕ} (odd : ι → Bool)

def signedLists (H : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] :
    Submodule ℂ (List (Jet ι H) → M) where
  carrier := {f | ∀ (L K : List (Jet ι H)) (i j : Jet ι H),
    f (L ++ i :: j :: K) = exchange odd i.1 j.1 • f (L ++ j :: i :: K)}
  zero_mem' := by intro L K i j; exact (smul_zero _).symm
  add_mem' := by
    intro f g hf hg L K i j
    rw [Pi.add_apply,Pi.add_apply,hf L K i j,hg L K i j,smul_add]
  smul_mem' := by
    intro c f hf L K i j
    rw [Pi.smul_apply,Pi.smul_apply,hf L K i j,smul_comm]

def appendLetter (i : ι) (p : Fin H → ℕ) : Module.End ℂ (signedLists odd H M) where
  toFun f := ⟨fun L => f.val (L ++ [(i,p)]),by
    intro L K a b
    simpa using f.prop L (K ++ [(i,p)]) a b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def listAction (H : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] :
    Alg odd H →ₐ[ℂ] Module.End ℂ (signedLists odd H M) :=
  lift (H := H) (A := Module.End ℂ (signedLists odd H M)) odd (appendLetter odd) (by
    intro i j p q
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext L
    change f.val (L ++ [(i,p)] ++ [(j,q)]) =
      exchange odd i j • f.val (L ++ [(j,q)] ++ [(i,p)])
    simpa using f.prop L [] (i,p) (j,q))

variable (f : signedLists odd H M)

def evalList : Alg odd H →ₗ[ℂ] M where
  toFun x := (listAction odd H M x f).val []
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem evalList_product (L : List (Jet ι H)) : evalList odd f (jetProduct odd L) = f.val L := by
  suffices ∀ K, (listAction odd H M (jetProduct odd L) f).val K = f.val (K ++ L) from
    this []
  induction L with
  | nil => intro K; simp [jetProduct]
  | cons a L ih =>
    intro K
    change (listAction odd H M (jet odd a.1 a.2 * jetProduct odd L) f).val K = _
    rw [map_mul,listAction,lift_jet]
    change (listAction odd H M (jetProduct odd L) f).val (K ++ [a]) = _
    rw [ih,List.append_assoc,List.singleton_append]

end HTProof.Pairing.Operator
end
