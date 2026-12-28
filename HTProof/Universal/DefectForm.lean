module

public import HTProof.Universal.GraphVanish

/-!
# Restriction of mixed propagators to a split defect

Section 7, U0 and the integrand of U1. The positions of the vertices in D
lie on the plane with the last r complex and s real coordinates zero.
Use ambient extensions of functions and differentiate only in the
surviving directions. Schwinger times and all holomorphic shifts survive.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open Complex
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n))

abbrev X (n m h t r s : ℕ) := GraphSpace n m (h+r) (t+s)
abbrev J (n m h t r s : ℕ) := GraphDir n m (h+r) (t+s)

def normal (h t r s : ℕ) : (Fin r ⊕ Fin s) ↪ (Fin (h+r) ⊕ₗ Fin (t+s)) :=
  Function.Embedding.sumMap ⟨Fin.natAdd h,Fin.natAdd_injective r h⟩
    ⟨Fin.natAdd t,Fin.natAdd_injective s t⟩

def On (q : X n m h t r s) : Prop :=
  ∀ v ∈ D, (∀ a : Fin r, (q.1 v).1 (Fin.natAdd h a) = 0) ∧
    (∀ b : Fin s, (q.1 v).2 (Fin.natAdd t b) = 0)

def Kept (j : J n m h t r s) : Prop :=
  ∀ v ∈ D, ∀ i, j ≠ GraphDir.pos v (normal h t r s i)

abbrev Dir (m h t r s : ℕ) := {j : J n m h t r s // Kept D j}

def frame (m h t r s : ℕ) : Frame (X n m h t r s) (Dir D m h t r s) where
  re j := (graphFrame n m (h+r) (t+s)).re j.1
  im j := (graphFrame n m (h+r) (t+s)).im j.1

def proj (m h t r s : ℕ) : (J n m h t r s → ℂ) →ₗ[ℂ] (Dir D m h t r s → ℂ) :=
  LinearMap.funLeft ℂ ℂ Subtype.val

theorem proj_normal {v : Fin n} (hv : v ∈ D) (i : Fin r ⊕ Fin s) :
    proj D m h t r s (posVec v (normal h t r s i)) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (j.prop v hv i) _

theorem euler_normal {q : X n m h t r s} (hq : On D q)
    {v : Fin n} (hv : v ∈ D) (i : Fin r ⊕ Fin s) :
    euler q (posVec v (normal h t r s i)) = 0 := by
  cases i with
  | inl a =>
    change euler q (posVec v (Sum.inlₗ (Fin.natAdd h a))) = 0
    rw [euler_posVec_bar,(hq v hv).1,map_zero,mul_zero]
  | inr b =>
    change euler q (posVec v (Sum.inrₗ (Fin.natAdd t b))) = 0
    rw [euler_posVec_real,(hq v hv).2,ofReal_zero]

variable (G : Graph n m)

theorem vecs (e : Fin m) (q : X n m h t r s) :
    vecsAlong (frame D m h t r s) (G.edgeMap e) q =
      (vecsAlong (graphFrame n m (h+r) (t+s)) (G.edgeMap e) q).map (proj D m h t r s) := by
  simp only [vecsAlong,List.map_append,List.map_ofFn]
  rfl

theorem edge (e : Fin m) (z : Fin (h+r) → ℂ) {q : X n m h t r s} (hp : 0 < q.2 e) :
    propagatorAlong (frame D m h t r s) (G.edgeMap e) z q =
      ExteriorAlgebra.map (proj D m h t r s)
        (propagatorAlong (graphFrame n m (h+r) (t+s)) (G.edgeMap e) z q) :=
  propagatorAlong_comp _ _ (ContinuousLinearMap.id ℝ _) Subtype.val
    (fun _ => rfl) (fun _ => rfl) (G.edgeMap e) z hp

def product (h t r s : ℕ) (z : Fin m → Fin (h+r) → ℂ) :
    Form (X n m h t r s) (Dir D m h t r s) :=
  (List.ofFn fun e => propagatorAlong (frame D m h t r s) (G.edgeMap e) (z e)).prod

def form (h t r s : ℕ) (lam : Fin n → Fin (h+r) → ℂ) (z : Fin m → Fin (h+r) → ℂ) :
    Form (X n m h t r s) (Dir D m h t r s) :=
  Form.ofFun (planeWave lam) * product D G h t r s z

theorem sym (f : X n m h t r s →L[ℝ] ℂ) :
    (frame D m h t r s).sym f = ExteriorAlgebra.map (proj D m h t r s)
      ((graphFrame n m (h+r) (t+s)).sym f) := by
  rw [Frame.sym_eq_ι_symVec,Frame.sym_eq_ι_symVec,ExteriorAlgebra.map_apply_ι]
  rfl

theorem closed (lam : Fin n → Fin (h+r) → ℂ) (z : Fin m → Fin (h+r) → ℂ)
    {q : X n m h t r s} (hp : ∀ e, 0 < q.2 e) :
    Form.d (frame D m h t r s) (form D G h t r s lam z) q = 0 := by
  refine prodAlong_closed _ (fun e => G.edgeMap e) z (planeWave lam) hp ?_ ?_
  · intro e a
    rw [sym,G.edgeMap_hol,map_zero]
  · intro S
    have hw := planeWave_logDiff lam ⊥ q
    have hz := hw.d_mem
    rw [Submodule.mem_bot,Form.d_ofFun_eq_sym _ hw.1.hasFDerivAt] at hz
    refine ⟨hw.1,0,S.zero_mem,?_⟩
    rw [Form.d_ofFun_eq_sym _ hw.1.hasFDerivAt,sym,hz,map_zero,smul_zero]

end HTProof.Graph.Defect
end
