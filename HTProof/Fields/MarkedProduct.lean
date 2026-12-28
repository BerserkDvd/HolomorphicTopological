module

public import HTProof.Fields.MarkedDegrees
public import HTProof.Fields.ThetaOutput
public import HTProof.Fields.OutputPermutation

/-!
# Commuting the marked coefficient with exterior inputs

Layer F, statement F1. The coefficient at the marked vertex is
θ times a central loop weight times the collected coefficients
of the selected words, in the chosen inner order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {m n k : ℕ}
  {t : Fin (n+1) → ℕ} {r : Fin (n+1) → R} {z : R}

theorem pass_collect (f v : Fin m → ℕ) (u : Fin m → R) (x : R) (a : ℕ)
    (hx : ∀ i, x * u i = interchange a (v i) • (u i * x)) :
    x * collect f v u Finset.univ =
      interchange a (∑ i, v i) • (collect f v u Finset.univ * x) := by
  have hm (l : List (Fin m)) :
      x * (l.map u).prod = (l.map fun i => interchange a (v i)).prod • ((l.map u).prod * x) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← mul_assoc,hx,
        smul_mul_assoc,mul_assoc,ih,mul_smul_comm,← mul_assoc,mul_smul]
  rw [collect,mul_smul_comm,hm,indices_prod,smul_mul_assoc,smul_comm]
  simp only [interchange,Finset.prod_pow_eq_pow_sum,Finset.mul_sum]

theorem reverse_exchange (x y : R) (a b : ℕ)
    (h : x*y = interchange a b • (y*x)) : y*x = interchange b a • (x*y) := by
  conv_rhs => rw [h,smul_smul,show interchange b a = interchange a b by
    rw [interchange,interchange,mul_comm],interchange_sq,one_smul]

def markedProduct (z h : R) (f v : Fin m → ℕ) (u : Fin m → R) :=
  z * (h * collect f v u Finset.univ)

theorem markedProduct_sq (h : R) (f v : Fin m → ℕ) (u : Fin m → R)
    (hh : Commute h z) (hz : ∀ i, z * u i = (-1 : ℂ)^v i • (u i * z)) (hs : z*z = 0) :
    markedProduct z h f v u * markedProduct z h f v u = 0 := by
  have he := pass_collect f v u z 1 (by simpa [interchange] using hz)
  unfold markedProduct
  rw [← mul_assoc,← mul_assoc z h,← hh.eq,mul_assoc h,he,mul_smul_comm,smul_mul_assoc,
    mul_assoc h,mul_assoc _ z z,hs,mul_zero,mul_zero,smul_zero,zero_mul]

theorem pass_marked (h : R) (f v : Fin m → ℕ) (u : Fin m → R) (a : ℕ) (x : R)
    (hh : Commute h x) (hz : z*x = (-1 : ℂ)^a • (x*z))
    (hx : ∀ i, x * u i = interchange a (v i) • (u i * x)) :
    x * markedProduct z h f v u =
      interchange a ((∑ i, v i)+1) • (markedProduct z h f v u * x) := by
  have he := reverse_exchange z x 1 a (by simpa [interchange] using hz)
  rw [markedProduct,← mul_assoc,he,smul_mul_assoc,mul_assoc,← mul_assoc x,← hh.eq,
    mul_assoc h,pass_collect _ _ _ _ _ hx,mul_smul_comm,mul_smul_comm,
    smul_smul,interchange_add,mul_comm (interchange a 1),mul_assoc,mul_assoc]

variable (B : Finset (Fin (n+1))) (hB : B.card = k+1)

def innerOrder (π : Equiv.Perm (Fin (k+1))) :=
  B.orderEmbOfFin hB ∘ π.symm

theorem innerOrder_sum (t : Fin (n+1) → ℕ) (π : Equiv.Perm (Fin (k+1))) :
    ∑ i, (t ∘ innerOrder B hB π) i = ∑ i ∈ B, t i := by
  rw [← Finset.sum_coe_sort B]
  exact Fintype.sum_equiv (π.symm.trans (B.orderIsoOfFin hB).toEquiv) _ _ fun _ => rfl

theorem marked_commutes (π : Equiv.Perm (Fin (k+1))) (f : Fin (n+1) → ℕ)
    (h : R) (hh : ∀ x, Commute h x) (hr : SuperCommutes t r)
    (hz : OddAgainst t r z) (hs : z*z = 0) :
    let e := innerOrder B hB π
    SuperCommutes (finalWord (t ∘ Bᶜ.orderEmbOfFin rfl) ((∑ i ∈ B, t i)+1))
      (finalWord (r ∘ Bᶜ.orderEmbOfFin rfl) (markedProduct z h (f ∘ e) (t ∘ e) (r ∘ e))) := by
  intro e
  let y := markedProduct z h (f ∘ e) (t ∘ e) (r ∘ e)
  have hc (i : Fin (n+1)) :
      r i * y = interchange (t i) ((∑ j ∈ B, t j)+1) • (y * r i) := by
    rw [← innerOrder_sum B hB t π]
    exact pass_marked h (f ∘ e) (t ∘ e) (r ∘ e) _ _ (hh _) (hz i) fun j => hr i (e j)
  have hy : y*y = 0 := markedProduct_sq _ _ _ _ (hh z) (fun i => hz (e i)) hs
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp only [finalWord,Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply]
  · rw [hy,smul_zero]
  · exact reverse_exchange _ _ _ _ (hc _)
  · exact hc _
  · exact hr _ _

end HTProof.Pairing.Koszul
end
