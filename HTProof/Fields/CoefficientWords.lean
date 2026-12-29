module

public import HTProof.Fields.MarkedCoefficient
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Coefficients of ordered words and the marked slot

Layers F and D, statements F2 and D1. Collect coefficients in the
inherited order on any subset of the inputs. For two inputs of parity
zero this is their product (`collect_two`). At a final input of field
degree p each preceding coefficient acquires its crossing sign with p.
Nilpotence bounds the number of inputs.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {n k : ℕ} {R : Type} [Ring R] [Algebra ℂ R]

theorem pairs_map (b : Fin n → Fin n → ℂ) (e : Fin k → Fin n) (l : List (Fin k)) :
    koszulPairs b (l.map e) = koszulPairs (fun i j => b (e i) (e j)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,koszulPairs,List.map_map,ih,koszulPairs]; rfl

theorem pairs_last (b : Fin n → Fin n → ℂ) (l : List (Fin n)) (a : Fin n) :
    koszulPairs b (l ++ [a]) =
      (l.map (fun i => b i a)).prod * koszulPairs b l := by
  induction l with
  | nil => simp [koszulPairs]
  | cons i l ih =>
    rw [List.cons_append,koszulPairs,ih,koszulPairs,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil]
    ring

theorem indices_eq (B : Finset (Fin n)) (hb : B.card = k) :
    indices B = List.ofFn (B.orderEmbOfFin hb) := by
  subst k
  rfl

theorem indices_univ :
    indices (Finset.univ : Finset (Fin n)) = List.ofFn (id : Fin n → Fin n) := by
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [indices_eq _ hc,← Finset.orderEmbOfFin_unique hc (f := id)
    (fun _ => Finset.mem_univ _) strictMono_id]

/-- The product of two coefficients in their order, with the sign of the first coefficient and the
second word. -/
theorem collect_two_signed (f t : Fin 2 → ℕ) (r : Fin 2 → R) :
    collect f t r Finset.univ = interchange (t 0) (f 1) • (r 0 * r 1) := by
  rw [collect,indices_univ]
  simp [koszulPairs]

/-- The product of two coefficients of parity zero, in their order. -/
theorem collect_two (f : Fin 2 → ℕ) (r : Fin 2 → R) :
    collect f (fun _ => 0) r Finset.univ = r 0 * r 1 := by
  rw [collect_two_signed,interchange,zero_mul,pow_zero,one_smul]

/-- A sum over a set, along its increasing enumeration. -/
theorem sum_restrict {M : Type*} [AddCommMonoid M] (u : Fin n → M) (B : Finset (Fin n))
    (hb : B.card = k) : ∑ i, (u ∘ B.orderEmbOfFin hb) i = ∑ i ∈ B, u i := by
  rw [← Finset.sum_coe_sort B]
  exact Fintype.sum_equiv (B.orderIsoOfFin hb).toEquiv _ _ fun _ => rfl

variable (f t : Fin n → ℕ) (r : Fin n → R) (B : Finset (Fin n))

/-- The product of the coefficients with places in `B`, as a product over the increasing enumeration
of `B`. -/
theorem collect_restrict (hb : B.card = k) :
    collect (f ∘ B.orderEmbOfFin hb) (t ∘ B.orderEmbOfFin hb)
      (r ∘ B.orderEmbOfFin hb) Finset.univ = collect f t r B := by
  rw [collect,collect,indices_univ,indices_eq B hb]
  have he : List.ofFn (B.orderEmbOfFin hb) =
      (List.ofFn (id : Fin k → Fin k)).map (B.orderEmbOfFin hb) := by
    rw [List.map_ofFn]; rfl
  rw [he,pairs_map,List.map_map]
  rfl

def finalWord {M : Type} (v : Fin n → M) (p : M) : Fin (n+1) → M :=
  Fin.snoc v p

theorem collect_final_any (p : ℕ) (y : R) (b : ℕ) :
    collect (finalWord f p) (finalWord t b) (finalWord r y) Finset.univ =
      interchange (∑ i, t i) p • (collect f t r Finset.univ * y) := by
  have hi : indices (Finset.univ : Finset (Fin (n+1))) =
      ((indices Finset.univ).map (Fin.castSucc : Fin n → Fin (n+1))) ++ [Fin.last n] := by
    rw [indices_univ,indices_univ,List.ofFn_succ',List.map_ofFn,List.concat_eq_append]
    rfl
  have he : (∏ i, interchange (t i) p) = interchange (∑ i, t i) p := by
    simp only [interchange,Finset.prod_pow_eq_pow_sum,Finset.sum_mul]
  rw [collect,hi,pairs_last,pairs_map,List.map_map,indices_prod,
    List.map_append,List.map_map,List.prod_append,collect]
  simp only [Function.comp_def,finalWord,Fin.snoc_castSucc,Fin.snoc_last,he,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_smul,smul_mul_assoc]

theorem collect_final (p : ℕ) (y : R) :
    collect (finalWord f p) (finalWord t 0) (finalWord r y) Finset.univ =
      interchange (∑ i, t i) p • (collect f t r Finset.univ * y) :=
  collect_final_any _ _ _ _ _ 0

/-- The product of the coefficients with places in `B` and a last factor one, for a last word of
degree `p`. -/
theorem collect_mark (p : ℕ) :
    collect (finalWord (f ∘ B.orderEmbOfFin rfl) p) (finalWord (t ∘ B.orderEmbOfFin rfl) 0)
      (finalWord (r ∘ B.orderEmbOfFin rfl) 1) Finset.univ =
      interchange (∑ i ∈ B, t i) p • collect f t r B := by
  rw [collect_final,sum_restrict,collect_restrict,mul_one]

theorem collect_mem {I : Ideal R} (hr : ∀ i, r i ∈ I) :
    collect f t r Finset.univ ∈ I^n := by
  have hm (l : List (Fin n)) : (l.map r).prod ∈ I^l.length := by
    induction l using List.reverseRecOn with
    | nil => simp [Submodule.pow_zero,Ideal.one_eq_top]
    | append_singleton l i h =>
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
        List.length_append,List.length_singleton,Submodule.pow_succ]
      exact Ideal.mul_mem_mul h (hr i)
  have h := hm (List.ofFn (id : Fin n → Fin n))
  rw [List.length_ofFn] at h
  rw [collect,indices_univ,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ h

theorem collect_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥) (hr : ∀ i, r i ∈ I)
    (hn : b ≤ n) : collect f t r Finset.univ = 0 := by
  have hz := Ideal.pow_le_pow_right (I := I) hn
  rw [hb] at hz
  exact Ideal.mem_bot.mp (hz (collect_mem f t r hr))

end HTProof.Pairing.Koszul
end
