module

public import HTProof.Fields.CoefficientOrder

/-!
# Selecting bijections of test components

Layer F, F3. Each component has a nonempty block of Grassmann
generators, disjoint from the others. Pick a coefficient nonzero
on their ordered product. Scaling one generator per block shows
that this coefficient sees only tuples using every component once.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Grassmann Koszul
open scoped Classical

variable {σ : Type} [LinearOrder σ] [Fintype σ] {k n : ℕ}
  (s : Fin k → Finset σ)

def tagProduct (j : Fin n → Fin k) : Grassmann σ :=
  ((indices Finset.univ).map fun i => monomial (s (j i))).prod

private theorem product_ne (hs : Pairwise fun i j => Disjoint (s i) (s j)) :
    tagProduct s id ≠ 0 := by
  let u := fun i => List.ofFn ((s i).orderEmbOfFin rfl)
  have hu (i) (a : σ) (ha : a ∈ u i) : a ∈ s i := by
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ha
    exact (s i).orderEmbOfFin_mem _ b
  have hd (l : List (Fin k)) (hl : l.Nodup) : (l.flatMap u).Nodup := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons]
      refine List.Nodup.append (List.nodup_ofFn.mpr ((s i).orderEmbOfFin rfl).injective)
        (ih hl.2) ?_
      intro a ha hb
      obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
      exact Finset.disjoint_left.mp (hs (show i ≠ j from fun he => hl.1 (he ▸ hj)))
        (hu i _ ha) (hu j _ hb)
  have ht (l : List (Fin k)) :
      (l.map fun i => monomial (s i)).prod = ((l.flatMap u).map θ).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih,
        monomial_eq_prod_θ (s i) rfl]
      simp [u,List.map_ofFn,Function.comp_def]
  intro hz
  have he := berezin_prod_θ _ (hd (indices Finset.univ) (indices_nodup _))
  rw [← ht,show ((indices Finset.univ).map fun i => monomial (s i)).prod = 0 from hz,
    map_zero] at he
  exact zero_ne_one he

private theorem scaled (t : Fin k → σ) (ht : ∀ i j, t i ∈ s j ↔ i = j)
    (j : Fin n → Fin k) (i : Fin k) :
    scale (fun x => if x = t i then 2 else 1) (tagProduct s j) =
      (2 : ℂ) ^ (Finset.univ.filter (fun b => j b = i)).card • tagProduct s j := by
  let κ := fun x => if x = t i then (2 : ℂ) else 1
  let f := fun b => if j b = i then (2 : ℂ) else 1
  have hb (b) : scale κ (monomial (s (j b))) = f b • monomial (s (j b)) := by
    simp only [scale_monomial,κ,Finset.prod_ite_eq',ht,f,eq_comm]
  have he (l : List (Fin n)) :
      scale κ (l.map fun b => monomial (s (j b))).prod =
      (l.map f).prod • (l.map fun b => monomial (s (j b))).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,map_mul,hb,ih,List.map_cons,List.prod_cons,
        smul_mul_assoc,mul_smul_comm,smul_smul]
  unfold tagProduct
  change scale κ _ = _
  rw [he,indices_prod]
  simp only [f,← Finset.prod_filter,Finset.prod_const]

theorem select_tags (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (t : Fin k → σ) (ht : ∀ i j, t i ∈ s j ↔ i = j) :
    ∃ K, coeff K (tagProduct s id) ≠ 0 ∧ ∀ {n : ℕ} (j : Fin n → Fin k),
      coeff K (tagProduct s j) ≠ 0 → Function.Bijective j := by
  obtain ⟨K,hK⟩ : ∃ K, coeff K (tagProduct s id) ≠ 0 := by
    by_contra! he
    exact product_ne s hs (monomial.ext_elem fun K => by rw [map_zero]; exact he K)
  refine ⟨K,hK,?_⟩
  intro n j hj
  have hc (i : Fin k) : (Finset.univ.filter (fun b => j b = i)).card = 1 := by
    have hh {l : ℕ} (u : Fin l → Fin k) (hu : coeff K (tagProduct s u) ≠ 0) :
        (2 : ℂ)^(Finset.univ.filter (fun b => u b = i)).card =
          ∏ x ∈ K, (if x = t i then 2 else 1) := by
      apply mul_right_cancel₀ hu
      rw [← smul_eq_mul,← map_smul,← scaled s t ht,coeff_scale]
    have h := (hh j hj).trans (hh id hK).symm
    have h' := congrArg (‖·‖) h
    simp only [norm_pow,Complex.norm_ofNat,id_eq,Finset.filter_eq',Finset.mem_univ,
      ite_true,Finset.card_singleton] at h'
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h'
  have he (i) := Finset.card_eq_one.mp (hc i)
  simp only [Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] at he
  constructor
  · intro x y h
    obtain ⟨b,hb⟩ := he (j y)
    exact ((hb x).mp h).trans ((hb y).mp rfl).symm
  · intro i
    obtain ⟨b,hb⟩ := he i
    exact ⟨b,(hb b).mpr rfl⟩

end HTProof.Pairing.Probe
end
