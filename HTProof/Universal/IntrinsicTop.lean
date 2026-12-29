module

public import HTProof.Universal.DefectTop
public import HTProof.Universal.IntrinsicFacePull

/-!
# For `τ(Γ) = 0` only the volume part of the test form contributes

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The dimension of the defect may
be zero.

On the face of the edge `e` the density for a constant test form `a` is `traceForm`, the coefficient
of all differentials in `dt_e` times `a` times the propagators. Let `τ(Γ) = 0`, and let the vertex
`v` be on the defect. Then the differentials of the positions of all vertices can be identified with
those of `v` (`trace_partial`), whose normal differentials are zero. By counting, all differentials
along the defect have to occur (`dir_tight`, `trace_short`).

So the density is the coefficient `scalarTrace` of the volume along the defect in `a`, after this
identification, times the density for the volume at `v` (`trace_scalar`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)} {v : Fin n}

/-- If `τ(Γ) = 0` and there is a vertex on the defect, the number of all differentials is at least
the degree of the product of the propagators, plus one for a `dt`, plus the dimension of the
defect. -/
theorem dir_tight (hd : D.Nonempty) (ht : tau D G E Finset.univ h t r s = 0) :
    ((h+t)*m + (r+s)*Eᶜ.card) + 1 + (h+t) ≤ Fintype.card (Dir D m h t r s) := by
  refine le_trans ?_ (dir_lower D)
  have h₁ := Finset.card_pos.mpr hd
  have h₂ : D.card + Dᶜ.card = n := by simp
  have h₃ : E.card + Eᶜ.card = m := by simp
  have hu : G.edgeSet Finset.univ = Finset.univ := by ext; simp [edgeSet,edgeList]
  rw [tau,hu,Finset.univ_inter] at ht
  simp [Defect.tau,Graph.tau,loss,edgeList] at ht
  zify [h₁] at h₂ h₃ ht ⊢
  nlinarith

/-- Let `f` be a family of different differentials of the positions. Suppose that the degree of the
product of the propagators, plus one for a `dt`, plus the number of the members of `f` is at most
the number of all differentials. Then a monomial in the members of `f` in which not all of them
occur gives the density zero. -/
theorem trace_short_of_card {A : Type} [LinearOrder A] [Fintype A]
    {f : A → PosDir n (h+r) (t+s)} (hf : Function.Injective f)
    (hc : ((h+t)*m + (r+s)*Eᶜ.card) + 1 + Fintype.card A ≤ Fintype.card (Dir D m h t r s))
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (I : Finset A) (hi : I ≠ Finset.univ) :
    traceForm D G E e p (Grassmann.ext f (monomial I)) = 0 := by
  let W := fun j => proj D m h t r s
    (Pi.single (Sum.inlₗ (f j)) 1)
  have hw : pullForm D m h t r s (Grassmann.ext f (monomial I)) =
      ((I.sort.map W).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [monomial_sorted,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
    simp only [Function.comp_def,ext_θ hf,pullForm,AlgHom.comp_apply,posEmbed_θ]
    simp only [θ,ExteriorAlgebra.map_apply_ι,W]
  let V := vectors D G E p
  have hi' : I.card < Fintype.card A := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hi)
  have hs := coeff_univ_prod_ι_eq_zero (proj D m h t r s (timeVec e) ::
      (I.sort.map W ++ (List.finRange m).flatMap V)) (by
    refine lt_of_lt_of_le ?_ (hc)
    have hx : ((List.finRange m).filter fun e => e ∉ E).length = Eᶜ.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1
      ext
      simp
    simp only [V,List.length_cons,List.length_append,List.length_map,Finset.length_sort,
      length,List.length_finRange,hx]
    omega)
  rw [List.map_cons,List.prod_cons,List.map_append,List.prod_append] at hs
  unfold V at hs
  simp only [traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,hw]
  obtain ⟨c,hc'⟩ := scalar_multiple D G E hp (0 : Fin m → Fin (h+r) → ℂ) (List.finRange m)
  rw [product,List.ofFn_eq_map,hc',mul_smul_comm,mul_smul_comm,map_smul,
    hs,smul_zero]

/-- Let `τ(Γ) = 0`, and let there be a vertex on the defect. A monomial in the differentials along
the defect of one vertex `v` in which not all of them occur gives the density zero. -/
theorem trace_short (hd : D.Nonempty) (ht : tau D G E Finset.univ h t r s = 0)
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (v : Fin n) (I : Finset (Fin h ⊕ₗ Fin t)) (hi : I ≠ Finset.univ) :
    traceForm D G E e p (pushTip v h t r s (monomial I)) = 0 := by
  apply trace_short_of_card tip_inj _ e hp I hi
  simpa only [Fintype.card_lex,Fintype.card_sum,Fintype.card_fin] using dir_tight hd ht

/-- **The density depends only on the volume part of the test form**, if `τ(Γ) = 0` and the vertex
`v` is on the defect: it is the coefficient `scalarTrace` of the test form times the density for the
volume along the defect at `v`. -/
theorem trace_scalar (hv : v ∈ D) (ht : tau D G E Finset.univ h t r s = 0)
    (e : Fin m) {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    traceForm D G E e p a =
      scalarTrace n h t r s a * traceForm D G E e p (rootVolume v h t r s) := by
  have he : e ∈ G.edgeList Finset.univ := by simp [mem_edgeList]
  have hx : traceForm D G E e p a =
      traceForm D G E e p (pushTip v h t r s (tangentPull n h t r s a)) := by
    rw [trace_partial hp ht he (fun _ => v) (fun _ => .inr ⟨Finset.mem_univ _,Finset.mem_univ _⟩) a]
    simp only [traceForm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,pull_tip hv]
  let z := tangentPull n h t r s a
  have hz : z = ∑ I, coeff I z • monomial I := (monomial.sum_repr _).symm
  rw [hx]
  change traceForm D G E e p (pushTip v h t r s z) = _
  conv_lhs => rw [hz]
  rw [map_sum,map_sum,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [map_smul,map_smul,smul_eq_mul]
    rfl
  · intro I _ hi
    rw [map_smul,map_smul,trace_short ⟨v,hv⟩ ht e hp v I hi,smul_zero]

end HTProof.Graph.Defect.Intrinsic
end
