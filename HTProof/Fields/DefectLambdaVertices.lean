module

public import HTProof.Fields.DefectLambdaSource
public import HTProof.Fields.DefectPermute

/-!
# The momentum polynomial of a graph after a permutation of the vertices

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). Let `π` be a permutation of the
vertices of a connected graph, which maps the set `D` of the vertices on the defect to `E`. The
momentum polynomial of the graph changes by the sign for the permutation of the volume forms of the
vertices, modulo the total momenta along the defect (`vertex_relation`). For inputs with momenta
these are permuted too, and the relation holds modulo the total momenta shifted by the momentum of
the output (`reduce_vertices`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Filter Topology Koszul
variable (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D) (A : Graph (n+1) m) (hc : 0 < r+s)
  (hd : D.Nonempty) (hg : A.Connected) (hm : 0 < m)

include he in
/-- The set of the vertices on the defect after the permutation is the image of the set before. -/
theorem marked_image : E = D.map π.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [he]
  exact (Finset.mem_map' π.toEmbedding).symm

include he hd hg hm in
/-- After a permutation `π` of the vertices the momentum polynomial changes by the sign for the
permutation of the volume forms, modulo the total momenta along the defect. -/
theorem vertex_relation (t : ℕ) (q : List (Fin m × Fin (h+r))) :
    substitute π (h+r) (Marked.symbol E (A.permVertices π) t hc q) -
      fieldMove (width D h t r s) π • Marked.symbol D A t hc q ∈
        ideal (n+1) r (0 : Lambda.Mom h) := by
  refine action_kernel (t := t) (s := s) 0 _ fun a => ?_
  have hd' : E.Nonempty := by rw [marked_image D E π he]; exact hd.map
  let b : Probe (n+1) h t r s := ⟨_,a.test.partialJet π []⟩
  have hb := symbol_limit E _ hc hd' (hg.permVertices π) hm q b
  have ha := (symbol_limit D A hc hd hg hm q a).const_mul (fieldMove (width D h t r s) π)
  have hp := action_substitute a π [] (Marked.symbol E (A.permVertices π) t hc q)
  rw [show variablesOf ([] : List (Fin (n+1) × Fin (h+r))) = 1 by simp [variablesOf],one_mul] at hp
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,← hp]
  refine tendsto_nhds_unique (hb.congr fun L => ?_) ha
  dsimp only [b]
  rw [← permForm_eq_partialJet,surface_vertices D E π he,Marked.vertex_sign,mul_left_comm]

variable (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- Let the vertices be permuted by `π`, together with the letters at them and the momenta of the
inputs. The momenta `source` of the vertices are then permuted too. -/
theorem source_substitute (P : Jets (Fin (n+1)) (h+r)) :
    aeval (source ρ μ) (substitute π (h+r) P) =
      aeval (source (π ∘ ρ) (μ ∘ π.symm)) P := by
  suffices (aeval (source ρ μ)).comp (substitute π (h+r)) =
      aeval (source (π ∘ ρ) (μ ∘ π.symm)) from DFunLike.congr_fun this P
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  simp [substitute,jetAt,source,← Equiv.eq_symm_apply]

include he hd hg hm in
/-- **After a permutation `π` of the vertices**, of the letters at them and of the momenta of the
inputs the contraction of the edges changes by the sign for the permutation of the volume forms,
modulo the total momenta shifted by the momentum of the output. -/
theorem reduce_vertices (t : ℕ) (U : EdgeJets m (Fin k) (h+r)) :
    Marked.reduce E (A.permVertices π) (source (π ∘ ρ) (μ ∘ π.symm)) t hc U -
      fieldMove (width D h t r s) π • Marked.reduce D A (source ρ μ) t hc U ∈
        ideal k r (tangent μ) := by
  induction U using wordJet_induction with
  | add U V hu hv =>
    rw [map_add,map_add,smul_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet,← List.prod_ofFn],
      Marked.reduce_word,Marked.reduce_word]
    have H := Ideal.mul_mem_left _ P (source_mem ρ μ (vertex_relation D E π he A hc hd hg hm t (List.ofFn q)))
    simpa only [map_sub,map_smul,mul_sub,mul_smul_comm,source_substitute] using H

end HTProof.Pairing.Defect.Momentum
end
