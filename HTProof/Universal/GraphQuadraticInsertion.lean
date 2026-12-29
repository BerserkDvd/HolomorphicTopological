module

public import HTProof.Universal.GraphQuadraticSign
public import HTProof.Universal.GraphCollisionMomentum

/-!
# Statement U7: the quadratic identity

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.u7`: let `H + T ≥ 1`, and let `Γ` be a connected graph with `τ(Γ) = 1` and `τ(Γ[S]) ≥ 0` for
every set `S` of at least two vertices. Then `∑_S σ(Γ,S) I_{Γ[S]}(λ+∂; z) · I_{Γ(S)}(λ; z) = 0`, for
each coefficient in the shifts `z`. The sum is over the sets `S` for which `Γ[S]` and `Γ(S)` are
Laman. The new vertex of `Γ(S)` carries the sum of the momenta of the vertices in `S`
(`Graph.quotientLam_last`). The sign `σ(Γ,S)` is `Graph.insertionSign`, as in statement U8(d).

The identity is due to Budzik–Gaiotto–Kulp–Wu–Yu, arXiv:2207.14321, for `(H,T) = (2,0)` and to
Gaiotto–Kulp–Wu, arXiv:2403.13049, in general. They prove it geometrically, for the regions of
integration: the two ends of a one-dimensional family of configurations cancel. The proof here is by
Stokes' theorem on the space of Schwinger times. For `T = 0` the identity is also Theorem 7 of Wang,
arXiv:2401.08113, by the same method. For `(H,T) = (0,1)` it corresponds to the Stokes relation of
Brown–Hu–Panzer, arXiv:2406.12734, Theorem 6.8, for their Pfaffian form, see Balduf–Hu,
arXiv:2503.09558, section 2.3. In Gui–Wang–Williams, arXiv:2510.26608, Theorem 2.25, it gives the
`L∞` relations of the chiral operations on affine space, with any number of inputs.
-/

@[expose] public section

namespace HTProof.Graph

open MvPolynomial

variable {n m s a H T k : ℕ} (G : Graph (n + 1) (m + 1)) (C : Finset (Fin (n + 1)))

noncomputable def quotientLam (lam : Fin n → Fin H → ℂ) (j : Fin Cᶜ.card) :=
  extLam lam (outerVertex C j)

theorem quotientLam_last (lam : Fin n → Fin H → ℂ) :
    extLam (quotientLam C lam) (Fin.last _) = ∑ v ∈ C, extLam lam v := by
  have h := Finset.sum_add_sum_compl C (extLam lam)
  rw [sum_extLam] at h
  have hsum : ∑ j, quotientLam C lam j = ∑ v ∈ Cᶜ, extLam lam v := by
    rw [← Finset.sum_attach Cᶜ, Finset.attach_eq_univ, ← (outerVertex C).toEquiv.sum_comp]
    rfl
  rw [extLam_last, hsum, ← eq_neg_of_add_eq_zero_left h]

theorem quotientLam_eq (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
    (lam : Fin n → Fin H → ℂ) :
    quotientLam C lam = permLam (vertexOrder C hc) lam ∘ (G.collisionSplit C hc he).vout := by
  funext j
  have hv : vertexOrder C hc (outerVertex C j) = ((G.collisionSplit C hc he).vout j).castSucc := by
    change orderVertex C hc (outerVertex C j) = _
    rw [orderVertex, dite_eq_right (Finset.mem_compl.mp (outerVertex C j).prop),
      (outerVertex C).symm_apply_apply]
    rfl
  rw [Function.comp_apply, permLam, ← hv, Equiv.symm_apply_apply]
  rfl

noncomputable def atMomentum (lam : Fin n → Fin H → ℂ) :
    MvPolynomial (G.InsertionVar C H) ℂ →ₐ[ℂ] MvPolynomial (Fin (G.edgeSet C)ᶜ.card × Fin H) ℂ :=
  aeval (Sum.elim (fun p => MvPolynomial.C (extLam lam p.1 p.2)) X)

theorem atMomentum_insertionPoly (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)
    (T : ℕ) (lam : Fin n → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    G.atMomentum C lam (G.insertionPoly C T q) =
      (G.collisionSplit C hc he).pairOperator T (permLam (vertexOrder C hc) lam)
        (G.innerWordOfCard C he q) := by
  let π := vertexOrder C hc
  let S := G.collisionSplit C hc he
  let F := (G.atMomentum C lam).comp ((rename (Split.restore π)).comp (aeval S.netSymbol))
  have hF : F = aeval (fun p : Fin s × Fin H =>
      MvPolynomial.C (permLam π lam (S.vin p.1) p.2) + ∑ j,
        MvPolynomial.C ((G.permVertices π).incidence (S.eout j) (S.vin p.1) : ℂ) *
          (X (j,p.2) : MvPolynomial (Fin (G.edgeSet C)ᶜ.card × Fin H) ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [F, AlgHom.comp_apply, atMomentum, aeval_X, Split.netSymbol, map_add, map_sum,
      map_mul, rename_C, rename_X, aeval_C, Split.restore, Sum.map_inl, Sum.map_inr,
      Sum.elim_inl, Sum.elim_inr, Prod.map_apply, permLam, id]
    rfl
  rw [G.insertionPoly_eq_net C hc he]
  exact DFunLike.congr_fun hF _

/-- The insertion evaluated on the quotient series, including the
exterior letters of the original word. -/
noncomputable def quadraticInsertion (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) : ℂ :=
  (G.contract C).projectiveWeight T (quotientLam C lam)
    (G.atMomentum C lam (G.insertionPoly C T q) * ∏ j, X ((G.outerWord C q).get j))

theorem quadraticAction_eq_insertion (hC : C ∈ G.properLamanSets H T)
    (lam : Fin n → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    G.quadraticAction C T lam q = G.quadraticInsertion C T lam q := by
  have he := (G.mem_properLamanSets.mp hC).2.1
  let hc := G.collision_card he
  let ha := G.collision_edge_card he
  rw [quadraticAction, dite_eq_left he, quadraticInsertion, G.quotientLam_eq C hc ha lam,
    G.atMomentum_insertionPoly C hc ha]
  rfl

/-- **U7** with the insertion polynomial and sign of the Ward identity.
The index set consists precisely of the proper Laman subgraphs with
Laman quotient, by `mem_maximalLamanSets_iff`. -/
theorem u7 (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (ht : G.tau H T Finset.univ = 1) (lam : Fin n → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∑ C ∈ G.maximalLamanSets H T, G.insertionSign C (H + T) *
      G.quadraticInsertion C T lam q = 0 := by
  rw [← G.u7_split hg hs hd ht lam q]
  refine Finset.sum_congr rfl fun C hc => ?_
  obtain ⟨hp,hq⟩ := (G.mem_maximalLamanSets_iff ht).mp hc
  rw [G.quadraticSign_eq_insertionSign hd hp hq, G.quadraticAction_eq_insertion C hp]

end HTProof.Graph
