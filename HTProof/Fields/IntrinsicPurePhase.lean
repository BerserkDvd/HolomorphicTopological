module

public import HTProof.Fields.IntrinsicVolumePhase

/-!
# The signs of the graphs with one kind of vertices

Layer F, for statement D8 of `SPEC.md`, section 7. The proof of the Ward identity compares a graph
`Γ` with bulk and defect vertices with the graph `Γ[C]` on a set `C` of vertices and the contracted
graph `Γ(C)`. One of these two graphs can have vertices of one kind only. Then it is a graph of a
theory without a defect, whose sums contain no signs. In the following two cases the sign `sign` of
such a graph is `1`.

* `intrinsic_sign`: if all vertices are on the defect and all edges are defect edges, the signs of
  the amplitude and of the boundary terms are `1`.
* `unmarked_sign`: for a graph `Γ` with bulk vertices only and `τ(Γ) = 0` the sign of the boundary
  terms is `1`. The factor `bulkPhase` of the sign is chosen for this.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ}

/-- If all vertices are on the defect and all edges are defect edges, the sign of the graph is `1`,
for the amplitude and for the boundary terms. -/
theorem intrinsic_sign {face : ℕ} (hf : face ≤ 1) :
    sign (Finset.univ : Finset (Fin (n+1))) (Finset.univ : Finset (Fin m))
      face h t r s = 1 := by
  have hu : wickPhase (Finset.univ : Finset (Fin m)) h t r s = 1 :=
    uniform_phase _ (d := h+t) fun i => by simp [Graph.Defect.Intrinsic.edgeDegree]
  have hz := Nat.choose_eq_zero_of_lt (show face < 2 by omega)
  simp [sign,hu,bulkPhase,correctionPower,reducedBulk,countPhase,hz]

private theorem pairs_even (k : ℕ) :
    (-1 : ℂ)^((2*k).choose 2) = (-1)^k := by
  have hs : (-1 : ℂ)^(k*k) = (-1)^k := by simpa using square_sign k 1
  rw [two_mul,choose_pairs,pow_add,pow_add,negOne_sq,one_mul,hs]

private theorem pairs_odd (k : ℕ) :
    (-1 : ℂ)^((2*k+1).choose 2) = (-1)^k := by
  rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_add,pairs_even,
    (even_two.mul_right _).neg_one_pow,one_mul]

private theorem odd_degree (z : ℕ)
    (ht : (2*z+1)*n + m = (2*z+1)*m + (2*z+1+1)) :
    (-1 : ℂ)^(correctionPower (n+1) m (2*z+1)) = (-1)^((n+1).choose 2) := by
  have hn : Even n := by
    rw [add_mul,add_mul (2*z) 1 m,mul_assoc,mul_assoc 2 z m,one_mul,one_mul] at ht
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨k,hk⟩ := hn
  rw [← two_mul] at hk
  subst n
  have hh : ¬ Even (2*z+1) := by simp
  have eq : (z+1)*(2*k+1)+z*m = k+2*(2*z*k+k) := by
    have ha : 2*((z+1)*(2*k+1)+z*m) = 2*(k+2*(2*z*k+k)) := by
      linear_combination -ht
    omega
  rw [correctionPower,ite_eq_right hh,show (2*z+1)/2 = z by omega,eq,pow_add,
    (even_two.mul_right _).neg_one_pow,mul_one,pairs_odd]

private theorem even_degree (z : ℕ)
    (ht : 2*z*n + m = 2*z*m + (2*z+1)) :
    (-1 : ℂ)^(correctionPower (n+1) m (2*z)) = (-1)^((m+1).choose 2) := by
  have hm : Odd m := by
    rw [mul_assoc,mul_assoc 2 z m] at ht
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨k,rfl⟩ := hm
  have eq : z*(n+1)+(z+1)*(2*k+1) = k+1+2*(2*z*k+2*z) := by
    have ha : 2*(z*(n+1)+(z+1)*(2*k+1)) = 2*(k+1+2*(2*z*k+2*z)) := by
      linear_combination ht
    omega
  rw [correctionPower,ite_eq_left (even_two.mul_right _),show 2*z/2 = z by omega,eq,pow_add,
    (even_two.mul_right _).neg_one_pow,mul_one,show 2*k+1+1 = 2*(k+1) by ring,pairs_even]

/-- For `n` bulk vertices, `m` bulk edges, no other vertices and edges, and `d n = (d-1) m + d + 1`
with the dimension `d` of the bulk, the sign of the boundary terms is `1`. -/
theorem bulk_sign (hd : 0 < h+r+(t+s))
    (ht : (h+r+(t+s))*n = (h+r+(t+s)-1)*m + (h+r+(t+s)+1)) :
    sign (∅ : Finset (Fin n)) (∅ : Finset (Fin m)) 1 h t r s = 1 := by
  have hu : wickPhase (∅ : Finset (Fin m)) h t r s = 1 :=
    uniform_phase _ (d := h+r+(t+s)) fun i => by simp [Graph.Defect.Intrinsic.edgeDegree]
  have hh : (h+r+(t+s))*n+m = (h+r+(t+s))*m + (h+r+(t+s)+1) := by
    rw [ht,add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ h+r+(t+s) from hd)]
  simp only [sign,hu,mul_one,bulkPhase,countPhase,reducedBulk,Finset.compl_empty,
    Finset.card_univ,Fintype.card_fin,Finset.not_nonempty_empty,ite_false,Finset.card_empty,
    zero_mul,zero_add]
  have he : Even (h+r+(t+s)) ↔ (Even (h+t) ↔ Even (r+s)) := by
    rw [show h+r+(t+s) = h+t+(r+s) by omega,Nat.even_add]
  rcases Nat.even_or_odd (r+s) with hc|hc
  · rw [(hc.mul_right _).neg_one_pow,one_mul]
    split
    · rename_i hU
      exact ((he.mpr (iff_of_true hU hc)).mul_right _).neg_one_pow
    rfl
  have ho := Nat.not_even_iff_odd.mpr hc
  rw [pow_mul,hc.neg_one_pow]
  split
  · rename_i hU
    have hp : Odd (h+r+(t+s)) := Nat.not_even_iff_odd.mp fun hH => ho ((he.mp hH).mp hU)
    rw [pow_mul _ (h+r+(t+s)),hp.neg_one_pow]
    obtain ⟨z,hz⟩ := hp
    rw [hz] at hh ⊢
    rw [odd_degree _ hh,negOne_sq]
  rename_i hU
  obtain ⟨z,hz⟩ := he.mpr (iff_of_false hU ho)
  rw [← two_mul] at hz
  rw [hz] at hh ⊢
  rw [even_degree _ hh,negOne_sq]

/-- For a graph with bulk vertices only and `τ = 0` the sign of the boundary terms is `1`. -/
theorem unmarked_sign (B : Graph n m) (hd : 0 < h+r+(t+s))
    (ht : Graph.Defect.Intrinsic.tau ∅ B ∅ Finset.univ h t r s = 0) :
    sign (∅ : Finset (Fin n)) (∅ : Finset (Fin m)) 1 h t r s = 1 := by
  have hu : B.edgeSet Finset.univ = Finset.univ := by ext; simp [Graph.mem_edgeList]
  have hB : Graph.Defect.tau ∅ B Finset.univ h t r s = 0 := by
    simpa [Graph.Defect.Intrinsic.tau] using ht
  apply bulk_sign hd
  have hh := Defect.degree_count _ _ B hd hB
  rw [profile_parts,hu] at hh
  simpa [rootDegree,show h+t+(r+s) = h+r+(t+s) by omega] using hh

end HTProof.Pairing.Defect.Intrinsic
end
