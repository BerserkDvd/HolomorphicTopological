module

public import HTProof.Fields.IntrinsicVolumeCounts

/-!
# A sign of the numbers of vertices and edges

Layer F, for statement D8 of `SPEC.md`, section 7. Let `p = h+t` and `d = h+r+(t+s)` be the
dimensions of the defect and of the bulk. Let a graph have `a` defect vertices, `b` bulk vertices
and `x` bulk edges. With the binomial coefficient `C(m, 2)` the sign `countPhase` is

* `(-1)^(d C(b+k, 2))` if `p` is even,
* `1` if `p` and `d` are odd,
* `(-1)^(a x + C(x+k, 2))` if `p` is odd and `d` is even.

Here `k = 0` for the amplitude of a graph and `k = 1` for its boundary terms.

`count_split`: let `C` be a set of vertices with `τ(Γ[C]) = 0`. Then the sign of `Γ` for `k = 1` is
the product of the sign of `Γ[C]` for `k = 1`, of the sign of `Γ(C)` for `k = 0` and of the sign
`volumeCrossing` for moving the volume forms of the vertices outside `C` past the propagators of the
edges in `C`. The condition `τ(Γ[C]) = 0` gives the necessary relations between the parities of the
numbers of vertices and edges of `Γ[C]`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n)) (B : Graph n m) (F : Finset (Fin m))

/-- The sign of the numbers of vertices and edges, for `face = 0` that of the amplitude of a graph
and for `face = 1` that of its boundary terms. `D` is the set of the defect vertices and `F` the set
of the defect edges. -/
def countPhase (face : ℕ) (h t r s : ℕ) : ℂ :=
  if Even (h+t) then (-1)^((h+r+(t+s))*(Dᶜ.card+face).choose 2)
  else if Even (r+s) then 1
  else (-1)^(D.card*Fᶜ.card+(Fᶜ.card+face).choose 2)

private theorem edge_balance (i j k x y : ℕ)
    (he : (-1 : ℂ)^x = (-1)^(i+(k+1))) :
    (-1 : ℂ)^((i+j)*(x+y)+(x+y+1).choose 2) =
      (-1)^(i*x+(x+1).choose 2) * (-1)^((j+k)*y+y.choose 2) * (-1)^(j*x) := by
  have hh : (-1 : ℂ)^((i+x+1)*y) = (-1)^(k*y) := by
    rw [pow_mul,pow_mul _ k,pow_add,pow_add,he,pow_add,← mul_assoc,negOne_sq,
      one_mul,pow_add,mul_assoc,negOne_sq, mul_one]
  rw [show x+y+1 = x+1+y by omega,choose_pairs,
    show (i+j)*(x+y)+((x+1).choose 2+y.choose 2+(x+1)*y) =
      i*x+(x+1).choose 2+(j*y+y.choose 2)+j*x+(i+x+1)*y by ring,
    pow_add _ _ ((i+x+1)*y),hh]
  simp only [← pow_add]
  congr 1
  ring

/-- If the dimension of the defect is even, only the bulk vertices in `C` count for the parity of
the sum of the dimensions of the positions. -/
theorem even_plane (hu : Even (h+t)) :
    (-1 : ℂ)^(∑ i ∈ C, width D h t r s i) = (-1)^((h+r+(t+s))*(C \ D).card) := by
  rw [profile_parts,pow_add,(hu.mul_right _).neg_one_pow,one_mul]

/-- The parity of the sum of the degrees of the propagators of the edges in `C`, for a defect of
even dimension and `τ(Γ[C]) = 0`. -/
theorem even_output (hu : Even (h+t))
    (ht : Graph.Defect.Intrinsic.tau D B F C h t r s = 0) :
    (-1 : ℂ)^(∑ i ∈ B.edgeSet C, suspended F h t r s i) =
      (-1)^((h+r+(t+s))*(C \ D).card +
        ((h+r+(t+s))*(if (C ∩ D).Nonempty then 0 else 1) + 1)) := by
  rw [← cut_parity D C B F ht,pow_add,even_plane D C hu,pow_add _ ((h+r+(t+s))*_)]
  congr 1
  rw [rootDegree]
  split
  · rw [mul_zero,add_zero,zero_add,pow_add,hu.neg_one_pow,one_mul]
  · rw [mul_one,show h+t+(r+s) = h+r+(t+s) by omega]

/-- If the dimension of the defect and its codimension are odd, the sum of the degrees of the
propagators of the edges in `C` has the parity of the number of the bulk edges in `C`. -/
theorem odd_output (hu : Odd (h+t)) (hc : Odd (r+s)) :
    (-1 : ℂ)^(∑ i ∈ B.edgeSet C, suspended F h t r s i) =
      (-1)^(innerSpecies B F C)ᶜ.card := by
  rw [suspended_parts,pow_add,((hu.add_odd odd_one).mul_right _).neg_one_pow,
    one_mul,pow_mul,hc.neg_one_pow]

/-- If the dimension of the defect and its codimension are odd and `τ(Γ[C]) = 0`, the number of the
bulk edges in `C` is determined modulo two by the number of the defect vertices in `C`. -/
theorem odd_inner (hu : Odd (h+t)) (hc : Odd (r+s))
    (ht : Graph.Defect.Intrinsic.tau D B F C h t r s = 0) :
    (-1 : ℂ)^(innerSpecies B F C)ᶜ.card =
      (-1)^((C ∩ D).card+((if (C ∩ D).Nonempty then 1 else 0)+1)) := by
  have hb : Even (h+r+(t+s)) := by rw [show h+r+(t+s) = h+t+(r+s) by omega]; exact hu.add_odd hc
  rw [← odd_output C B F hu hc,← cut_parity D C B F ht,pow_add,profile_even D C hb,
    pow_mul,hu.neg_one_pow,pow_add _ (C ∩ D).card]
  congr 1
  rw [rootDegree]
  split
  · rw [add_zero,pow_add,hu.neg_one_pow,pow_one]; norm_num
  · rw [show h+t+(r+s) = h+r+(t+s) by omega,zero_add,pow_add,hb.neg_one_pow,one_mul]

/-- **The sign of `Γ` and the signs of `Γ[C]` and `Γ(C)`**, if `τ(Γ[C]) = 0`. The sign of the
boundary terms of `Γ` is that of the boundary terms of `Γ[C]` times that of the amplitude of `Γ(C)`,
times the sign `volumeCrossing`. -/
theorem count_split (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (F : Finset (Fin m))
    (ht : Graph.Defect.Intrinsic.tau D B F C h t r s = 0) :
    countPhase D F 1 h t r s =
      countPhase (Graph.Defect.innerMarks D C) (innerSpecies B F C) 1 h t r s *
      countPhase (Graph.Defect.outerMarks D C) (outerSpecies B F C) 0 h t r s *
        volumeCrossing D C B F h t r s := by
  unfold volumeCrossing interchange
  rcases Nat.even_or_odd (h+t) with hu|hu
  · simp only [countPhase,hu,↓reduceIte,add_zero]
    rw [free_inside,free_outside,free_total D C,
      parity_mul (even_plane D Cᶜ hu) (even_output D C B F hu ht)]
    exact phase_balance _ _ _ _ (by split <;> omega)
  have hn := Nat.not_even_iff_odd.mpr hu
  rcases Nat.even_or_odd (r+s) with hc|hc
  · simp only [countPhase,hn,hc,↓reduceIte,suspended_parts,
      ((((hu.add_odd odd_one).mul_right _).add (hc.mul_right _)).mul_left _).neg_one_pow,mul_one]
  have hm := Nat.not_even_iff_odd.mpr hc
  have hb : Even (h+r+(t+s)) := by
    rw [show h+r+(t+s) = h+t+(r+s) by omega]
    exact hu.add_odd hc
  have hs := profile_even D Cᶜ hb
  rw [pow_mul,hu.neg_one_pow] at hs
  simp only [countPhase,hn,hm,↓reduceIte,add_zero]
  rw [mark_inside,mark_outside,mark_total D C,bulk_total C B F,
    parity_mul hs (odd_output C B F hu hc)]
  exact edge_balance _ _ _ _ _ (odd_inner D C B F hu hc ht)

end HTProof.Pairing.Defect.Intrinsic
end
