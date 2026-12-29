module

public import HTProof.Universal.IntrinsicShuffle

/-!
# Signs with the degrees of the propagators at fixed times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The form `𝒫_e` of an edge has a degree `d e`, the dimension of the bulk or of the defect. The
propagator at a fixed Schwinger time, its coefficient of `dt_e`, has the degree `d e - 1`, which has
the parity of `reduced d e = d e + 1`. For a list of degrees the number `phaseCount` is the sum over
the pairs of an entry `a` and a later entry `b` of `a (b + 1)`. Its parity is that of the number of
the pairs of an odd entry and a later even entry.

The theorem `phase_shuffle` is an identity of signs for a list of edges and a set `S`. The left side
has the signs with the degrees `d e` which occur in the contribution of a subgraph, and the sign of
`phaseCount` for the whole list. The right side has the sign with the degrees `d e - 1` for
separating the edges in `S`, and the signs of `phaseCount` for the edges in `S` and for the others.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann
variable {m : ℕ} (S : Finset (Fin m)) (d : Fin m → ℕ)

/-- For a list of degrees the sum of `a (b + 1)` over the pairs of an entry `a` and a later entry
`b`. -/
def phaseCount : List ℕ → ℕ
  | [] => 0
  | a::l => a * (l.sum + l.length) + phaseCount l

/-- The number `d e + 1`, which has the parity of the degree `d e - 1` of the propagator at a fixed
time. -/
def reduced (d : Fin m → ℕ) (e : Fin m) := d e + 1

private theorem phase_partition (l : List (Fin m)) :
    (l.map d).sum =
      ((l.filter fun e => e ∈ S).map d).sum + ((l.filter fun e => e ∉ S).map d).sum ∧
    l.length = (l.filter fun e => e ∈ S).length + (l.filter fun e => e ∉ S).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hi : i ∈ S <;> simp [hi,ih.1,ih.2] <;> omega

/-- The sum of the numbers `d e + 1` over a list is the sum of the `d e` plus the length of the
list. -/
theorem sum_reduced (l : List (Fin m)) :
    (l.map (reduced d)).sum = (l.map d).sum + l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,reduced]; omega

private theorem add_even (a b c n : ℕ) (he : a = b + 2*n)
    (hh : (-1 : ℂ)^b = (-1 : ℂ)^c) :
    (-1 : ℂ)^a = (-1 : ℂ)^c := by
  rw [he,pow_add,(even_two.mul_right _).neg_one_pow,mul_one,hh]

/-- **The sign for separating the edges in `S`, with the degrees `d e` and with the degrees
`d e - 1`.** The first of the two signs contains also the interchanges of the time differentials
with each other and with the propagators. The two signs differ by the signs of `phaseCount` for the
whole list, for the edges in `S` and for the others. -/
theorem phase_shuffle (l : List (Fin m)) :
    let I := l.filter fun e => e ∈ S
    let O := l.filter fun e => e ∉ S
    (-1 : ℂ)^(phaseCount (l.map d) + crossings S d l + invCount (fun e => e ∈ S) l +
      (I.map d).sum * ((O.map d).sum + O.length)) =
    (-1 : ℂ)^(phaseCount (I.map d) + phaseCount (O.map d) + crossings S (reduced d) l) := by
  induction l with
  | nil => simp [phaseCount,crossings,invCount]
  | cons i l ih =>
    obtain ⟨hs,hl⟩ := phase_partition S d l
    let I := l.filter fun e => e ∈ S
    let O := l.filter fun e => e ∉ S
    let b := phaseCount (l.map d) + crossings S d l + invCount (fun e => e ∈ S) l +
      (I.map d).sum * ((O.map d).sum + O.length)
    by_cases hi : i ∈ S
    · simp only [List.map_cons,List.sum_cons,phaseCount,crossings,invCount,
        hi,↓reduceIte,List.filter_cons_of_pos,decide_true,not_true_eq_false,decide_false,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg,List.length_map]
      refine add_even _ (d i * ((I.map d).sum + I.length) + b) _
        (d i * ((O.map d).sum + O.length)) ?_ ?_
      · rw [hs,hl]
        unfold b I O
        ring
      · rw [pow_add,show (-1 : ℂ)^b = _ from ih,← pow_add]
        unfold I
        congr 1
        ring
    · simp only [List.map_cons,List.sum_cons,List.length_cons,phaseCount,crossings,invCount,
        hi,↓reduceIte,List.filter_cons_of_pos,decide_true,not_false_eq_true,decide_false,
        Bool.false_eq_true,List.filter_cons_of_neg,List.length_map,sum_reduced]
      let u := d i * ((O.map d).sum + O.length) + reduced d i * ((I.map d).sum + I.length)
      refine add_even _ (u+b) _ (d i * (I.map d).sum) ?_ ?_
      · rw [hs,hl]
        unfold b u I O reduced
        ring
      · rw [pow_add,show (-1 : ℂ)^b = _ from ih,← pow_add]
        unfold u I O
        congr 1
        ring

end HTProof.Graph.Defect.Intrinsic
end
